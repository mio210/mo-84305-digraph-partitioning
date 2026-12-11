"""
Tree-Structured Feedforward Leaky Integrate-and-Fire (LIF) Spiking Neural Network
and Event-Driven Two-Core Hardware Multicast Packet Simulator.

Purpose
-------
1. Defines a deterministic, discrete-time feedforward tree LIF SNN with fixed topology,
   synaptic weights W_{p,u}, leak factors beta_v, thresholds theta_v, and 1-tick causal
   synaptic delivery + hard-reset dynamics.
2. Implements BOTH:
     - `simulate_reference_snn`: Single-model unpartitioned reference execution.
     - `simulate_two_core_snn`: Explicit two-core partitioned execution where each core
       maintains only its assigned neurons, delivers intra-core spikes locally, and sends
       AT MOST ONE cross-core packet per spike of v when v has >= 1 child on the remote core,
       followed by remote intra-core fan-out to all remote children of v.
3. Cross-checks:
     - Bit-exact neuron-by-neuron, tick-by-tick spike train equivalence:
         spikes_mapped[v][t] == spikes_ref[v][t]  for all v in V, t in {0..T-1}.
     - Exact packet accounting identity:
         simulated_cross_core_packets == compute_partition_cost(children, val_spike_counts, P).
4. Covers:
     - A 10-neuron hand-calculable tree LIF SNN (with complete tick-by-tick trace).
     - A 22-neuron 3-layer (depth-2) hierarchical tree LIF SNN evaluated across multiple capacity regimes
       plus an out-of-distribution saturation control regime (retained no-gain diagnostic).

Note on Synthetic Inputs & Measurement Scope
--------------------------------------------
All stimulus traces in this module are deterministic synthetic pulse trains (explicitly
documented below). Because evaluation uses software event counting rather than physical
neuromorphic silicon, conclusions are strictly restricted to cross-core communication packet
volume; hardware latency and energy consumption require physical hardware measurement.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

from tree_partition_dp import (
    PartitionResult,
    compute_partition_cost,
    solve_tree_dp,
    validate_rooted_tree,
)


@dataclass(frozen=True)
class TreeLIFSNN:
    name: str
    n: int
    root: int
    children: Tuple[Tuple[int, ...], ...]
    syn_weights: Dict[Tuple[int, int], float]  # (parent, child) -> W_{p, u}
    beta: Tuple[float, ...]                    # membrane decay factor in [0, 1)
    theta: Tuple[float, ...]                   # firing threshold > 0


@dataclass(frozen=True)
class SimulationTrace:
    T_steps: int
    voltages_pre: Tuple[Tuple[float, ...], ...]   # [v][t] pre-reset membrane potential V_v^-[t]
    voltages_post: Tuple[Tuple[float, ...], ...]  # [v][t] post-reset potential V_v[t^+]
    spikes: Tuple[Tuple[int, ...], ...]           # [v][t] in {0, 1}
    spike_counts: Tuple[int, ...]                 # r_v = sum_t spikes[v][t]
    cross_core_packets: int                       # total inter-core packets emitted


def simulate_reference_snn(
    snn: TreeLIFSNN,
    root_input_current: Sequence[float],
) -> SimulationTrace:
    """
    Unpartitioned reference discrete-time LIF simulation.

    Update semantics at tick t in {0, ..., T-1}:
      I_syn[u][t] = W_{p(u), u} * s_{p(u)}[t - 1]   (0 at t = 0 or for u == root)
      I_ext[v][t] = root_input_current[t] if v == root else 0.0
      V_pre[v][t] = beta[v] * V_post[v][t - 1] + I_ext[v][t] + I_syn[v][t]
      s[v][t]     = 1 if V_pre[v][t] >= theta[v] else 0
      V_post[v][t]= 0.0 if s[v][t] == 1 else V_pre[v][t]
    """
    validate_rooted_tree(snn.n, snn.children, root=snn.root)
    T = len(root_input_current)
    n = snn.n

    parent = [-1] * n
    for v in range(n):
        for u in snn.children[v]:
            parent[u] = v

    v_pre_hist = [[0.0] * T for _ in range(n)]
    v_post_hist = [[0.0] * T for _ in range(n)]
    s_hist = [[0] * T for _ in range(n)]

    v_post_prev = [0.0] * n
    s_prev = [0] * n

    for t in range(T):
        v_post_curr = [0.0] * n
        s_curr = [0] * n
        for v in range(n):
            i_ext = root_input_current[t] if v == snn.root else 0.0
            p = parent[v]
            if t > 0 and p != -1 and s_prev[p] == 1:
                i_syn = snn.syn_weights[(p, v)]
            else:
                i_syn = 0.0

            v_pre = snn.beta[v] * v_post_prev[v] + i_ext + i_syn
            fired = 1 if v_pre >= snn.theta[v] else 0
            v_post = 0.0 if fired == 1 else v_pre

            v_pre_hist[v][t] = v_pre
            v_post_hist[v][t] = v_post
            s_hist[v][t] = fired

            v_post_curr[v] = v_post
            s_curr[v] = fired

        v_post_prev = v_post_curr
        s_prev = s_curr

    counts = tuple(sum(s_hist[v]) for v in range(n))
    return SimulationTrace(
        T_steps=T,
        voltages_pre=tuple(tuple(row) for row in v_pre_hist),
        voltages_post=tuple(tuple(row) for row in v_post_hist),
        spikes=tuple(tuple(row) for row in s_hist),
        spike_counts=counts,
        cross_core_packets=0,
    )


def simulate_two_core_snn(
    snn: TreeLIFSNN,
    mapping: Sequence[int],
    root_input_current: Sequence[float],
) -> SimulationTrace:
    """
    Explicit Two-Core Partitioned LIF Simulator with Hardware Multicast Routing.

    Architecture:
      - Core 0 owns {v : mapping[v] == 0}; Core 1 owns {v : mapping[v] == 1}.
      - On spike s_v[t] == 1 at core c = mapping[v]:
          1. Local children {u in children[v] : mapping[u] == c} receive W_{v,u} directly
             inside core c's local synaptic buffer for tick t + 1 (0 cross-core packets).
          2. Remote children R_v = {u in children[v] : mapping[u] == 1 - c}:
             If R_v is non-empty, core c emits EXACTLY ONE cross-core packet (src=v, tick=t)
             across the inter-core link (incrementing `cross_core_packets` by 1).
             Core (1 - c) receives that single packet and fans it out locally to every u in R_v.
    """
    validate_rooted_tree(snn.n, snn.children, root=snn.root)
    n = snn.n
    if len(mapping) != n or any(c not in (0, 1) for c in mapping):
        raise ValueError("Invalid core mapping vector.")

    T = len(root_input_current)

    # Build hardware routing tables on Core 0 and Core 1.
    core_neurons: Tuple[List[int], List[int]] = ([], [])
    for v in range(n):
        core_neurons[mapping[v]].append(v)

    local_targets: List[List[int]] = [[] for _ in range(n)]
    remote_targets: List[List[int]] = [[] for _ in range(n)]
    for v in range(n):
        cv = mapping[v]
        for u in snn.children[v]:
            if mapping[u] == cv:
                local_targets[v].append(u)
            else:
                remote_targets[v].append(u)

    v_pre_hist = [[0.0] * T for _ in range(n)]
    v_post_hist = [[0.0] * T for _ in range(n)]
    s_hist = [[0] * T for _ in range(n)]

    v_post_state = [0.0] * n
    inbox_curr = [0.0] * n
    total_cross_core_packets = 0

    for t in range(T):
        inbox_next = [0.0] * n
        # Inter-core link FIFOs for tick t: packets_0_to_1 and packets_1_to_0 store source IDs.
        inter_core_link: Tuple[List[int], List[int]] = ([], [])

        # Phase 1: Local neuron membrane update & spike generation on each core independently.
        for c in (0, 1):
            for v in core_neurons[c]:
                i_ext = root_input_current[t] if v == snn.root else 0.0
                v_pre = snn.beta[v] * v_post_state[v] + i_ext + inbox_curr[v]
                fired = 1 if v_pre >= snn.theta[v] else 0
                v_post = 0.0 if fired == 1 else v_pre

                v_post_state[v] = v_post
                v_pre_hist[v][t] = v_pre
                v_post_hist[v][t] = v_post
                s_hist[v][t] = fired

                if fired == 1:
                    # Intra-core local synaptic delivery
                    for u_loc in local_targets[v]:
                        inbox_next[u_loc] += snn.syn_weights[(v, u_loc)]
                    # Emit at most ONE cross-core multicast packet if remote targets exist
                    if remote_targets[v]:
                        inter_core_link[c].append(v)
                        total_cross_core_packets += 1

        # Phase 2: Remote core packet reception & intra-core multicast replication.
        for src_core in (0, 1):
            dst_core = 1 - src_core
            for src_v in inter_core_link[src_core]:
                for u_rem in remote_targets[src_v]:
                    assert mapping[u_rem] == dst_core
                    inbox_next[u_rem] += snn.syn_weights[(src_v, u_rem)]

        inbox_curr = inbox_next

    counts = tuple(sum(s_hist[v]) for v in range(n))
    return SimulationTrace(
        T_steps=T,
        voltages_pre=tuple(tuple(row) for row in v_pre_hist),
        voltages_post=tuple(tuple(row) for row in v_post_hist),
        spikes=tuple(tuple(row) for row in s_hist),
        spike_counts=counts,
        cross_core_packets=total_cross_core_packets,
    )


def build_hand_calculable_10_snn() -> TreeLIFSNN:
    """
    10-Neuron Root-Driven Tree LIF SNN (Exact Dyadic Rational Parameters).

    Topology:
      Root 0 -> {1, 2, 3}
        - Neuron 1 (Tonic Relay Hub):    1 -> {4, 5, 6}   (|T_1| = 4)
        - Neuron 2 (2-Spike Burst Gate): 2 -> {7, 8}      (|T_2| = 3)
        - Neuron 3 (2-Spike Burst Gate): 3 -> {9}         (|T_3| = 2)

    Parameters (dyadic multiples of 2^-2; on T <= 40 traces all sub-threshold potentials span <= 41 significand bits < 53, so binary64 arithmetic is exact on S1):
      beta_v  = 0.5  for all v in {0..9}
      theta_v = 1.0  for all v in {0..9}
      W_{0,1} = 1.0  (relay: fires on every root spike with 1-tick delay)
      W_{0,2} = 0.75 (burst gate: single spike gives 0.75 < 1.0; two consecutive root spikes
                      give 0.5 * 0.75 + 0.75 = 1.125 >= 1.0 -> fires!)
      W_{0,3} = 0.75 (burst gate: same 2-consecutive-spike coincidence detector)
      W_{1,u} = 1.0  for u in {4, 5, 6}
      W_{2,u} = 1.0  for u in {7, 8}
      W_{3,9} = 1.0
    """
    n = 10
    children = (
        (1, 2, 3),  # 0
        (4, 5, 6),  # 1
        (7, 8),     # 2
        (9,),       # 3
        (),         # 4
        (),         # 5
        (),         # 6
        (),         # 7
        (),         # 8
        (),         # 9
    )
    syn_weights = {
        (0, 1): 1.0,
        (0, 2): 0.75,
        (0, 3): 0.75,
        (1, 4): 1.0,
        (1, 5): 1.0,
        (1, 6): 1.0,
        (2, 7): 1.0,
        (2, 8): 1.0,
        (3, 9): 1.0,
    }
    beta = tuple([0.5] * n)
    theta = tuple([1.0] * n)
    return TreeLIFSNN(
        name="HandCalc-10",
        n=n,
        root=0,
        children=children,
        syn_weights=syn_weights,
        beta=beta,
        theta=theta,
    )


def build_hierarchical_22_snn() -> TreeLIFSNN:
    """
    22-Neuron Multi-Timescale Tree LIF SNN.

    Root 0 drives 5 functional subtrees (total 1 + 9 + 2 + 4 + 3 + 3 = 22 vertices):
      - Subtree T_1 (Tonic High-Fanout Hub, 9 nodes: {1, 6..13}):
          0 -> 1 (W=1.0), 1 -> {6, 7, 8, 9, 10, 11, 12, 13} (8 leaves, W=1.0)
          Fires on every root pulse. Moving k in {1..8} leaves of hub 1 requires ONLY 1 cut!
      - Subtree T_2 (Tonic Secondary Branch, 2 nodes: {2, 14}):
          0 -> 2 (W=1.0), 2 -> {14} (1 leaf, W=1.0)
          Note: |T_1| + |T_2| = 9 + 2 = 11 (exact balanced topological resonance at B0=B1=11!).
      - Subtree T_3 (2-Spike Burst Gate A, 4 nodes: {3, 15, 16, 17}):
          0 -> 3 (W=0.75, beta=0.5), 3 -> {15, 16, 17} (3 leaves, W=1.0)
      - Subtree T_4 (2-Spike Burst Gate B, 3 nodes: {4, 18, 19}):
          0 -> 4 (W=0.75, beta=0.5), 4 -> {18, 19} (2 leaves, W=1.0)
      - Subtree T_5 (2-Spike Burst Gate C, 3 nodes: {5, 20, 21}):
          0 -> 5 (W=0.75, beta=0.5), 5 -> {20, 21} (2 leaves, W=1.0)
    Note: Moving all 3 + 2 + 2 = 7 burst leaves onto Core 0 under (B0, B1) = (7, 15)
    avoids cutting root 0 and tonic hubs 1, 2 at the price of 3 sparse cuts {3, 4, 5}.
    """
    n = 22
    ch: List[List[int]] = [[] for _ in range(n)]
    ch[0] = [1, 2, 3, 4, 5]
    ch[1] = [6, 7, 8, 9, 10, 11, 12, 13]  # 8 leaves (|T_1| = 9)
    ch[2] = [14]                          # 1 leaf   (|T_2| = 2)
    ch[3] = [15, 16, 17]                  # 3 leaves (|T_3| = 4)
    ch[4] = [18, 19]                      # 2 leaves (|T_4| = 3)
    ch[5] = [20, 21]                      # 2 leaves (|T_5| = 3)

    syn_w: Dict[Tuple[int, int], float] = {}
    for v in range(n):
        for u in ch[v]:
            syn_w[(v, u)] = 1.0
    syn_w[(0, 3)] = 0.75
    syn_w[(0, 4)] = 0.75
    syn_w[(0, 5)] = 0.75

    beta = [0.5] * n
    theta = [1.0] * n

    return TreeLIFSNN(
        name="Hier-22",
        n=n,
        root=0,
        children=tuple(tuple(x) for x in ch),
        syn_weights=syn_w,
        beta=tuple(beta),
        theta=tuple(theta),
    )


def generate_synthetic_pulse_train(kind: str) -> List[float]:
    """
    Deterministic synthetic root stimulus currents I_ext[0][t].
    A current value of 1.0 immediately crosses root threshold theta_0 = 1.0.
    """
    if kind == "hand_cal_12":
        # 12 ticks: isolated spikes at t=0, 3, 10 plus one 2-spike burst at t=6, 7.
        # Total root spikes = 5; consecutive pairs = 1 (at t=6..7).
        # Maximum sub-threshold voltage is 219/256 = 0.85546875 < 0.86 (well below threshold 1.00).
        return [1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0, 0.0]

    if kind == "hand_val_40":
        # Independent 40-tick validation stimulus (distinct timestamps & inter-burst intervals):
        # 11 isolated pulses (spaced >= 3 ticks) + two 2-spike bursts -> 15 root spikes, 2 bursts.
        pattern = [
            1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0,  # t=0..9   (burst at 6,7)
            1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0,  # t=10..19
            0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0,  # t=20..29 (burst at 25,26)
            0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 0.0,  # t=30..39
        ]
        assert len(pattern) == 40
        return pattern

    if kind == "hier_cal_60":
        # 60-tick synthetic calibration stream: predominantly isolated pulses,
        # three 2-spike bursts, and one 3-spike burst.
        stream = [0.0] * 60
        for t in (1, 4, 7, 10, 17, 20, 23, 30, 33, 41, 44, 47, 53, 56):
            stream[t] = 1.0
        for t in (13, 14, 26, 27, 49, 50):  # three 2-spike bursts
            stream[t] = 1.0
        for t in (36, 37, 38):              # one 3-spike burst
            stream[t] = 1.0
        return stream

    if kind == "hier_val_80":
        # Independent 80-tick synthetic validation stream (different length, phase, and counts):
        # 20 isolated pulses, four 2-spike bursts, and one 3-spike burst (31 root spikes total).
        stream = [0.0] * 80
        isolated = (
            0, 3, 6, 12, 15, 18, 25, 28, 31, 34, 42,
            45, 48, 55, 58, 61, 64, 70, 73, 76,
        )
        for t in isolated:
            stream[t] = 1.0
        for b in (8, 21, 51, 66):           # four 2-spike bursts: (8,9), (21,22), (51,52), (66,67)
            stream[b] = 1.0
            stream[b + 1] = 1.0
        for b in (37, 38, 39):              # one 3-spike burst: (37,38,39)
            stream[b] = 1.0
        return stream

    if kind == "hier_val_ood_saturated_80":
        # Out-of-distribution regime-shift validation control: continuous constant current 1.0
        # at every tick t=0..76 (with 3 silent drain ticks 77..79), saturating ALL branches!
        return [1.0] * 77 + [0.0, 0.0, 0.0]

    raise ValueError(f"Unknown synthetic stimulus kind: {kind}")


@dataclass(frozen=True)
class ExperimentRow:
    setting_id: str
    network_name: str
    n: int
    B0: int
    B1: int
    cal_input_desc: str
    val_input_desc: str
    cal_weights: Tuple[int, ...]
    val_weights: Tuple[int, ...]
    opt_mapping: Tuple[int, ...]
    unif_mapping: Tuple[int, ...]
    cal_cost_opt: int
    cal_cost_unif: int
    val_packets_opt: int
    val_packets_unif: int
    packet_diff_unif_minus_opt: int
    spike_train_exact_opt: bool
    spike_train_exact_unif: bool
    communication_gain_reported: bool


def evaluate_setting(
    setting_id: str,
    snn: TreeLIFSNN,
    B0: int,
    B1: int,
    cal_trace_name: str,
    val_trace_name: str,
) -> Tuple[ExperimentRow, SimulationTrace, SimulationTrace]:
    cal_curr = generate_synthetic_pulse_train(cal_trace_name)
    val_curr = generate_synthetic_pulse_train(val_trace_name)

    # 1. Calibrate firing-count weights r^{cal} on calibration input
    cal_ref = simulate_reference_snn(snn, cal_curr)
    r_cal = list(cal_ref.spike_counts)

    # 2. Solve weighted optimal mapping P_opt and equal-weight baseline P_unif (r_v = 1)
    res_opt: PartitionResult = solve_tree_dp(snn.n, snn.children, r_cal, B0, B1, root=snn.root)
    res_unif: PartitionResult = solve_tree_dp(
        snn.n, snn.children, [1] * snn.n, B0, B1, root=snn.root
    )
    assert res_opt.feasible and res_opt.mapping is not None
    assert res_unif.feasible and res_unif.mapping is not None

    # 3. Run unpartitioned reference and two-core mapped simulations on independent validation input
    val_ref = simulate_reference_snn(snn, val_curr)
    val_sim_opt = simulate_two_core_snn(snn, res_opt.mapping, val_curr)
    val_sim_unif = simulate_two_core_snn(snn, res_unif.mapping, val_curr)

    # 4. Neuron-by-neuron, tick-by-tick spike train equivalence check
    exact_opt = val_sim_opt.spikes == val_ref.spikes
    exact_unif = val_sim_unif.spikes == val_ref.spikes
    if not (exact_opt and exact_unif):
        raise AssertionError(f"Spike train mismatch detected in setting {setting_id}!")

    # 5. Cross-check simulated hardware packets against mathematical objective formula C(P)
    formula_val_opt = compute_partition_cost(snn.children, val_ref.spike_counts, res_opt.mapping)
    formula_val_unif = compute_partition_cost(snn.children, val_ref.spike_counts, res_unif.mapping)
    assert val_sim_opt.cross_core_packets == formula_val_opt
    assert val_sim_unif.cross_core_packets == formula_val_unif

    cal_cost_opt = int(compute_partition_cost(snn.children, r_cal, res_opt.mapping))
    cal_cost_unif = int(compute_partition_cost(snn.children, r_cal, res_unif.mapping))

    diff = val_sim_unif.cross_core_packets - val_sim_opt.cross_core_packets
    # Per goal.md: report communication gain ONLY when actual validation packet count decreases!
    gain_reported = diff > 0

    row = ExperimentRow(
        setting_id=setting_id,
        network_name=snn.name,
        n=snn.n,
        B0=B0,
        B1=B1,
        cal_input_desc=f"{cal_trace_name} (synthetic, T={len(cal_curr)})",
        val_input_desc=f"{val_trace_name} (synthetic, T={len(val_curr)})",
        cal_weights=cal_ref.spike_counts,
        val_weights=val_ref.spike_counts,
        opt_mapping=res_opt.mapping,
        unif_mapping=res_unif.mapping,
        cal_cost_opt=cal_cost_opt,
        cal_cost_unif=cal_cost_unif,
        val_packets_opt=val_sim_opt.cross_core_packets,
        val_packets_unif=val_sim_unif.cross_core_packets,
        packet_diff_unif_minus_opt=diff,
        spike_train_exact_opt=exact_opt,
        spike_train_exact_unif=exact_unif,
        communication_gain_reported=gain_reported,
    )
    return row, cal_ref, val_ref


def run_all_snn_experiments() -> Tuple[List[ExperimentRow], SimulationTrace, SimulationTrace]:
    snn10 = build_hand_calculable_10_snn()
    snn22 = build_hierarchical_22_snn()

    rows: List[ExperimentRow] = []

    # 1. Hand-calculable 10-neuron tree SNN (B0=3, B1=7)
    r1, hand_cal_trace, hand_val_trace = evaluate_setting(
        "S1-HandCalc-Tight",
        snn10,
        B0=3,
        B1=7,
        cal_trace_name="hand_cal_12",
        val_trace_name="hand_val_40",
    )
    rows.append(r1)

    # 2. 22-neuron SNN — 2-cut subharmonic dominant setting (B0=5, B1=17)
    r2, _, _ = evaluate_setting(
        "S2-Hier22-Asym5x17",
        snn22,
        B0=5,
        B1=17,
        cal_trace_name="hier_cal_60",
        val_trace_name="hier_val_80",
    )
    rows.append(r2)

    # 3. 22-neuron SNN — 3-cut sparse burst setting (B0=7, B1=15) on in-distribution validation
    r3, _, _ = evaluate_setting(
        "S3-Hier22-Asym7x15",
        snn22,
        B0=7,
        B1=15,
        cal_trace_name="hier_cal_60",
        val_trace_name="hier_val_80",
    )
    rows.append(r3)

    # 4. 22-neuron SNN — Slack capacities (B0=8, B1=17): exploits slack to use k=5 (2 cuts)!
    r4, _, _ = evaluate_setting(
        "S4-Hier22-Slack8x17",
        snn22,
        B0=8,
        B1=17,
        cal_trace_name="hier_cal_60",
        val_trace_name="hier_val_80",
    )
    rows.append(r4)

    # 5. 22-neuron SNN — Balanced (B0=11, B1=11) Topological Resonance Diagnostic
    # |T_1| + |T_2| = 9 + 2 = 11 => single root cut leaves all 5 subtrees monochromatic!
    r5, _, _ = evaluate_setting(
        "S5-Hier22-TopoRes11x11",
        snn22,
        B0=11,
        B1=11,
        cal_trace_name="hier_cal_60",
        val_trace_name="hier_val_80",
    )
    rows.append(r5)

    # 6. 22-neuron SNN — Out-of-Distribution Continuous Saturation Control (B0=7, B1=15)
    # Retained diagnostic: 3-cut burst mapping reverses under continuous root saturation (3*38 = 114 > 77)!
    r6, _, _ = evaluate_setting(
        "S6-Hier22-OODShift7x15",
        snn22,
        B0=7,
        B1=15,
        cal_trace_name="hier_cal_60",
        val_trace_name="hier_val_ood_saturated_80",
    )
    rows.append(r6)

    return rows, hand_cal_trace, hand_val_trace


def print_snn_report() -> None:
    rows, hand_cal, hand_val = run_all_snn_experiments()
    snn10 = build_hand_calculable_10_snn()

    print("=== 1. Hand-Calculable 10-Neuron LIF SNN Calibration Trace (T = 12, Synthetic) ===")
    print("Tick t : " + " ".join(f"{t:4d}" for t in range(hand_cal.T_steps)))
    cal_in = generate_synthetic_pulse_train("hand_cal_12")
    print("I_ext0 : " + " ".join(f"{x:4.2f}" for x in cal_in))
    for v in (0, 1, 2, 3):
        v_str = " ".join(f"{hand_cal.voltages_pre[v][t]:4.2f}" for t in range(hand_cal.T_steps))
        s_str = " ".join(f"{hand_cal.spikes[v][t]:4d}" for t in range(hand_cal.T_steps))
        print(f"V_pre[{v}]: {v_str}")
        print(f"Spike[{v}]: {s_str}  (r_{v}^cal = {hand_cal.spike_counts[v]})")
    print(f"All 10 calibration weights r^cal = {list(hand_cal.spike_counts)}")
    print(f"All 10 validation  weights r^val = {list(hand_val.spike_counts)}")

    r1 = rows[0]
    cut_opt = [
        v for v in range(snn10.n) if any(r1.opt_mapping[u] != r1.opt_mapping[v] for u in snn10.children[v])
    ]
    cut_unif = [
        v for v in range(snn10.n) if any(r1.unif_mapping[u] != r1.unif_mapping[v] for u in snn10.children[v])
    ]
    print(f"  P_opt  (Core 0 = {[v for v, c in enumerate(r1.opt_mapping) if c == 0]}): cut sources = {cut_opt}")
    print(f"  P_unif (Core 0 = {[v for v, c in enumerate(r1.unif_mapping) if c == 0]}): cut sources = {cut_unif}")
    print()

    print("=== 2. SNN Cross-Core Communication Comparison Table (Synthetic Inputs; Software Event Count) ===")
    header = (
        f"{'Setting':<22} | {'(B0,B1)':<8} | {'SpikeMatch':<10} | "
        f"{'Cal(Unif/Opt)':<13} | {'ValPkts(Unif)':<13} | {'ValPkts(Opt)':<12} | "
        f"{'Diff(U-O)':<9} | {'GainReported?'}"
    )
    print(header)
    print("-" * len(header))
    for r in rows:
        match_str = "EXACT" if (r.spike_train_exact_opt and r.spike_train_exact_unif) else "FAIL"
        cal_str = f"{r.cal_cost_unif} / {r.cal_cost_opt}"
        if r.communication_gain_reported:
            pct = 100.0 * r.packet_diff_unif_minus_opt / r.val_packets_unif
            gain_str = f"YES (-{pct:.1f}%)"
        else:
            gain_str = "NO (retained)"
        print(
            f"{r.setting_id:<22} | ({r.B0:2d},{r.B1:2d})  | {match_str:<10} | "
            f"{cal_str:<13} | {r.val_packets_unif:<13d} | {r.val_packets_opt:<12d} | "
            f"{r.packet_diff_unif_minus_opt:<+9d} | {gain_str}"
        )


if __name__ == "__main__":
    print_snn_report()
