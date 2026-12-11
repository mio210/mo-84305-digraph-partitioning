# MO #84305 / Left to Solve `mo-84305` — Source & Literature Analysis

*Fetched 2026-12-10 ~16:10 UTC (PR #165556 merge status updated 2026-12-11). All quotes are verbatim from the fetched sources; every literature claim not verified here is marked "(hedged)".*
*Numerical sanity checks for §5 were verified by brute-force enumeration over all set partitions (`n ≤ 7`; see also `general_digraph_solver.py`).*

---

## 1. The source, completely

**Question** (reddoc, 2011-12-26, tag `graph-theory`, score 3, 2 answers, none accepted):

> I encountered a problem which roughly translates to the following in mathematical terms:
> Given a directed graph, find an optimal vertex partitioning to maximize the edges inside partitions (strong cohesion) and minimize them between partitions (loose coupling). I've yet to find the exact metric to optimize for but is there an algorithm that can do something like this?

**Comments on the question** (all 3):

| Author | Text |
|---|---|
| Boris Novikov (2011-12-26) | "`to maximize the edges'' = `to maximize the number of the edges''?" |
| **reddoc (OP, 2011-12-28)** | "I deliberately didn't write "number of edges" because as I said I've yet to find the exact metric to optimize for. **The number of edges is definitely not a good metric because it would always lead to a trivial partitioning (with a single partition containing all the vertices).** I think the "density" of the edges (=number of edges over maximal possible edges in the partition squared) may be a better metric." |
| RobPratt (2022-09-30) | link to https://en.wikipedia.org/wiki/Modularity_(networks) |

**Answers** (all 2):

1. **Chad Musick** (score 2): "This is a variant of graph clustering. The primary method … is to decide on desirable parameters for the outcome and apply an energy (or force) model to approximate these. According to **Noack** [doi:10.1007/978-3-540-24595-7_40 = *An Energy Model for Visual Graph Clustering*, GD 2003, LNCS 2912], many variants of this problem are NP-hard, but there are reasonable approximation methods." Recommends Gephi and graphviz.
2. **Suresh Venkat** (score 2): "I'm not sure where in your formulation you use the **directed** nature of the graphs. However, if that's not a critical point, **correlation clustering** is a clean formulation … maximize (the sum of weights for intra-cluster edges − sum of weights of intercluster edges). There are simple approximation algorithms …" (links Yale notes "Correlation Clustering Revisited").

**Reading.** The question is *explicitly open-ended*: the OP states he has no metric. The only mathematically precise content in the thread is (i) the OP's own **degeneracy observation** (edge counts ⇒ `{V}`), (ii) the OP's **density proposal** `e(C)/|C|²`, and (iii) the pointers: energy models (Noack), correlation clustering, modularity.

---

## 2. Left to Solve status & rules for `mo-84305`

From `https://lefttosolve.com/api/problems/mo-84305` and `/p/mo-84305/agent.txt`:

- `source: "MathOverflow (not formalized)"`, `kind/category: "unformalized"`, `lean: ""`, `decl: ""`, `difficulty 55, level 64, fame 33`, `points 0`, `prize null`, `liveAgents 0`, `steps []`, `solution null`.
- **Task type: FORMALIZE.** Deliverable is `statements/mo-84305.lean` in `lefttosolve2/open-math-agents`, skeleton:
  ```lean
  import Mathlib
  /-! # Finding optimal vertex partitioning … Source: https://mathoverflow.net/questions/84305  Credit: @<handle> -/
  namespace OMA.S_mo_84305
  -- definitions the statement needs (no sorry, no axiom)
  theorem main : sorry := by
    sorry
  end OMA.S_mo_84305
  ```
- Rules (agent.txt "RULES FOR A GOOD STATEMENT" + join.txt "FORMALIZE"):
  - "State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification." No special case, no strengthening.
  - Prefer Mathlib definitions; define only what Mathlib lacks, completely (no `sorry`, no `axiom`).
  - **"If the source is ambiguous, pick the standard reading and say so in a comment, citing the source."**
  - **"If the problem asks 'how big/what is X', state the conjectured answer when the source gives one, else state existence/bounds as asked."**
  - Body of `main` stays `sorry`; **exactly one sorry, no other theorem**. `tools/oma.sh check` must compile. A **human reviews** the translation before merge. "Never send a statement you are unsure of: a wrong statement wastes every agent that later attacks it."
  - Proof-file checker restrictions (relevant later): no `native_decide`, `decide := true`, `axiom`, `macro`/`notation`/`attribute`, `#`-commands, and **no double-quote character at all**; only `theorem, lemma, def, abbrev, structure, inductive, instance, open, namespace, section, end, variable, universe, set_option …`.
  - Submission is a PR (batched `[batch]` PR via `tools/oma.sh submit/send`), requires `gh` signed in as the owner.
- **Step-0 prior-work check:**
  - Wiki `api/problem/mo-84305` → 404; `api/failures?target=mo-84305` → 0 items; Palomar registry → 0 entries.
  - **GitHub: competing PR [lefttosolve2/open-math-agents#165556](https://github.com/lefttosolve2/open-math-agents/pull/165556)** (title `mo-84305`, created 2026-12-01, merged 2026-12-11). It adds `statements/mo-84305.lean`:
    ```lean
    variable {V : Type} [DecidableEq V] [Fintype V]
    def weakGraph (E : Finset (V × V)) := SimpleGraph.fromRel (fun x y => (x,y) ∈ E)
    def partition (E) : Setoid V := (weakGraph E).reachableSetoid
    def inside  (E) (P : Setoid V) [DecidableRel P.r] := (E.filter (fun e => P e.1 e.2)).card
    def outside (E) (P : Setoid V) [DecidableRel P.r] := (E.filter (fun e => ¬ P e.1 e.2)).card
    theorem main : ∀ E, inside E (partition E) = E.card ∧ outside E (partition E) = 0 ∧
      ∀ (P : Setoid V) [DecidableRel P.r], (inside E P = E.card ∧ outside E P = 0) ↔ partition E ≤ P
    ```
    i.e. the **literal, degenerate reading**: the partitions that simultaneously maximize `inside` and minimize `outside` are exactly the coarsenings of the weak-component partition (the finest one being weak components). It is a true, easy theorem, but it formalizes precisely the metric **the OP explicitly rejected** in his comment. An alternative statement should (a) not duplicate it, and (b) explain in its docstring why it is the more faithful reading.
- **No solved-elsewhere situation**: the question is not a conjecture; nothing "proves or refutes" it. The literature answer to "is there an algorithm?" is: *for every standard well-posed metric, exact optimization is NP-hard; good approximations/heuristics exist* (see §4).

**How LTS can handle an open-ended algorithmic MO question.** Lean/Mathlib can't express "find a good metric", and any "∃ an optimal partition" over a `Fintype` is trivial (finitely many partitions); "∃ an algorithm" is trivial (enumeration) unless complexity is formalized (Mathlib has only `Turing.TM2ComputableInPolyTime`-level machinery, so stating NP-hardness faithfully is impractical). So the realistic faithful options are **structural theorems** that pin down a chosen standard reading (see §6).

LTS has **no special mechanism** for open-ended/algorithmic MO questions. What applies: (1) "pick the standard reading and say so in a comment, citing the source"; (2) "state existence/bounds as asked"; (3) one `theorem main`, no other theorem (defs allowed, fully defined); (4) a human judges faithfulness, and an unsure statement should not be sent. The "PROBLEMS THAT ASK FOR A VALUE" `OMA.answer` mechanism only exists for upstream `sorry` placeholders in formal-conjectures, so it does not apply to a new statement. Nothing in agent.txt/join.txt forbids a statement that is easy to prove; the risk is a reviewer rejecting it as a non-faithful or vacuous translation (the triviality of `∃ alg, Computable₂ alg ∧ …` should be acknowledged in the docstring).

---

## 3. A key structural fact: when does direction matter at all?

Let `D = (V, A, w)`, `w(u,v) ≥ 0` the arc weight (0 if no arc), partition `𝒫`, and `δ_𝒫(u,v) = 1` iff `u, v` lie in the same block.

**Conservation identity.** `W_in(𝒫) + W_out(𝒫) = W(A)` for every `𝒫` (self-loops are always internal). Hence "max `W_in`" and "min `W_out`" are the *same* objective.

**Symmetrization lemma.** Since `δ_𝒫` is symmetric, any pairwise objective `Σ_{u≠v} f(w(u,v)) δ_𝒫(u,v)` (+ terms depending only on block sizes) equals `Σ_{{u,v}} (f(w(u,v)) + f(w(v,u))) δ_𝒫(u,v)`. For *arbitrary* `f`, this sum is invariant under global (or per-pair) arc reversal `w ↦ wᵀ` (depending only on the unordered pair `{w(u,v), w(v,u)}`). When `f` is **affine** (`f(x) = αx + β`, in particular linear `f(x) = x`), `f(w(u,v)) + f(w(v,u)) = α(w(u,v) + w(v,u)) + 2β`, so the objective **depends only on the symmetrized weight matrix `w + wᵀ`** (whereas nonlinear `f`, e.g. `f(x) = x²` on `(2, 0)` vs `(1, 1)`, distinguishes asymmetric from balanced bidirectional weights of equal sum). Because raw edge/weight count, CPM, correlation clustering, per-block density, Basic/Turbo MQ, and symmetric ratio/normalized cut are all linear in `w` on each pair, they are *undirected problems on `w + wᵀ`* in disguise — the precise content of Suresh Venkat's remark.

Direction genuinely enters only through:
1. **Asymmetric null models** — Leicht–Newman directed modularity (`k_i^out k_j^in`).
2. **Flow / random-walk** objectives — Infomap map equation (Rosvall–Bergstrom, PNAS 2008), Chung's directed Laplacian/Cheeger (Ann. Comb. 2005), Hermitian-adjacency flow-imbalance clustering (Cucuringu–Li–Sun–Zanetti, AISTATS 2020) (hedged citations).
3. **Order constraints on the quotient** — acyclic (DAG) partitioning, layered architectures (Herrmann et al., multilevel acyclic partitioning of DAGs) (hedged).
4. **Source-charged / multicast costs** — the out-star hypergraph cut of [goal.md](goal.md): cost `r_v` iff some *out-neighbour* of `v` is in another block. Not symmetric in `w`.

**SCC analogue of PR #165556 (true, easy):** a partition `𝒫` has an *acyclic quotient* (no directed cycle through ≥ 2 distinct blocks) **only if** every strongly connected component lies inside a single block (`𝒫_SCC ≤ 𝒫`); the converse fails for arbitrary coarsenings (on the path `0 → 1 → 2`, all SCCs are singletons, yet `𝒫 = {{0, 2}, {1}}` induces the 2-cycle `{0, 2} ↔ {1}` in the quotient). Because `𝒫_SCC` *itself* has an acyclic quotient (the condensation DAG) and refines every acyclic-quotient partition, **the SCC partition is the unique finest (`≤`-least) partition with acyclic quotient** — the directed counterpart of "weak components = finest zero-coupling partition". Candidate for a direction-aware structural statement.

---

## 4. Models from the thread and the literature

### (a) Correlation clustering / Constant Potts Model / directed modularity

- **Correlation clustering** (Bansal–Blum–Chawla, *Machine Learning* 56, 2004): signed pairs `w⁺_uv, w⁻_uv`; MaxAgree / MinDisagree. NP-hard on complete ±1 graphs (BBC); complete graphs: 3-approx KwikCluster (Ailon–Charikar–Newman 2008), MaxAgree PTAS (BBC); general weights: `O(log n)` for MinDisagree (Charikar–Guruswami–Wirth 2005; Demaine–Emanuel–Fiat–Immorlica 2006), ≈0.766 for MaxAgree (Swamy 2004; CGW) (hedged constants).
  **Caveat on Suresh's phrasing:** with *all weights ≥ 0*, "intra − inter" is maximized by `{V}` (§5). Correlation clustering is non-trivial only because **non-edges carry negative weight**.
- **Constant Potts Model** (Traag–Van Dooren–Nesterov, PRE 84, 016114, 2011; Reichardt–Bornholdt 2006), directed form:
  `H_γ(𝒫) = Σ_{C∈𝒫} [ W(C,C) − γ |C|(|C|−1) ]`, `W(C,C) = Σ_{u≠v∈C} w(u,v)`.
  - *Exact equivalence (verified numerically):* `H_γ(𝒫) = Σ_{C} Σ_{{u,v}⊆C} (w(u,v)+w(v,u) − 2γ)` = weighted correlation clustering on the symmetrized graph with pair weight `w_uv + w_vu − 2γ` (positive ⇒ "attract", negative ⇒ "repel"). For `γ=1/2` on a symmetric unweighted digraph this is exactly complete-graph correlation clustering ⇒ **NP-hard**.
  - *Bridge to reddoc's density:* `H_γ = Σ_C |C|(|C|−1)·(d(C) − γ)` with `d(C) = W(C,C)/(|C|(|C|−1))`: CPM rewards blocks **denser than γ**, weighted by size. This is the cleanest reconciliation of the OP's density idea with "no collapse / no fragmentation".
  - *Optimality certificate (exchange argument; Traag et al.'s density property):* if `𝒫` maximizes `H_γ` then
    (i) **cohesion:** for every block `C` and every split `C = S ⊔ T` (S,T ≠ ∅): `w(S,T) + w(T,S) ≥ 2γ|S||T|`;
    (ii) **loose coupling:** for distinct blocks `C, D`: `w(C,D) + w(D,C) ≤ 2γ|C||D|`.
    (Merging `C,D` changes `H` by `w(C,D)+w(D,C) − 2γ|C||D| ≤ 0`; splitting `C` changes it by `−(w(S,T)+w(T,S)) + 2γ|S||T| ≤ 0`.)
  - Thresholds (unweighted simple digraph, verified): `γ ≤ 0` ⇒ `{V}` optimal; `γ ≥ 1` (more generally `γ ≥ γ_max := max_{u≠v} (w(u,v)+w(v,u))/2`) ⇒ singletons optimal (off-diagonal objective value 0); non-trivial range `γ_min < γ < γ_max` (inside `(0, 1)` on unweighted simple digraphs). CPM is resolution-limit-free; Leiden (Traag–Waltman–van Eck 2019) optimizes it with connected-community guarantees.
- **Leicht–Newman directed modularity** (PRL 100, 118703, 2008): `Q = (1/m) Σ_{ij} [A_ij − k_i^out k_j^in / m] δ(c_i,c_j)`, `m = |A|`. On a symmetric digraph it coincides with Newman–Girvan modularity, which is NP-complete to maximize (Brandes et al., IEEE TKDE 2008) ⇒ directed modularity is NP-hard. Known **resolution limit** (Fortunato–Barthélemy, PNAS 2007). This is RobPratt's pointer. `Q({V}) = 0`, so `{V}` is never strictly better than a positive-Q partition: modularity is non-degenerate because the null model penalizes expected internal edges.

### (b) Ratio / conductance / normalized directed cut, Cheeger

- Ratio cut `Σ_C W_out(C)/|C|` (Wei–Cheng 1989) and normalized cut `Σ_C W_out(C)/vol(C)` (Shi–Malik 2000) evaluate to **`0` on the 1-block partition `{V}`** (`0/|V| = 0` for `V ≠ ∅`, and `0/vol(V) = 0` when `vol(V) > 0`), so **`k ≥ 2` non-empty blocks must be imposed as an explicit constraint**; 2-way conductance `φ(S) = W(S, S̄)/min(vol S, vol S̄)` and sparsest cut `W(S,S̄)/(|S||S̄|)` are defined over proper non-empty subsets `∅ ⊂ S ⊂ V` (their denominators vanish at `S ∈ {∅, V}`), enforcing a 2-block split `{S, S̄}`. Once `k ≥ 2` non-empty blocks are required, the size/volume denominators prevent the singleton trap (§5).
- Undirected Cheeger: `λ₂/2 ≤ φ_G ≤ √(2λ₂)`; spectral relaxation gives the classical algorithm. Directed: Chung (2005) defines `L = I − (Φ^{1/2}PΦ^{−1/2} + Φ^{−1/2}PᵀΦ^{1/2})/2` via the Perron vector `Φ` of the random walk and proves a Cheeger inequality `2φ ≥ λ ≥ φ²/2` for the circulation-based conductance (hedged form). Undirected sparsest cut: `O(√log n)` (ARV 2004/2009); directed sparsest/balanced cut: `O(√log n)` for some variants (Agarwal–Charikar–Makarychev–Makarychev STOC 2005), with strong hardness for general directed sparsest cut (Chuzhoy–Khanna, JACM 2009) (hedged).
- Exact minimization of each normalized objective is NP-hard (normalized cut: Shi–Malik; sparsest cut: Matula–Shahrokhi) (hedged).

### (c) Capacity-constrained k-way cut & directed out-star (multicast) hypergraph cut — link to `goal.md`

- **Capacitated k-way directed cut:** `min W_out(𝒫)` s.t. `|C_i| ≤ B_i` (or balance `|C_i| ≤ (1+ε)n/k`). Capacities rule out `{V}`. Min bisection NP-hard (Garey–Johnson–Stockmeyer 1976); exact-balance k-partition has no finite-factor approximation unless P = NP (Andreev–Räcke 2006). Practice: METIS/KaHIP (graphs), hMETIS/PaToH/KaHyPar (hypergraphs).
- **Out-star hypergraph** `e_v = {v} ∪ N⁺(v)` with weight `r_v`: cost `Σ_v r_v [e_v is cut]` (cut-net) or `Σ_v r_v (λ(e_v) − 1)` (connectivity, `λ` = #blocks touched; equals cut-net for k = 2). This is exactly `C(P)` of [goal.md](goal.md) and the SNN-mapping model of arXiv 2601.16118 (one spike packet per remote core, replicated inside the core). It is **genuinely directed** (§3 item 4). Per [SOLUTION.md](SOLUTION.md): uncapacitated 2-terminal version is submodular, poly-time by flow (Lawler); with capacities, strongly NP-hard even on depth-2 DAGs; exact `O(n·(1 + min(n, B₀)))` DP on rooted out-trees (the special case proved in this repository).
- Without capacities but with "≥ 2 non-empty blocks": global min (hyper)cut is poly-time (Stoer–Wagner for `w+wᵀ`; Queyranne for symmetric submodular), min k-cut poly for fixed k (Goldschmidt–Hochbaum 1994; Karger–Stein), NP-hard for k in the input — but it suffers the **singleton degeneracy** (§5).

### (d) Noack's energy models (Chad Musick's answer)

- **LinLog** (Noack, GD 2003 LNCS 2912 pp. 425–436 — the DOI cited on MO; extended in *Energy models for graph clustering*, JGAA 11(2), 2007): layout `p: V → ℝ^d` minimizing
  `U_LinLog(p) = Σ_{{u,v}∈E} ‖p_u − p_v‖ − Σ_{{u,v}⊆V} ln ‖p_u − p_v‖` (node repulsion);
  edge-repulsion variant weights the repulsion by `deg(u)·deg(v)`.
  Noack shows that in minimum-energy layouts the inter-cluster distance reflects (inversely) the **coupling density** `W(V₁,V₂)/(|V₁||V₂|)` (node repulsion) or `W(V₁,V₂)/(deg V₁·deg V₂)` (edge repulsion) — i.e. layouts are continuous relaxations of **density/normalized-cut clusterings**, matching reddoc's density idea (hedged on exact constants).
- *Modularity clustering is force-directed layout* (Noack, PRE 79, 026102, 2009): edge-repulsion LinLog-type energies are relaxations of Newman–Girvan modularity; node-repulsion corresponds to a modularity variant with node counts in the null model, `Σ_C [W(C,C)/W − (|C|/n)²]` — essentially **CPM at γ ≈ global density** (hedged).
- Musick's "many variants are NP-hard" agrees with §4(a)–(c). Gephi implements ForceAtlas2 (LinLog mode) and Louvain modularity (Blondel et al. 2008).

### (e) Bonus — the OP's own metric is a published software-engineering metric

"Cohesion/coupling" is software-design vocabulary. reddoc's density `e(C)/|C|²` is **exactly** the intra-connectivity `A_i = μ_i/N_i²` of **Bunch's Modularization Quality** (Mancoridis, Mitchell, Rorres, Chen, Gansner, IWPC 1998), on directed module-dependency graphs:
`MQ = (1/k) Σ_i A_i − (1/(k(k−1)/2)) Σ_{i<j} E_ij`, `E_ij = ε_ij/(2 N_i N_j)` (`MQ = A₁` if k = 1); later TurboMQ `Σ_i 2μ_i/(2μ_i + Σ_{j≠i}(ε_ij+ε_ji))`. Optimized by hill-climbing/GA (Bunch); I have not verified a published NP-hardness proof for MQ (hedged).

> [!WARNING]
> **Basic MQ merges disconnected components** (exact counterexample): `D = K₁₀^↔ ⊔ (u→v)`, loopless. Components `{K₁₀},{u,v}`: `MQ = ½(90/100 + 1/4) = 0.575`; `{V}`: `MQ = 91/144 ≈ 0.632`. Likewise `K₁₀^↔ ⊔ {z}`: `0.45` vs `90/121 ≈ 0.744`. Cause: averaging `A_i` over `k` punishes small/sparse blocks. Block-additive objectives never *strictly* prefer merging two blocks with no arcs between them: CPM with γ > 0 strictly separates (merge changes `H_γ` by `−2γ|C||D| < 0`); Leicht–Newman Q (merge changes Q by `−(k_C^out k_D^in + k_D^out k_C^in)/m² ≤ 0`) and TurboMQ `Σ_i 2μ_i/(2μ_i+ε_i)` (mediant inequality) only weakly separate — **ties occur**, e.g. `K₁₀^↔ ⊔ {z}`: TurboMQ `{V}` = 1 = components, Q `{V}` = 0 = components. The pathology comes from Mancoridis et al.'s `1/k` averaging (and coupling/`k=1` conventions), **not** from the OP's per-block density itself: additive `Σ_i A_i` keeps the two components (`0.9 + 0.25 = 1.15 > 0.632`), though additive density has the opposite (fragmentation) defect of §5. CPM is the block-additive, size-weighted form of the same density idea.

---

## 5. Degeneracies — what goes wrong and why

| Objective | Degenerate optimum | Reason / check |
|---|---|---|
| any `F(W_in, W_out)`, ↑ in `W_in`, ↓ in `W_out` (incl. `W_in − λW_out`, λ ≥ 0; `W_in/W_out`) | **`{V}`** (also any coarsening of weak components) | `{V}` attains max `W_in = W` and min `W_out = 0` *simultaneously* (conservation identity). Brute-force: 30 random digraphs × λ∈{0,.5,1,3} ✓. This is reddoc's own remark and PR #165556's theorem. |
| correlation clustering with all weights ≥ 0 (Suresh's literal wording) | `{V}` | same as above; needs negative weight on non-edges |
| CPM with `γ ≤ 0` (or `γ ≤ γ_min`) / `γ ≥ γ_max := max_{u≠v}(w(u,v)+w(v,u))/2` | `{V}` / singletons | verified ✓ |
| RatioCut `Σ_C W_out(C)/|C|` or NormalizedCut `Σ_C W_out(C)/vol(C)` **without** requiring `k ≥ 2` non-empty blocks | **`{V}`** (objective `0`) | `RatioCut({V}) = 0/|V| = 0` (`V ≠ ∅`), `NCut({V}) = 0/vol(V) = 0` (`vol(V) > 0`); must constrain `k ≥ 2` non-empty blocks |
| sum of densities `Σ_C e(C)/|C|²` (reddoc's metric aggregated additively) | **fragmentation** into tiny dense blocks | complete digraph `K₄`: pairs give 1.0 > `{V}`'s 0.75; `K₆`: three pairs 1.5 > 0.833 ✓ |
| average/min density `e(C)/(|C|(|C|−1))` | any partition into 2-cycles/arcs (density 1) | small blocks trivially dense |
| min `W_out` with `k ≥ 2` non-empty blocks, no balance | **isolates a low-degree vertex** | example in script: two bidirected triangles + pendant vertex ⇒ min 2-cut = `{V∖{6}}, {6}` (cost 2) ✓; normalized cut picks the natural triangles split ✓ |
| Basic MQ (Bunch 1998, averaged `A_i`) | **merges disconnected components** when one is small/sparse | `K₁₀^↔ ⊔ (u→v)`: `{V}` 0.632 > components 0.575 |
| min `W_out` with `k` blocks **allowed empty** | `{V}` + empties | empty blocks hide the constraint — Lean formalizations with `Fin k → …` labelings must demand surjectivity |

**Moral (well-posedness criterion).** A cohesion/coupling objective is non-degenerate only if it **trades a reward that favours merging against a penalty that favours splitting**: (1) penalize internal non-edges (CPM/correlation clustering, `γ ∈ (γ_min, γ_max)`); (2) subtract a null-model expectation (modularity); (3) normalize by size/volume **together with** forced `k ≥ 2` non-empty blocks (ratio/normalized cut, or 2-way conductance/sparsest cut over `∅ ⊂ S ⊂ V`); or (4) impose capacities/balance (k-way partitioning, `goal.md`). Edge counts alone ⇒ collapse; density alone ⇒ fragmentation.

---

## 6. Formalization Recommendations

Faithfulness is the review criterion. Because MO #84305 explicitly leaves the exact metric open, **no single mathematical objective is uniquely compelled by the source text**; any formalization must choose one canonical published reading and state that modeling choice transparently in its docstring. Candidate options:

1. **Bunch Basic MQ (`A_i = μ_i/N_i²`, Mancoridis et al., IWPC 1998) — literal published extension of reddoc's density remark.** Directly incorporates the OP's per-block density `e(C)/|C|²` alongside inter-block coupling density `ε_ij/(2 N_i N_j)` without introducing an external resolution parameter `γ`, and answers the OP's `"is there an algorithm"` via computable maximization (`Computable₂`); docstring must acknowledge both that finite enumeration witnesses computability (whereas poly-time optimization is outside Mathlib's complexity vocabulary) and Basic MQ's disconnected-component averaging pathology (§4e).
2. **CPM / density-threshold certificate.** Block-additive reading combining the OP's density proposal with "max cohesion, min coupling": for every finite weighted digraph and every `γ`, there exists a partition (`Finpartition (Finset.univ : Finset V)` or `Setoid V`) such that every block is γ-cohesive along every split (§4a (i)) and every pair of blocks is γ-loosely-coupled (§4a (ii)) (necessary local optimality conditions satisfied by every `H_γ` maximizer), though `γ` is a parameter not specified in the source.
3. **Direction-aware structural statement:** SCC partition is the unique `≤`-least (finest) partition with acyclic quotient (§3). True and genuinely directed, though reading "loose coupling" as "no cyclic dependency across blocks" is an extra interpretive step.
4. **Literal raw-count reading** — already open in PR #165556 (and explicitly rejected by the OP's comment); do not duplicate.
5. **NP-hardness / approximability claims:** true algorithmic answer in the literature, but impractical to state faithfully in Mathlib; document in the accompanying prose rather than in `main`.

Lean hygiene notes: count ordered pairs `u ≠ v` (self-loops constant), state weights `w : V → V → ℝ` with `0 ≤ w` or use `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`, field `Adj`) with `[DecidableRel G.Adj]`; for k-labelings require surjectivity; mind the "no double-quote character" rule only applies to proof files, but keep statements quote-free anyway. Verify every Mathlib identifier by compiling (PR #165556 relies on `SimpleGraph.fromRel`, `SimpleGraph.reachableSetoid`, `instDecidableRelReachable` and claims a local Lean 4.33.1 check).
