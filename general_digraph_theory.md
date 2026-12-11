# General Directed Graph Optimal Vertex Partitioning: Axiomatic Theory, Complexity Dichotomy, and Exact Algorithms

*Mathematical Foundations & Algorithmic Analysis for [Left to Solve `mo-84305`](https://lefttosolve.com/p/mo-84305) ([MathOverflow #84305](https://mathoverflow.net/questions/84305)), generalizing the 2-core rooted-tree special case ([goal.md](goal.md), [SOLUTION.md](SOLUTION.md)) to arbitrary cyclic weighted directed graphs.*

*Companion verified implementation: [general_digraph_solver.py](general_digraph_solver.py) · Machine-checked Lean 4 structural theorems (0 `sorry`s): [StructuralTheorems.lean](lean_project/MO84305/StructuralTheorems.lean) · Source & literature audit: [mo84305_source_analysis.md](mo84305_source_analysis.md) · Lean 4 LTS statement & proofs: [mo-84305.lean](statements/mo-84305.lean), [MainProof.lean](lean_project/MO84305/MainProof.lean), [mo84305_lean_and_proof.md](mo84305_lean_and_proof.md).*

---

## 1. Preliminaries, Partition Spaces, and Edge-Case Conventions

### 1.1 General Weighted Directed Graphs

Let $V$ be a finite non-empty vertex set of cardinality $n = |V| \ge 1$ (canonically $V = \{0, 1, \dots, n-1\}$). A **general weighted directed graph** is a triple $D = (V, E, w)$ equipped with a non-negative arc-weight function
$$
w : V \times V \to \mathbb{R}_{\ge 0}, \qquad E := \{(u, v) \in V \times V : w(u, v) > 0\},
$$
and, for source-charged multicast models, a non-negative vertex weight vector $r : V \to \mathbb{R}_{\ge 0}$. Unweighted simple digraphs correspond to $w(u, v) = \mathbf{1}\{(u, v) \in E\} \in \{0, 1\}$.

To eliminate every potential ambiguity regarding self-loops, antiparallel (bidirectional) arcs, and disconnected components:
1. **Antiparallel arcs**: For distinct vertices $u \ne v$, the ordered pairs $(u, v)$ and $(v, u)$ are distinct directed arcs carrying independent weights $w(u, v) \ge 0$ and $w(v, u) \ge 0$.
2. **Self-loops**: Diagonal entries $w(v, v) \ge 0$ are explicitly permitted. We decompose total arc weight into self-loop weight and off-diagonal weight:
   $$
   W_{\mathrm{loop}}(D) := \sum_{v \in V} w(v, v), \qquad W_{\mathrm{off}}(D) := \sum_{\substack{u, v \in V \\ u \ne v}} w(u, v), \qquad W_{\mathrm{tot}}(D) := \sum_{u, v \in V} w(u, v) = W_{\mathrm{loop}}(D) + W_{\mathrm{off}}(D).
   $$
3. **Neighborhoods and strengths**: For each $v \in V$, we distinguish the strict out-neighborhood $N^+(v) := \{u \in V \setminus \{v\} : w(v, u) > 0\}$ and closed out-star hyperedge $e_v := \{v\} \cup N^+(v)$. The out-strength and in-strength of $v$ (including self-loops, matching standard adjacency-sum conventions) are
   $$
   d_v^+ := \sum_{u \in V} w(v, u), \qquad d_v^- := \sum_{u \in V} w(u, v), \qquad \sum_{v \in V} d_v^+ = \sum_{v \in V} d_v^- = W_{\mathrm{tot}}(D) =: m.
   $$
   For any subsets $A, B \subseteq V$, we write $W(A, B) := \sum_{u \in A} \sum_{v \in B} w(u, v)$ and $W_{\mathrm{in}}^{\neq}(A) := \sum_{\substack{u, v \in A \\ u \ne v}} w(u, v) = W(A, A) - \sum_{v \in A} w(v, v)$.

### 1.2 Partition Spaces and Refinement Order

Conflating unordered non-empty set partitions with fixed-$k$ labeled mappings (which may leave blocks empty) causes severe degeneracies. We distinguish four exact spaces on $V$ ($n = |V| \ge 1$):

1. **Unordered set partitions (free $k$)**:
   $$
   \Pi(V) := \Bigl\{\mathcal{P} = \{C_1, \dots, C_k\} \subseteq 2^V : k \ge 1,\; \forall i,\, C_i \ne \emptyset,\; \forall i \ne j,\, C_i \cap C_j = \emptyset,\; \bigcup_{i=1}^k C_i = V\Bigr\},
   $$
   of cardinality $|\Pi(V)| = B_n$ (the $n$-th Bell number). Note that for $n = 1$, $\Pi(\{v_0\}) = \{\{\{v_0\}\}\}$ is a singleton, so the coarse 1-block partition $\mathcal{P}_{\mathrm{coarse}} := \{V\}$ and the fine singleton partition $\mathcal{P}_{\mathrm{sing}} := \{\{v\} : v \in V\}$ coincide; for all $n \ge 2$, $\mathcal{P}_{\mathrm{coarse}} \ne \mathcal{P}_{\mathrm{sing}}$.
2. **Exact-$k$ unordered non-empty partitions**: $\Pi_k(V) := \{\mathcal{P} \in \Pi(V) : |\mathcal{P}| = k\}$ for $1 \le k \le n$, of cardinality $S(n, k)$ (Stirling number of the second kind).
3. **Ordered non-empty partitions**: $\overrightarrow{\Pi}(V) := \{(C_1, \dots, C_k) : \{C_1, \dots, C_k\} \in \Pi(V),\, C_i \cap C_j = \emptyset \text{ for } i \ne j\}$.
4. **Capacity-constrained labeled $k$-core mappings**: Given $k \ge 2$ and integer capacities $\mathbf{B} = (B_0, \dots, B_{k-1}) \in \mathbb{Z}_{\ge 0}^k$,
   $$
   \mathcal{A}_k(V, \mathbf{B}) := \bigl\{P : V \to \{0, \dots, k-1\} : \forall i \in \{0, \dots, k-1\},\; |P^{-1}(i)| \le B_i\bigr\}.
   $$
   Here empty blocks $P^{-1}(i) = \emptyset$ are permitted (and forced when $B_i = 0$), and $\mathcal{A}_k(V, \mathbf{B}) \ne \emptyset \iff \sum_{i=0}^{k-1} B_i \ge n$.

On $\Pi(V)$, the **refinement partial order** $\mathcal{P}_1 \preceq \mathcal{P}_2$ ("$\mathcal{P}_1$ refines $\mathcal{P}_2$") holds iff $\forall C \in \mathcal{P}_1,\, \exists C' \in \mathcal{P}_2$ such that $C \subseteq C'$. Under $\preceq$, $(\Pi(V), \preceq)$ is a finite lattice with unique minimum $\mathcal{P}_{\mathrm{sing}}$ and unique maximum $\{V\}$.

Finally, let $G_{\mathrm{sym}}(D) = (V, E_{\mathrm{sym}})$ denote the undirected support graph with $E_{\mathrm{sym}} = \{\{u, v\} \in \binom{V}{2} : w(u, v) + w(v, u) > 0\}$. Its connected components define the **weak-connected-component partition** $\mathcal{P}_{\mathrm{WCC}}(D) \in \Pi(V)$, while mutual directed reachability in $(V, E)$ defines the **strongly-connected-component partition** $\mathcal{P}_{\mathrm{SCC}}(D) \in \Pi(V)$, satisfying $\mathcal{P}_{\mathrm{sing}} \preceq \mathcal{P}_{\mathrm{SCC}}(D) \preceq \mathcal{P}_{\mathrm{WCC}}(D) \preceq \{V\}$.

---

## 2. Axiomatic Classification of Cohesion-vs-Coupling Metrics

For any partition $\mathcal{P} \in \Pi(V)$, define total intra-cluster cohesion weight and inter-cluster coupling (cut) weight:
$$
W_{\mathrm{in}}(\mathcal{P}) := \sum_{C \in \mathcal{P}} W(C, C) = W_{\mathrm{loop}}(D) + \sum_{C \in \mathcal{P}} W_{\mathrm{in}}^{\neq}(C), \qquad
W_{\mathrm{out}}(\mathcal{P}) := \sum_{\substack{C, C' \in \mathcal{P} \\ C \ne C'}} W(C, C').
$$

### Theorem 1.1 (Fundamental Conservation & Monotone-Degeneracy Theorem)

*Let $D = (V, E, w)$ be any general weighted digraph ($n = |V| \ge 1$, $w \ge 0$).*

1. **Exact Conservation Law**: *For every $\mathcal{P} \in \Pi(V)$,*
   $$
   W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D) \qquad \text{and} \qquad W_{\mathrm{in}}^{\neq}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{off}}(D).
   $$
2. **Universal Coarse Optimality under Monotone Cohesion-Coupling**: *Let $F : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}$ be non-decreasing in its first argument and non-increasing in its second argument ($\forall x_1 \ge x_2 \ge 0,\; 0 \le y_1 \le y_2 \implies F(x_1, y_1) \ge F(x_2, y_2)$). Then the 1-block partition $\{V\}$ is a global maximizer of $\mathcal{P} \mapsto F(W_{\mathrm{in}}(\mathcal{P}), W_{\mathrm{out}}(\mathcal{P}))$ over $\Pi(V)$.*
3. **Exact Principal-Filter Characterization of Global Maximizers**: *For any function $F : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}$ strictly decreasing in cut weight along the conservation segment, i.e., $F(W_{\mathrm{tot}}(D) - \Delta, \Delta) < F(W_{\mathrm{tot}}(D), 0)$ for all $0 < \Delta \le W_{\mathrm{off}}(D)$ (which holds whenever $F$ satisfies (2) with strict monotonicity in at least one coordinate, and also for every linear combination $F(x, y) = x - \lambda y$ with $\lambda > -1$),*
   $$
   \arg\max_{\mathcal{P} \in \Pi(V)} F\bigl(W_{\mathrm{in}}(\mathcal{P}), W_{\mathrm{out}}(\mathcal{P})\bigr) = \bigl\{\mathcal{P} \in \Pi(V) : \mathcal{P}_{\mathrm{WCC}}(D) \preceq \mathcal{P}\bigr\}.
   $$
   *In particular, $\{V\}$ is the **unique** global maximizer if and only if $D$ is weakly connected (note: for $n = 1$, every digraph is weakly connected and $\Pi(V) = \{\{V\}\}$), and $\mathcal{P}_{\mathrm{WCC}}(D)$ is the unique $\preceq$-finest global maximizer.*

**Proof.**
(1) Since $\mathcal{P}$ partitions $V$ into pairwise disjoint blocks covering $V$, $V \times V$ decomposes as the disjoint union $\bigl(\bigsqcup_{C \in \mathcal{P}} C \times C\bigr) \sqcup \bigl(\bigsqcup_{C \ne C' \in \mathcal{P}} C \times C'\bigr)$. Summing $w(u, v)$ over $V \times V$ gives $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$. Since every diagonal pair $(v, v)$ lies in $C \times C$ for the unique $C \ni v$, subtracting $W_{\mathrm{loop}}(D)$ yields $W_{\mathrm{in}}^{\neq}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{off}}(D)$.

(2) Because $w \ge 0$, every $\mathcal{P} \in \Pi(V)$ satisfies $W_{\mathrm{out}}(\mathcal{P}) \ge 0 = W_{\mathrm{out}}(\{V\})$ and, by (1), $W_{\mathrm{in}}(\mathcal{P}) = W_{\mathrm{tot}}(D) - W_{\mathrm{out}}(\mathcal{P}) \le W_{\mathrm{tot}}(D) = W_{\mathrm{in}}(\{V\})$. Monotonicity of $F$ gives $F(W_{\mathrm{in}}(\mathcal{P}), W_{\mathrm{out}}(\mathcal{P})) \le F(W_{\mathrm{tot}}(D), 0) = F(W_{\mathrm{in}}(\{V\}), W_{\mathrm{out}}(\{V\}))$.

(3) Under strict monotonicity along $(W_{\mathrm{tot}}(D) - \Delta, \Delta)$ for $\Delta = W_{\mathrm{out}}(\mathcal{P}) \in [0, W_{\mathrm{off}}(D)]$, a partition $\mathcal{P} \in \Pi(V)$ attains the global maximum $F(W_{\mathrm{tot}}(D), 0)$ if and only if $W_{\mathrm{out}}(\mathcal{P}) = 0$. Since $w \ge 0$, $W_{\mathrm{out}}(\mathcal{P}) = 0$ holds iff there is no pair $u \ne v$ with $w(u, v) > 0$ (equivalently $\{u, v\} \in E_{\mathrm{sym}}$) whose endpoints lie in distinct blocks of $\mathcal{P}$. By induction along undirected paths in $G_{\mathrm{sym}}(D)$, this holds iff every connected component of $G_{\mathrm{sym}}(D)$ lies entirely within a single block of $\mathcal{P}$, i.e., $\mathcal{P}_{\mathrm{WCC}}(D) \preceq \mathcal{P}$. Finally, $\{\mathcal{P} \in \Pi(V) : \mathcal{P}_{\mathrm{WCC}}(D) \preceq \mathcal{P}\} = \{\{V\}\}$ iff $\mathcal{P}_{\mathrm{WCC}}(D) = \{V\}$, i.e., $D$ is weakly connected. $\blacksquare$

---

### Theorem 1.2 (Directed Acyclic Quotient Dual & Tarjan SCC Condensation)

*For any $\mathcal{P} \in \Pi(V)$, define the simple loopless quotient digraph $D / \mathcal{P} = (\mathcal{P}, E_{\mathcal{P}})$ by $(C, C') \in E_{\mathcal{P}} \iff C \ne C' \text{ and } W(C, C') > 0$, and let $\Pi_{\mathrm{acyc}}(D) := \{\mathcal{P} \in \Pi(V) : D / \mathcal{P} \text{ is a DAG}\}$.*

1. *A partition $\mathcal{P} \in \Pi(V)$ belongs to $\Pi_{\mathrm{acyc}}(D)$ if and only if its blocks admit an ordering $(C_1, \dots, C_k) \in \overrightarrow{\Pi}(V)$ with zero backward feedback weight $\sum_{1 \le j < i \le k} W(C_i, C_j) = 0$.*
2. *Every $\mathcal{P} \in \Pi_{\mathrm{acyc}}(D)$ satisfies $\mathcal{P}_{\mathrm{SCC}}(D) \preceq \mathcal{P}$, and $\mathcal{P}_{\mathrm{SCC}}(D) \in \Pi_{\mathrm{acyc}}(D)$. Consequently, $\mathcal{P}_{\mathrm{SCC}}(D)$ is the **unique $\preceq$-minimum (finest) acyclic-quotient partition** of $D$, computable in $O(|V| + |E|)$ time via Tarjan's algorithm.*
3. *(Strict Containment Caution): Unlike Theorem 1.1(3), for $n \ge 3$ the converse implication $\mathcal{P}_{\mathrm{SCC}}(D) \preceq \mathcal{P} \implies \mathcal{P} \in \Pi_{\mathrm{acyc}}(D)$ does **not** hold in general: $\Pi_{\mathrm{acyc}}(D)$ consists precisely of coarsenings of $\mathcal{P}_{\mathrm{SCC}}(D)$ whose induced partitions of the SCC set are order-convex in some topological ordering of the condensation DAG $D / \mathcal{P}_{\mathrm{SCC}}(D)$.*

**Proof.**
(1) Standard topological sorting: a finite loopless digraph $D / \mathcal{P}$ has no directed cycles iff its vertices $\mathcal{P}$ admit a linear ordering $(C_1, \dots, C_k)$ with no backward edge $(C_i, C_j) \in E_{\mathcal{P}}$ for $i > j$, which since $w \ge 0$ is equivalent to $\sum_{i > j} W(C_i, C_j) = 0$.

(2) Let $\mathcal{P} \in \Pi_{\mathrm{acyc}}(D)$, let $S \in \mathcal{P}_{\mathrm{SCC}}(D)$, and take $u, v \in S$. If $u \ne v$, mutual reachability in $(V, E)$ gives a closed directed walk $u = x_0 \to x_1 \to \dots \to x_r = u$ passing through $v$ with $w(x_t, x_{t+1}) > 0$. Projecting onto $D / \mathcal{P}$ and deleting consecutive duplicate blocks produces a closed walk in the loopless digraph $D / \mathcal{P}$. Since $D / \mathcal{P}$ is acyclic, this walk must have length $0$, so all $x_t$ (in particular $u$ and $v$) lie in the same block $C \in \mathcal{P}$; hence $\mathcal{P}_{\mathrm{SCC}}(D) \preceq \mathcal{P}$. Conversely, if $D / \mathcal{P}_{\mathrm{SCC}}(D)$ contained a directed cycle $S_1 \to S_2 \to \dots \to S_r \to S_1$ ($r \ge 2$, $S_1 \ne S_2$), stitching witness inter-SCC arcs with intra-SCC directed paths would make every vertex in $S_1 \cup S_2$ mutually reachable, contradicting maximality of SCCs. Thus $\mathcal{P}_{\mathrm{SCC}}(D) \in \Pi_{\mathrm{acyc}}(D)$ is the unique $\preceq$-least element of $\Pi_{\mathrm{acyc}}(D)$.

(3) Counterexample on $n = 3$: let $D$ be the directed path $0 \to 1 \to 2$ ($w(0, 1) = w(1, 2) = 1$). Then $D$ is a DAG, so $\mathcal{P}_{\mathrm{SCC}}(D) = \{\{0\}, \{1\}, \{2\}\}$, which refines $\mathcal{P} = \{\{0, 2\}, \{1\}\}$. Yet $D / \mathcal{P}$ has both $(\{0, 2\}, \{1\})$ (via $0 \to 1$) and $(\{1\}, \{0, 2\})$ (via $1 \to 2$), forming a 2-cycle. $\blacksquare$

---

### Theorem 1.3 (Symmetrization Invariance vs. Chiral Objectives & Escape Taxonomy)

*For $\mathcal{P} \in \Pi(V)$, let $\delta_{\mathcal{P}}(u, v) := \mathbf{1}\{\exists C \in \mathcal{P} : u \in C \wedge v \in C\}$ be the symmetric equivalence indicator.*

1. **Symmetrization Lemma**: *Any objective on $\Pi(V)$ of the form*
   $$
   \Psi(D, \mathcal{P}) = \Phi_0\bigl((|C|)_{C \in \mathcal{P}}, W_{\mathrm{loop}}(D)\bigr) + \sum_{C \in \mathcal{P}} g\bigl(|C|, W_{\mathrm{in}}^{\neq}(C)\bigr)
   $$
   *(plus any function of symmetric inter-block weights $W(C, C') + W(C', C)$ and block sizes) depends on the off-diagonal weights of $D$ **exclusively** through the symmetrized matrix $\bar{w}(u, v) := \frac{1}{2}(w(u, v) + w(v, u))$. In particular, reversing arbitrary arcs of $D$ without changing $w(u, v) + w(v, u)$ or $w(v, v)$ leaves $\Psi(D, \mathcal{P})$ invariant for every $\mathcal{P} \in \Pi(V)$.*
2. **Four Non-Degenerate Escape Mechanisms & Chirality Classification**: *To avoid Theorem 1.1's collapse to $\{V\}$ while preventing uncontrolled fragmentation into singletons or pairs (note that maximizing unpenalized sum of densities $\sum_{C \in \mathcal{P}} \frac{W(C, C)}{|C|^2}$ shatters a loopless bidirected 4-clique $K_4^{\leftrightarrow}$ into two pairs scoring $\frac{2}{4} + \frac{2}{4} = 1.0 > \frac{12}{16} = 0.75$), an objective must introduce a size/volume/non-edge trade-off:*
   - **(M1) Internal Non-Edge Penalty (Directed CPM)**: $\Phi_{\mathrm{CPM}}(\mathcal{P}; \gamma) = \sum_{C \in \mathcal{P}} (W_{\mathrm{in}}^{\neq}(C) - \gamma |C|(|C|-1))$ — *achiral* (symmetrization-invariant), *block-additive*.
   - **(M2) Asymmetric Null-Model Regularization (Leicht-Newman Directed Modularity)**: $Q_{\mathrm{dir}}(\mathcal{P}) = \frac{1}{m}\sum_{C \in \mathcal{P}} \sum_{u, v \in C} (w(u, v) - \frac{d_u^+ d_v^-}{m})$ — **genuinely chiral** (Theorem 3.1).
   - **(M3) Block-Capacity Constraints on Edge-Cut & Out-Star Hypergraph Multicast**: $\min_{P \in \mathcal{A}_k(V, \mathbf{B})} W_{\mathrm{out}}(P)$ (*achiral*) and $\min_{P \in \mathcal{A}_k(V, \mathbf{B})} C_{\mathrm{mcast}}(P)$ (**genuinely chiral**: on the 3-vertex out-star $0 \to 1, 0 \to 2$ with $r = (10, 1, 1)$ and $\mathbf{B} = (2, 1)$, optimal multicast cost is $10$, whereas reversing all arcs to the in-star $1 \to 0, 2 \to 0$ lowers optimal multicast cost to $1$).
   - **(M4) Volume/Density Quotient Normalization**: Ratio Cut, Sparsest Cut, Chung's Random-Walk Directed Conductance (*chiral*), Mancoridis Basic $\mathrm{MQ}_{1998}$, and Mitchell-Mancoridis $\mathrm{MQ}_{\mathrm{Turbo}}$.

**Proof of (1).** For every block $C \in \mathcal{P}$, pairing $(u, v)$ with $(v, u)$ for unordered pairs $\{u, v\} \in \binom{C}{2}$ gives $W_{\mathrm{in}}^{\neq}(C) = \sum_{\{u, v\} \in \binom{C}{2}} (w(u, v) + w(v, u)) = 2 \sum_{\{u, v\} \in \binom{C}{2}} \bar{w}(u, v)$, and similarly $W(C, C') + W(C', C) = 2 \sum_{u \in C, v \in C'} \bar{w}(u, v)$. $\blacksquare$

---

### Proposition 1.4 (Weak-Component Merging Pathology of Basic $\mathrm{MQ}_{1998}$ vs. Block-Additive Separation)

*Consider Mancoridis et al.'s (IWPC 1998) Basic Modularization Quality on $D$:*
$$
\mathrm{MQ}_{1998}(\mathcal{P}) := \begin{cases} A_1, & |\mathcal{P}| = 1, \\ \frac{1}{k}\sum_{i=1}^k A_i - \frac{1}{\binom{k}{2}}\sum_{1 \le i < j \le k} E_{ij}, & k = |\mathcal{P}| \ge 2, \end{cases}
\qquad A_i := \frac{W(C_i, C_i)}{|C_i|^2},\quad E_{ij} := \frac{W(C_i, C_j) + W(C_j, C_i)}{2 |C_i|\,|C_j|}.
$$

1. **Pathology of $\mathrm{MQ}_{1998}$**: *There exist digraphs with two completely disconnected non-trivial weak components $V = V_1 \sqcup V_2$ ($W(V_1, V_2) = W(V_2, V_1) = 0$, $W(V_1, V_1) > 0$, $W(V_2, V_2) > 0$) on which $\mathrm{MQ}_{1998}(\{V\}) > \mathrm{MQ}_{1998}(\{V_1, V_2\})$, i.e., global maximization of $\mathrm{MQ}_{1998}$ merges completely disconnected components.*
2. **Exact Normalized-Cut Identity & Component Separation of $\mathrm{MQ}_{\mathrm{Turbo}}$**: *For Mitchell & Mancoridis's (1999/2006) $\mathrm{MQ}_{\mathrm{Turbo}}(\mathcal{P}) := \sum_{C \in \mathcal{P} : W(C, C) > 0} \frac{2 W(C, C)}{2 W(C, C) + W(C, V \setminus C) + W(V \setminus C, C)}$, let $\mathrm{vol}_{\mathrm{tot}}(C) := \sum_{u \in C} (d_u^+ + d_u^-)$. Then $\mathrm{vol}_{\mathrm{tot}}(C) = 2 W(C, C) + W(C, V \setminus C) + W(V \setminus C, C)$, so*
   $$
   \mathrm{MQ}_{\mathrm{Turbo}}(\mathcal{P}) = k_{\mathrm{act}}(\mathcal{P}) - \sum_{\substack{C \in \mathcal{P} \\ W(C, C) > 0}} \frac{W(C, V \setminus C) + W(V \setminus C, C)}{\mathrm{vol}_{\mathrm{tot}}(C)},
   $$
   *where $k_{\mathrm{act}}(\mathcal{P}) := |\{C \in \mathcal{P} : W(C, C) > 0\}|$. Moreover, like Directed CPM ($\gamma > 0$) and Leicht-Newman $Q_{\mathrm{dir}}$, $\mathrm{MQ}_{\mathrm{Turbo}}$ strictly prefers separating any two disconnected components $V_1, V_2$ with $W(V_1, V_1) > 0$ and $W(V_2, V_2) > 0$ over merging them.*

**Proof.**
(1) Let $D = K_{10}^{\leftrightarrow} \sqcup (10 \to 11)$ on $n = 12$ vertices (loopless: vertices $\{0, \dots, 9\}$ form a complete bidirected 10-clique with $10 \times 9 = 90$ unit arcs, and $\{10, 11\}$ carries the single unit arc $10 \to 11$, with zero arcs between $\{0, \dots, 9\}$ and $\{10, 11\}$). On the true weak-component partition $\mathcal{P}_{\mathrm{WCC}} = \{\{0, \dots, 9\}, \{10, 11\}\}$ ($k = 2$, $E_{12} = 0$), we have $A_1 = \frac{90}{100} = \frac{9}{10}$ and $A_2 = \frac{1}{4}$, so
$$
\mathrm{MQ}_{1998}(\mathcal{P}_{\mathrm{WCC}}) = \frac{1}{2}\left(\frac{9}{10} + \frac{1}{4}\right) = \frac{23}{40} = 0.575.
$$
On the merged 1-block partition $\{V\}$ ($k = 1$, $|V| = 12$, $W(V, V) = 91$), we have
$$
\mathrm{MQ}_{1998}(\{V\}) = \frac{91}{144} \approx 0.63194 > 0.575 = \mathrm{MQ}_{1998}(\mathcal{P}_{\mathrm{WCC}}).
$$
(Even if all $10$ self-loops are added to $K_{10}^{\leftrightarrow}$ so $A_1 = 1$, $\mathrm{MQ}_{1998}(\mathcal{P}_{\mathrm{WCC}}) = \frac{1}{2}(1 + \frac{1}{4}) = 0.625 < \frac{101}{144} \approx 0.70139 = \mathrm{MQ}_{1998}(\{V\})$.)

(2) Expanding $\mathrm{vol}_{\mathrm{tot}}(C) = \sum_{u \in C}\sum_{v \in V} (w(u, v) + w(v, u)) = 2 W(C, C) + W(C, V \setminus C) + W(V \setminus C, C)$ yields $\frac{2 W(C, C)}{\mathrm{vol}_{\mathrm{tot}}(C)} = 1 - \frac{W(C, V \setminus C) + W(V \setminus C, C)}{\mathrm{vol}_{\mathrm{tot}}(C)}$ whenever $W(C, C) > 0$. If $C = C_1 \sqcup C_2$ merges two subsets with $W(C_1, C_2) = W(C_2, C_1) = 0$ and $W(C_1, C_1) > 0, W(C_2, C_2) > 0$ (and no external edges, or more generally when $C_1, C_2$ lie in distinct weak components so $\mathrm{cut}(C_1 \sqcup C_2) = \mathrm{cut}(C_1) + \mathrm{cut}(C_2)$), let $a_t = 2 W(C_t, C_t) > 0$ and $b_t = \mathrm{cut}(C_t) \ge 0$ for $t \in \{1, 2\}$. Splitting $C$ into $C_1, C_2$ gives $\frac{a_1}{a_1 + b_1} + \frac{a_2}{a_2 + b_2}$, whereas merging gives $\frac{a_1 + a_2}{a_1 + a_2 + b_1 + b_2}$. Since $\frac{a_1}{a_1 + b_1} \ge \frac{a_1}{a_1 + a_2 + b_1 + b_2}$ and $\frac{a_2}{a_2 + b_2} > \frac{a_2}{a_1 + a_2 + b_1 + b_2}$ (as $a_1, a_2 > 0$), splitting strictly increases $\mathrm{MQ}_{\mathrm{Turbo}}$. Similarly, splitting $C = C_1 \sqcup C_2$ across disconnected weak components strictly increases $\Phi_{\mathrm{CPM}}(\cdot; \gamma)$ by $+2\gamma |C_1|\,|C_2| > 0$ for all $\gamma > 0$, and strictly increases $Q_{\mathrm{dir}}$ by $+\frac{d_{C_1}^+ d_{C_2}^- + d_{C_2}^+ d_{C_1}^-}{m^2} > 0$ whenever $W(C_1, C_1) > 0$ and $W(C_2, C_2) > 0$ (since then $d_{C_t}^+ \ge W(C_t, C_t) > 0$ and $d_{C_t}^- \ge W(C_t, C_t) > 0$). $\blacksquare$

---

## 3. Directed CPM & Leicht-Newman Modularity: Phase Transitions, Sharp Bounds, and Chirality

### Theorem 2.1 (Exact Phase Transitions, Tournament Collapse & Comparative Statics for Directed CPM)

*For any general weighted digraph $D = (V, E, w)$ and resolution parameter $\gamma \in \mathbb{R}$, define the off-diagonal and total Directed Constant Potts Model objectives on $\Pi(V)$:*
$$
\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) := \sum_{C \in \mathcal{P}} \Bigl(W_{\mathrm{in}}^{\neq}(C) - \gamma |C|(|C|-1)\Bigr), \qquad
\Phi_{\mathrm{CPM}}^{\mathrm{tot}}(\mathcal{P}; \gamma) := \sum_{C \in \mathcal{P}} \Bigl(W(C, C) - \gamma |C|(|C|-1)\Bigr).
$$

1. **Self-Loop Maximizer Invariance & Pairwise Correlation-Clustering Form**: *For all $\mathcal{P} \in \Pi(V)$, $\Phi_{\mathrm{CPM}}^{\mathrm{tot}}(\mathcal{P}; \gamma) = W_{\mathrm{loop}}(D) + \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma)$, so both share the exact same maximizer set $\arg\max_{\mathcal{P} \in \Pi(V)}$, and*
   $$
   \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) = \sum_{C \in \mathcal{P}} \sum_{\{u, v\} \in \binom{C}{2}} \bigl(w(u, v) + w(v, u) - 2\gamma\bigr).
   $$
2. **Exact Multiway-Equals-Bipartition Phase-Transition Thresholds ($n = |V| \ge 2$)**: *Define*
   $$
   \gamma_{\min}(D) := \min_{\emptyset \subsetneq S \subsetneq V} \frac{W(S, V \setminus S) + W(V \setminus S, S)}{2 |S|(n - |S|)}, \qquad
   \gamma_{\max}(D) := \max_{\{u, v\} \in \binom{V}{2}} \frac{w(u, v) + w(v, u)}{2}.
   $$
   *Then $0 \le \gamma_{\min}(D) \le \frac{W_{\mathrm{off}}(D)}{n(n-1)} \le \gamma_{\max}(D)$, with $\gamma_{\min}(D) > 0 \iff D$ is weakly connected, and:*
   - **Coarse Collapse**: $\{V\} \in \arg\max_{\mathcal{P} \in \Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) \iff \gamma \le \gamma_{\min}(D)$, *and $\{V\}$ is the **unique** maximizer $\iff \gamma < \gamma_{\min}(D)$.*
   - **Singleton Collapse**: $\mathcal{P}_{\mathrm{sing}} \in \arg\max_{\mathcal{P} \in \Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) \iff \gamma \ge \gamma_{\max}(D)$, *and $\mathcal{P}_{\mathrm{sing}}$ is the **unique** maximizer $\iff \gamma > \gamma_{\max}(D)$.*
   - **Non-Degenerate Interval & Tournament Collapse**: $\gamma_{\min}(D) = \gamma_{\max}(D)$ *holds **if and only if** $w(u, v) + w(v, u) = c$ is constant across all $\{u, v\} \in \binom{V}{2}$. In particular, for **every unweighted tournament** $T = (V, E)$ (cyclic or transitive), $\gamma_{\min}(T) = \gamma_{\max}(T) = \frac{1}{2}$: $\{V\}$ is uniquely optimal for $\gamma < \frac{1}{2}$, $\mathcal{P}_{\mathrm{sing}}$ is uniquely optimal for $\gamma > \frac{1}{2}$, and at $\gamma = \frac{1}{2}$ every partition $\mathcal{P} \in \Pi(V)$ satisfies $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \frac{1}{2}) = 0$.*
3. **Comparative Statics Monotonicity**: *Let $N_{\mathrm{in}}(\mathcal{P}) := \sum_{C \in \mathcal{P}} |C|(|C|-1)$. For any $-\infty < \gamma_1 < \gamma_2 < +\infty$ and any maximizers $\mathcal{P}_1 \in \arg\max_{\Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(\cdot; \gamma_1)$ and $\mathcal{P}_2 \in \arg\max_{\Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(\cdot; \gamma_2)$, we have $N_{\mathrm{in}}(\mathcal{P}_1) \ge N_{\mathrm{in}}(\mathcal{P}_2)$ and $W_{\mathrm{in}}^{\neq}(\mathcal{P}_1) \ge W_{\mathrm{in}}^{\neq}(\mathcal{P}_2)$.*
4. **Necessary Local Equilibrium Certificate (Traag et al.)**: *Every global maximizer $\mathcal{P}^* \in \arg\max_{\Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(\cdot; \gamma)$ satisfies: (i) for every $C \in \mathcal{P}^*$ and every non-trivial split $C = S \sqcup T$ ($S, T \ne \emptyset$), $W(S, T) + W(T, S) \ge 2\gamma |S|\,|T|$; and (ii) for every pair of distinct blocks $C \ne D \in \mathcal{P}^*$, $W(C, D) + W(D, C) \le 2\gamma |C|\,|D|$.*

**Proof.**
(1) $\sum_{C \in \mathcal{P}} W(C, C) = \sum_{C \in \mathcal{P}} (\sum_{v \in C} w(v, v) + W_{\mathrm{in}}^{\neq}(C)) = W_{\mathrm{loop}}(D) + \sum_{C \in \mathcal{P}} W_{\mathrm{in}}^{\neq}(C)$. Inside each block $C$, $|C|(|C|-1) = 2 \binom{|C|}{2}$, so grouping $(u, v)$ and $(v, u)$ gives $\sum_{\{u, v\} \in \binom{C}{2}} (w(u, v) + w(v, u) - 2\gamma)$.

(2) Assume $n \ge 2$. First consider $\{V\}$. For any $\mathcal{P} \in \Pi(V) \setminus \{\{V\}\}$, let $N_{\mathrm{out}}(\mathcal{P}) := n(n-1) - N_{\mathrm{in}}(\mathcal{P}) = \sum_{C \ne C' \in \mathcal{P}} |C|\,|C'| > 0$. By Theorem 1.1(1),
$$
\Phi_{\mathrm{CPM}}^{\neq}(\{V\}; \gamma) - \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) = \bigl(W_{\mathrm{off}}(D) - \gamma n(n-1)\bigr) - \bigl(W_{\mathrm{off}}(D) - W_{\mathrm{out}}(\mathcal{P}) - \gamma(n(n-1) - N_{\mathrm{out}}(\mathcal{P}))\bigr) = W_{\mathrm{out}}(\mathcal{P}) - \gamma N_{\mathrm{out}}(\mathcal{P}).
$$
Thus $\{V\}$ is optimal iff $\gamma \le \min_{\mathcal{P} \in \Pi(V) \setminus \{\{V\}\}} \frac{W_{\mathrm{out}}(\mathcal{P})}{N_{\mathrm{out}}(\mathcal{P})}$, and uniquely optimal iff strict inequality holds. We now show this multiway minimum equals the 2-way minimum $\gamma_{\min}(D)$. Every 2-partition $\{S, V \setminus S\}$ ($\emptyset \subsetneq S \subsetneq V$) belongs to $\Pi(V) \setminus \{\{V\}\}$ with $\frac{W_{\mathrm{out}}}{N_{\mathrm{out}}} = \frac{W(S, V \setminus S) + W(V \setminus S, S)}{2 |S|(n - |S|)}$, giving $\le \gamma_{\min}(D)$. Conversely, for any $\mathcal{P} = \{C_1, \dots, C_k\}$ with $k \ge 2$, each $C_i$ satisfies $\emptyset \subsetneq C_i \subsetneq V$, $\sum_{i=1}^k (W(C_i, V \setminus C_i) + W(V \setminus C_i, C_i)) = 2 W_{\mathrm{out}}(\mathcal{P})$, and $\sum_{i=1}^k 2 |C_i|(n - |C_i|) = 2 N_{\mathrm{out}}(\mathcal{P})$. By the mediant inequality ($\frac{\sum_i a_i}{\sum_i b_i} \ge \min_i \frac{a_i}{b_i}$ for $b_i > 0$),
$$
\frac{W_{\mathrm{out}}(\mathcal{P})}{N_{\mathrm{out}}(\mathcal{P})} = \frac{\sum_{i=1}^k \bigl(W(C_i, V \setminus C_i) + W(V \setminus C_i, C_i)\bigr)}{\sum_{i=1}^k 2 |C_i|(n - |C_i|)} \ge \min_{1 \le i \le k} \frac{W(C_i, V \setminus C_i) + W(V \setminus C_i, C_i)}{2 |C_i|(n - |C_i|)} \ge \gamma_{\min}(D).
$$
Next consider $\mathcal{P}_{\mathrm{sing}}$, for which $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}_{\mathrm{sing}}; \gamma) = 0$. If $\gamma \ge \gamma_{\max}(D)$ (resp. $\gamma > \gamma_{\max}(D)$), then every pair $\{u, v\} \in \binom{V}{2}$ satisfies $w(u, v) + w(v, u) - 2\gamma \le 0$ (resp. $< 0$). Since every $\mathcal{P} \in \Pi(V) \setminus \{\mathcal{P}_{\mathrm{sing}}\}$ has $\bigsqcup_{C \in \mathcal{P}} \binom{C}{2} \ne \emptyset$, $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) \le 0$ (resp. $< 0$). Conversely, if $\gamma < \gamma_{\max}(D)$ (resp. $\gamma \le \gamma_{\max}(D)$), choose $\{u^*, v^*\}$ achieving $\frac{1}{2}(w(u^*, v^*) + w(v^*, u^*)) = \gamma_{\max}(D)$; the partition $\mathcal{P}' = \{\{u^*, v^*\}\} \cup \{\{x\} : x \notin \{u^*, v^*\}\} \ne \mathcal{P}_{\mathrm{sing}}$ achieves $2(\gamma_{\max}(D) - \gamma) > 0$ (resp. $\ge 0$), refuting optimality (resp. unique optimality) of $\mathcal{P}_{\mathrm{sing}}$.

Furthermore, averaging $\frac{W(S, V \setminus S) + W(V \setminus S, S)}{2|S|(n-|S|)}$ over all 2-partitions with $|S| = 1$ (or comparing every term in the numerator of $W(S, V \setminus S) + W(V \setminus S, S) \le 2 \gamma_{\max}(D) |S|(n-|S|)$) gives $\gamma_{\min}(D) \le \frac{W_{\mathrm{off}}(D)}{n(n-1)} \le \gamma_{\max}(D)$. Equality $\gamma_{\min}(D) = \gamma_{\max}(D)$ forces $\frac{W_{\mathrm{off}}(D)}{n(n-1)} = \gamma_{\max}(D)$, which since $\frac{1}{2}(w(u, v) + w(v, u)) \le \gamma_{\max}(D)$ for all $\binom{n}{2}$ pairs holds iff $w(u, v) + w(v, u) = 2\gamma_{\max}(D)$ for every $\{u, v\} \in \binom{V}{2}$ (Conversely, if $w(u, v) + w(v, u) \equiv c$, then $W(S, V \setminus S) + W(V \setminus S, S) = c |S|(n-|S|)$, so $\gamma_{\min}(D) = \gamma_{\max}(D) = c/2$). In any unweighted tournament $T$, $w(u, v) + w(v, u) = 1$ for all $u \ne v$, yielding $c/2 = 1/2$.

(3) Optimality of $\mathcal{P}_1$ at $\gamma_1$ and $\mathcal{P}_2$ at $\gamma_2$ gives $W_{\mathrm{in}}^{\neq}(\mathcal{P}_1) - \gamma_1 N_{\mathrm{in}}(\mathcal{P}_1) \ge W_{\mathrm{in}}^{\neq}(\mathcal{P}_2) - \gamma_1 N_{\mathrm{in}}(\mathcal{P}_2)$ and $W_{\mathrm{in}}^{\neq}(\mathcal{P}_2) - \gamma_2 N_{\mathrm{in}}(\mathcal{P}_2) \ge W_{\mathrm{in}}^{\neq}(\mathcal{P}_1) - \gamma_2 N_{\mathrm{in}}(\mathcal{P}_1)$. Adding both inequalities yields $(\gamma_2 - \gamma_1)(N_{\mathrm{in}}(\mathcal{P}_1) - N_{\mathrm{in}}(\mathcal{P}_2)) \ge 0$, so $N_{\mathrm{in}}(\mathcal{P}_1) \ge N_{\mathrm{in}}(\mathcal{P}_2)$ since $\gamma_2 > \gamma_1$. If $\gamma_1 \ge 0$, rearranging the first inequality gives $W_{\mathrm{in}}^{\neq}(\mathcal{P}_1) - W_{\mathrm{in}}^{\neq}(\mathcal{P}_2) \ge \gamma_1(N_{\mathrm{in}}(\mathcal{P}_1) - N_{\mathrm{in}}(\mathcal{P}_2)) \ge 0$; if $\gamma_1 < 0 \le \gamma_{\min}(D)$ (which holds for every digraph since $\gamma_{\min}(D) \ge 0$, including $\gamma_{\min}(D) = 0$ on weakly disconnected digraphs), strict inequality $\gamma_1 < \gamma_{\min}(D)$ and Part (2) force $\mathcal{P}_1 = \{V\}$ uniquely, so $W_{\mathrm{in}}^{\neq}(\mathcal{P}_1) = W_{\mathrm{off}}(D) \ge W_{\mathrm{in}}^{\neq}(\mathcal{P}_2)$ still holds.

(4) Splitting $C \in \mathcal{P}^*$ into $S \sqcup T$ changes $\Phi_{\mathrm{CPM}}^{\neq}$ by $-(W(S, T) + W(T, S)) + 2\gamma |S|\,|T| \le 0$; merging $C \ne D \in \mathcal{P}^*$ into $C \cup D$ changes $\Phi_{\mathrm{CPM}}^{\neq}$ by $+(W(C, D) + W(D, C)) - 2\gamma |C|\,|D| \le 0$. $\blacksquare$

---

### Theorem 3.1 (Sharp Universal Range Bounds & Flux-Imbalance Chirality Identity for Leicht-Newman Directed Modularity)

*Let $D = (V, E, w)$ be any general weighted digraph (allowing self-loops and antiparallel arcs) with positive total weight $m = W_{\mathrm{tot}}(D) > 0$. Define Leicht-Newman Directed Modularity on $\Pi(V)$:*
$$
Q_{\mathrm{dir}}(D, \mathcal{P}) := \frac{1}{m} \sum_{C \in \mathcal{P}} \sum_{u, v \in C} \left(w(u, v) - \frac{d_u^+ d_v^-}{m}\right) = \sum_{C \in \mathcal{P}} \bigl(e_C - a_C^+ a_C^-\bigr),
$$
*where $e_C := \frac{W(C, C)}{m}$, $a_C^+ := \frac{\sum_{u \in C} d_u^+}{m}$, and $a_C^- := \frac{\sum_{v \in C} d_v^-}{m}$.*

1. **Sharp Universal Bounds**: *For every $\mathcal{P} \in \Pi(V)$ with $k = |\mathcal{P}| \in \{1, \dots, n\}$,*
   $$
   -\frac{1}{2} \le Q_{\mathrm{dir}}(D, \mathcal{P}) \le 1 - \frac{1}{k} \le 1 - \frac{1}{n}.
   $$
   - *Upper equality $Q_{\mathrm{dir}}(D, \mathcal{P}) = 1 - \frac{1}{k}$ holds **if and only if** $W_{\mathrm{out}}(\mathcal{P}) = 0$ and $W(C, C) = \frac{m}{k}$ for every block $C \in \mathcal{P}$ (trivially satisfied at $k = 1$, where $Q_{\mathrm{dir}}(D, \{V\}) = 0$ identically).*
   - *Lower equality $Q_{\mathrm{dir}}(D, \mathcal{P}) = -\frac{1}{2}$ holds **if and only if** $W_{\mathrm{in}}(\mathcal{P}) = 0$ and $\mathcal{P}$ consists of two active blocks $C_1, C_2$ satisfying $W(C_1, C_2) = W(C_2, C_1) = \frac{m}{2}$ together with zero or more isolated 0-weight blocks.*
2. **Exact Net-Flux Imbalance Decomposition & Eulerian Equivalence**: *Let $D_{\mathrm{sym}}$ be the symmetrized digraph with weight matrix $w^{\mathrm{sym}}(u, v) := w(u, v) + w(v, u)$ (total weight $2m$), whose directed modularity $Q_{\mathrm{dir}}(D_{\mathrm{sym}}, \mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P})$ equals standard undirected Newman-Girvan modularity. Then for **every** $\mathcal{P} \in \Pi(V)$,*
   $$
   Q_{\mathrm{dir}}(D, \mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P}) + \frac{1}{4 m^2} \sum_{C \in \mathcal{P}} \bigl(W(C, V \setminus C) - W(V \setminus C, C)\bigr)^2.
   $$
   *Consequently, $Q_{\mathrm{dir}}(D, \mathcal{P}) \ge Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P})$ for all $\mathcal{P} \in \Pi(V)$, and the functional equality $Q_{\mathrm{dir}}(D, \cdot) \equiv Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \cdot)$ holds across all $\mathcal{P} \in \Pi(V)$ **if and only if** $D$ is **strength-balanced (Eulerian)**, i.e., $d_v^+ = d_v^-$ for all $v \in V$.*
3. **Explicit Arc-Reversal Chirality**: *Reversing a single arc of the directed 4-cycle $D_{\mathrm{eul}} = \{(0,1), (1,2), (2,3), (3,0)\}$ to $D_{\mathrm{chir}} = \{(0,1), (1,2), (2,3), (0,3)\}$ preserves $D_{\mathrm{sym}}$ identically, yet shifts the global maximum of $Q_{\mathrm{dir}}$ from $\max_{\Pi(V)} Q_{\mathrm{dir}}(D_{\mathrm{eul}}, \cdot) = 0$ to $\max_{\Pi(V)} Q_{\mathrm{dir}}(D_{\mathrm{chir}}, \cdot) = Q_{\mathrm{dir}}(D_{\mathrm{chir}}, \{\{0, 1\}, \{2, 3\}\}) = +\frac{1}{8}$.*

**Proof.**
(1) **Upper bound**: For $k = 1$, $\mathcal{P} = \{V\}$ has $e_V = a_V^+ = a_V^- = 1$, so $Q_{\mathrm{dir}}(D, \{V\}) = 0 = 1 - \frac{1}{1}$. Assume $k \ge 2$. Since $w \ge 0$, every block $C \in \mathcal{P}$ satisfies $a_C^+ \ge e_C \ge 0$ and $a_C^- \ge e_C \ge 0$, hence $a_C^+ a_C^- \ge e_C^2$. Let $S := \sum_{C \in \mathcal{P}} e_C \in [0, 1]$. By Cauchy-Schwarz, $\sum_{C \in \mathcal{P}} e_C^2 \ge \frac{S^2}{k}$, so
$$
Q_{\mathrm{dir}}(D, \mathcal{P}) \le \sum_{C \in \mathcal{P}} (e_C - e_C^2) \le S - \frac{S^2}{k}.
$$
Notice that $\bigl(1 - \frac{1}{k}\bigr) - \bigl(S - \frac{S^2}{k}\bigr) = \frac{1}{k}(1 - S)(k - 1 - S) \ge 0$ because $S \in [0, 1]$ and $k - 1 - S \ge 1 - S \ge 0$ (for $k = 2$ this gap is $\frac{(1 - S)^2}{2}$, and for $k \ge 3$ we have $k - 1 - S \ge 1 > 0$; in both cases the gap vanishes iff $S = 1$). Hence equality holds iff $a_C^+ = a_C^- = e_C$ for all $C$, $S = 1$ (equivalent to $W_{\mathrm{out}}(\mathcal{P}) = 0$), and Cauchy-Schwarz holds with equality, i.e., $e_C = \frac{1}{k}$ for every $C \in \mathcal{P}$.

**Lower bound**: Write $x_C := a_C^+ - e_C = \frac{W(C, V \setminus C)}{m} \ge 0$, $y_C := a_C^- - e_C = \frac{W(V \setminus C, C)}{m} \ge 0$, and $\omega := \frac{W_{\mathrm{out}}(\mathcal{P})}{m} = \sum_{C \in \mathcal{P}} x_C = \sum_{C \in \mathcal{P}} y_C \in [0, 1]$. Note that $\sum_{C' \in \mathcal{P}} e_{C'} + \omega = 1$, so $e_C + \omega \le 1$. Moreover, every arc leaving $C$ to $V \setminus C$ enters some $C' \ne C$, so $x_C \le \sum_{C' \ne C} y_{C'} = \omega - y_C$, yielding $s_C := x_C + y_C \in [0, \omega]$ and $e_C + x_C + y_C \le e_C + \omega \le 1$. Expanding each summand gives
$$
e_C - a_C^+ a_C^- = e_C - (e_C + x_C)(e_C + y_C) = e_C(1 - e_C - x_C - y_C) - x_C y_C \ge -x_C y_C \ge -\frac{s_C^2}{4},
$$
by $e_C(1 - e_C - x_C - y_C) \ge 0$ and AM-GM. Since $0 \le s_C \le \omega$ for all $C$ and $\sum_{C \in \mathcal{P}} s_C = 2\omega$, we have $\sum_{C \in \mathcal{P}} s_C^2 \le \omega \sum_{C \in \mathcal{P}} s_C = 2\omega^2$. Thus
$$
Q_{\mathrm{dir}}(D, \mathcal{P}) \ge -\frac{1}{4} \sum_{C \in \mathcal{P}} s_C^2 \ge -\frac{\omega^2}{2} \ge -\frac{1}{2}.
$$
Equality $-\frac{1}{2}$ requires $\omega = 1$ (i.e., $W_{\mathrm{in}}(\mathcal{P}) = 0$, forcing $e_C = 0$ for all $C$), $s_C \in \{0, 1\}$ for all $C$ with $\sum_C s_C = 2$ (forcing exactly two blocks $C_1, C_2$ with $s_{C_1} = s_{C_2} = 1$ and all other blocks having $x_C = y_C = e_C = 0$), and AM-GM equality $x_{C_t} = y_{C_t} = \frac{1}{2}$ for $t \in \{1, 2\}$, i.e., $W(C_1, C_2) = W(C_2, C_1) = \frac{m}{2}$.

(2) In $D_{\mathrm{sym}}$, vertex $u$ has out- and in-strength $d_u^+ + d_u^-$ and total weight is $2m$, so
$$
Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P}) = \sum_{C \in \mathcal{P}} \left(e_C - \left(\frac{a_C^+ + a_C^-}{2}\right)^2\right).
$$
Subtracting from $Q_{\mathrm{dir}}(D, \mathcal{P}) = \sum_{C \in \mathcal{P}} (e_C - a_C^+ a_C^-)$ and using $\bigl(\frac{a_C^+ + a_C^-}{2}\bigr)^2 - a_C^+ a_C^- = \frac{1}{4}(a_C^+ - a_C^-)^2$ together with $a_C^+ - a_C^- = (e_C + x_C) - (e_C + y_C) = \frac{W(C, V \setminus C) - W(V \setminus C, C)}{m}$ proves the exact identity. If $d_v^+ = d_v^-$ for all $v \in V$, then $a_C^+ = a_C^-$ for every $C \subseteq V$, so the flux term vanishes identically. Conversely, if $n = 1$, $d_{v_0}^+ = W_{\mathrm{tot}}(D) = d_{v_0}^-$ holds trivially; if $n \ge 2$ and the flux term vanishes for every $\mathcal{P} \in \Pi(V)$, testing the 2-partitions $\{\{v\}, V \setminus \{v\}\}$ forces $W(\{v\}, V \setminus \{v\}) - W(V \setminus \{v\}, \{v\}) = d_v^+ - d_v^- = 0$ for every $v \in V$.

(3) On $D_{\mathrm{eul}}$ ($m = 4$), $d_v^+ = d_v^- = 1$ for all $v$, so $Q_{\mathrm{dir}}(D_{\mathrm{eul}}, \mathcal{P}) = Q_{\mathrm{NG}}(C_4^{\mathrm{sym}}, \mathcal{P}) \le 0$ (verified across all $B_4 = 15$ partitions: $\{V\}$ and $\{\{0,1\},\{2,3\}\}$ and $\{\{1,2\},\{3,0\}\}$ achieve $0$, all others $< 0$). On $D_{\mathrm{chir}}$ ($m = 4$), $D_{\mathrm{sym}} = C_4^{\mathrm{sym}}$ is unchanged, while for $\mathcal{P}^* = \{\{0, 1\}, \{2, 3\}\}$, $W(\{0, 1\}, \{2, 3\}) = 2$ and $W(\{2, 3\}, \{0, 1\}) = 0$, giving $Q_{\mathrm{dir}}(D_{\mathrm{chir}}, \mathcal{P}^*) = 0 + \frac{1}{4 \cdot 16}(2^2 + (-2)^2) = +\frac{8}{64} = +\frac{1}{8}$. $\blacksquare$

---

## 4. Capacity-Constrained Cut, Out-Star Hypergraph Multicast, and Complexity Dichotomy

### 4.1 General-Digraph $k$-Way Cut and Out-Star Multicast Formulations

Let $D = (V, E, w)$ carry source multicast weights $r : V \to \mathbb{R}_{\ge 0}$, and let $P \in \mathcal{A}_k(V, \mathbf{B})$ be a capacity-feasible $k$-core assignment ($k \ge 2$). Extending [goal.md](goal.md) from 2-core rooted trees to arbitrary cyclic digraphs and $k \ge 2$ blocks yields three canonical objectives:

1. **Weighted Directed Inter-Block Edge-Cut**:
   $$
   W_{\mathrm{out}}(P) := \sum_{\substack{(u, v) \in V \times V \\ P(u) \ne P(v)}} w(u, v).
   $$
2. **Binary Source-Exit Multicast Cost** (shared global broadcast bus):
   $$
   C_{\mathrm{exit}}(P) := \sum_{v \in V} r_v \, \mathbf{1}\bigl\{\exists u \in N^+(v) : P(u) \ne P(v)\bigr\}.
   $$
3. **$(K-1)$ Destination-Core Connectivity Multicast Cost** (point-to-multipoint per remote core, intra-core fanout free):
   $$
   C_{\mathrm{conn}}(P) := \sum_{v \in V} r_v \, \bigl(|\{P(u) : u \in e_v\}| - 1\bigr) = \sum_{v \in V} r_v \sum_{i \ne P(v)} \mathbf{1}\bigl\{N^+(v) \cap P^{-1}(i) \ne \emptyset\bigr\},
   $$
   where $e_v = \{v\} \cup N^+(v)$. Notice that self-loops $(v, v)$ never affect $W_{\mathrm{out}}(P)$, $C_{\mathrm{exit}}(P)$, or $C_{\mathrm{conn}}(P)$, and **at $k = 2$ cores, $C_{\mathrm{conn}}(P) \equiv C_{\mathrm{exit}}(P)$ identically**, recovering the exact objective $C(P)$ of [goal.md](goal.md) (for $k \ge 3$, $C_{\mathrm{exit}}(P) \le C_{\mathrm{conn}}(P) \le (k-1) C_{\mathrm{exit}}(P)$, with strict separation e.g. on $0 \to 1, 0 \to 2$ at $k = 3, \mathbf{B} = (1,1,1)$ where $C_{\mathrm{exit}} = r_0 < 2 r_0 = C_{\mathrm{conn}}$).

---

### Theorem 4.1 (Strong NP-Hardness Across All Canonical Non-Degenerate Formulations)

1. **Directed CPM (even on Unweighted Oriented DAGs)**: *Maximizing $\Phi_{\mathrm{CPM}}^{\neq}(D, \mathcal{P}; \gamma)$ over $\mathcal{P} \in \Pi(V)$ is strongly NP-hard on unweighted symmetric digraphs at $\gamma = \frac{1}{2}$, and strongly NP-hard even on **unweighted oriented Directed Acyclic Graphs (DAGs)** at $\gamma = \frac{1}{4}$.*
2. **Leicht-Newman Directed Modularity**: *Maximizing $Q_{\mathrm{dir}}(D, \mathcal{P})$ over $\mathcal{P} \in \Pi(V)$ is strongly NP-hard on unweighted simple loopless digraphs.*
3. **Capacity-Constrained $k$-Way Directed Edge-Cut (even on Unweighted DAGs)**: *Minimizing $W_{\mathrm{out}}(P)$ over $P \in \mathcal{A}_k(V, \mathbf{B})$ is strongly NP-hard on unweighted oriented DAGs for every fixed $k \ge 2$.*
4. **Capacity-Constrained Directed Out-Star Multicast Cut**: *Minimizing $C_{\mathrm{conn}}(P) = C_{\mathrm{exit}}(P)$ at $k = 2$ over $P \in \mathcal{A}_2(V, (B_0, B_1))$ with tight capacities $B_0 + B_1 = |V|$ is strongly NP-hard:*
   - *(a) on **unweighted-arc DAGs of depth $1$** with polynomially bounded integer vertex weights $r_v \in \{0, 1, m_G + 1\}$, and*
   - *(b) on **general unweighted digraphs with unit vertex weights $r_v \equiv 1$ for all $v \in V$**.*

**Proof.**
(1) Let $G = (V, E_G)$ be a simple undirected graph ($V = \{0, \dots, n-1\}$). In Unweighted Correlation Clustering / Cluster Editing (strongly NP-hard; Bansal, Blum & Chawla 2004; Shamir, Sharan & Tsur 2004), one minimizes $\mathrm{Dis}(G, \mathcal{P}) := |\{\{u, v\} \in E_G : \mathcal{P}(u) \ne \mathcal{P}(v)\}| + |\{\{u, v\} \notin E_G : u \ne v,\, \mathcal{P}(u) = \mathcal{P}(v)\}|$. Let $e_{\mathrm{in}}(\mathcal{P})$ and $\bar{e}_{\mathrm{in}}(\mathcal{P})$ denote the numbers of intra-cluster edges and intra-cluster non-edges of $G$, so $\mathrm{Dis}(G, \mathcal{P}) = (|E_G| - e_{\mathrm{in}}(\mathcal{P})) + \bar{e}_{\mathrm{in}}(\mathcal{P})$.
- Form the unweighted DAG $\vec{D}_G = (V, \vec{E})$ by orienting each $\{u, v\} \in E_G$ with $u < v$ as $(u, v) \in \vec{E}$. For every $\{u, v\} \in \binom{V}{2}$, $w(u, v) + w(v, u) = \mathbf{1}\{\{u, v\} \in E_G\} \in \{0, 1\}$. At $\gamma = \frac{1}{4}$, Theorem 2.1(1) gives
  $$
  \Phi_{\mathrm{CPM}}^{\neq}\bigl(\vec{D}_G, \mathcal{P}; \tfrac{1}{4}\bigr) = \sum_{C \in \mathcal{P}} \sum_{\{u, v\} \in \binom{C}{2}} \Bigl(\mathbf{1}\{\{u, v\} \in E_G\} - \tfrac{1}{2}\Bigr) = \tfrac{1}{2}\bigl(e_{\mathrm{in}}(\mathcal{P}) - \bar{e}_{\mathrm{in}}(\mathcal{P})\bigr) = \tfrac{1}{2}\bigl(|E_G| - \mathrm{Dis}(G, \mathcal{P})\bigr).
  $$
- Similarly, on the bidirected simple digraph $D_G$ replacing each $\{u, v\} \in E_G$ by $(u, v)$ and $(v, u)$, $\Phi_{\mathrm{CPM}}^{\neq}(D_G, \mathcal{P}; \frac{1}{2}) = |E_G| - \mathrm{Dis}(G, \mathcal{P})$. Both reductions are polynomial-time exact affine transformations.

(2) Given a simple undirected graph $G = (V, E_G)$ with $m_G = |E_G| > 0$, form the loopless bidirected digraph $D_G$. Then $m = W_{\mathrm{tot}}(D_G) = 2 m_G$ and $d_v^+(D_G) = d_v^-(D_G) = \deg_G(v)$ for every $v \in V$. Hence
$$
Q_{\mathrm{dir}}(D_G, \mathcal{P}) = \frac{1}{2 m_G} \sum_{C \in \mathcal{P}} \sum_{u, v \in C} \left(A_{uv}(G) - \frac{\deg_G(u)\deg_G(v)}{2 m_G}\right) = Q_{\mathrm{NG}}(G, \mathcal{P}),
$$
whose maximization is strongly NP-complete (Brandes et al., *IEEE TKDE* 20(2):172–188, 2008).

(3) Reduce from Minimum Bisection on a simple undirected graph $G = (V_G, E_G)$ with $|V_G| = n_G \ge 2$ even and $|E_G| = m_G$ (strongly NP-hard; Garey, Johnson & Stockmeyer 1976). On the unweighted topological DAG orientation $\vec{D}_G$ (orienting $\{u, v\} \in E_G$ as $u \to v$ for $u < v$), every undirected edge yields a unique directed arc of weight $1$, which crosses between distinct blocks of $P$ iff $P(u) \ne P(v)$. Thus for $k = 2$ and $\mathbf{B} = (n_G/2, n_G/2)$, $W_{\mathrm{out}}(\vec{D}_G, P) = \mathrm{cut}_G(P^{-1}(0), P^{-1}(1))$. For fixed $k > 2$, set $t := n_G + m_G + 1$ and take the disjoint union of $\vec{D}_G$ with $k - 2$ disjoint **unweighted transitive tournament DAGs** $T_2, \dots, T_{k-1}$, each on $t$ vertices (unit arc weights $w = 1$), under tight capacities $\mathbf{B} = (n_G/2, n_G/2, t, \dots, t)$. Placing each $T_j$ entirely onto core $j$ ($2 \le j < k$) and bisecting $V_G$ across cores $\{0, 1\}$ gives cost $\mathrm{MinBisection}(G) \le m_G$. Conversely, in any $P \in \mathcal{A}_k(V, \mathbf{B})$ with $W_{\mathrm{out}}(P) \le m_G$, no $T_j$ can occupy two or more cores: if $1 \le |T_j \cap P^{-1}(c)| = a \le t - 1$, then $a(t - a) \ge t - 1 = n_G + m_G > m_G$ unit tournament arcs of $T_j$ would cross between $P^{-1}(c)$ and $V \setminus P^{-1}(c)$, a contradiction. Hence each $T_j$ is monochromatic on a single core $\pi(j)$. Since $t > n_G / 2 = B_0 = B_1$ and $2t > t = B_c$ ($c \ge 2$), $\pi$ bijects $\{2, \dots, k-1\}$ onto cores $\{2, \dots, k-1\}$, saturating their capacities completely and forcing $P(V_G) \subseteq \{0, 1\}$ with $|V_G \cap P^{-1}(0)| = |V_G \cap P^{-1}(1)| = n_G / 2$.

(4) Reduce from Minimum Bisection on $G = (V_G, E_G)$ ($|V_G| = n_G \ge 2$ even, $|E_G| = m_G \ge 1$).
- **Part (a) (Depth-1 Bipartite DAG, unary weights)**: Set $L := 2 m_G + 1 \ge 3$. For each $u \in V_G$, create a directed out-star cluster $S_u = \{u_0, u_1, \dots, u_{L-1}\}$ of size $L$ with hub $u_0$, arcs $u_0 \to u_j$ ($1 \le j < L$), hub weight $r(u_0) = m_G + 1$, and leaf weights $r(u_j) = 0$. For each edge $e = \{u, v\} \in E_G$, create a source vertex $x_e$ with $r(x_e) = 1$ and two arcs $x_e \to u_1, x_e \to v_1$. Finally, add $m_G$ isolated padding vertices $Z = \{z_1, \dots, z_{m_G}\}$ with $r(z_t) = 0$. Because $\{u_0 : u \in V_G\} \cup \{x_e : e \in E_G\}$ have in-degree $0$ and $\{u_j : u \in V_G,\, 1 \le j < L\}$ have out-degree $0$ (while $Z$ are isolated), every directed path has length at most $1$ (a **depth-1 bipartite DAG**). Set tight capacities $B_0 = B_1 = \frac{n_G}{2} L + m_G$ ($|V| = n_G L + 2 m_G = B_0 + B_1$).
  - Given any bisection $(A, \bar{A})$ of $V_G$ ($|A| = |\bar{A}| = n_G/2$), assign $S_u$ to core $0$ for $u \in A$ and core $1$ for $u \in \bar{A}$ (zero hub cost). Assign $x_e$ to core $0$ if $e \subseteq A$ or $e \in \delta_G(A)$, and to core $1$ if $e \subseteq \bar{A}$ (since $P(u_1) = P(S_u)$, $x_e$ pays $1$ iff $e \in \delta_G(A)$ and $0$ otherwise; core-$0$ usage $\le \frac{n_G}{2} L + m_G = B_0$ and core-$1$ usage $\le \frac{n_G}{2} L + m_G = B_1$). Distribute $Z$ to fill the remaining $m_G$ slots across cores $0$ and $1$ at zero cost. Total multicast cost is $|\delta_G(A)| \le m_G$.
  - Conversely, let $P \in \mathcal{A}_2(V, (B_0, B_1))$ satisfy $C_{\mathrm{mcast}}(P) \le m_G$. Since $r(u_0) = m_G + 1 > m_G$, every star $S_u$ must be monochromatic under $P$ (in particular $P(u_1) = P(S_u)$). Let $A = \{u \in V_G : P(S_u) = 0\}$. If $|A| \ge \frac{n_G}{2} + 1$, then $|P^{-1}(0)| \ge |A| L \ge \frac{n_G}{2} L + (2 m_G + 1) > B_0$, impossible; symmetrically $|V_G \setminus A| \le \frac{n_G}{2}$, forcing $|A| = \frac{n_G}{2}$. Every $e = \{u, v\} \in \delta_G(A)$ has $P(u_1) \ne P(v_1)$, so $x_e$ incurs cost $1$ regardless of $P(x_e)$, giving $C_{\mathrm{mcast}}(P) \ge |\delta_G(A)|$.
- **Part (b) (Unit vertex weights $r \equiv 1$, tight capacities)**: Modify Part (a) by setting $L := 2 m_G + 2$, replacing each $S_u$ by a complete bidirected clique $K_L^{\leftrightarrow}$ on $L$ vertices with arcs $x_e \to u_0, x_e \to v_0$, keeping the $m_G$ isolated vertices $Z$ (which have $N^+(z_t) = \emptyset$, so even with $r(z_t) = 1$ they always contribute $0$ to $C_{\mathrm{mcast}}$!), setting $r(v) = 1$ for **every** $v \in V$, and $B_0 = B_1 = \frac{n_G}{2} L + m_G$. If any $S_u$ is non-monochromatic under $P$, both $S_u \cap P^{-1}(0)$ and $S_u \cap P^{-1}(1)$ are non-empty, so **every** vertex $y \in S_u$ has an out-neighbor in the opposite core and pays $r(y) = 1$, contributing $L = 2 m_G + 2 > m_G$ to $C_{\mathrm{mcast}}(P)$ (while in a monochromatic bisection solution, hubs $u_0 \in S_u$ only have outgoing arcs *inside* $S_u$ because $x_e \to u_0$ points *into* $u_0$, so all $S_u$ vertices pay $0$!). The identical capacity balance bound $|A| L \le B_0 \implies |A| = n_G/2$ completes the equivalence. $\blacksquare$

---

### Theorem 4.2 (Submodularity & Lawler Flow-Network Polynomial-Time Island)

*Let $D = (V, E, w)$ be any general cyclic digraph with $r : V \to \mathbb{R}_{\ge 0}$. Identify 2-way mappings $P : V \to \{0, 1\}$ with $S = P^{-1}(0) \subseteq V$, and write $f_{\mathrm{mcast}}(S) := C_{\mathrm{exit}}(P) = C_{\mathrm{conn}}(P)$.*

1. **Symmetry & Submodularity**: *$f_{\mathrm{mcast}} : 2^V \to \mathbb{R}_{\ge 0}$ is symmetric ($f_{\mathrm{mcast}}(S) = f_{\mathrm{mcast}}(V \setminus S)$) and submodular ($f_{\mathrm{mcast}}(A) + f_{\mathrm{mcast}}(B) \ge f_{\mathrm{mcast}}(A \cup B) + f_{\mathrm{mcast}}(A \cap B)$ for all $A, B \subseteq V$).*
2. **Exact Polynomial-Time Terminal Min-Cut**: *For any non-empty disjoint terminal sets $S_0, S_1 \subseteq V$ ($S_0 \cap S_1 = \emptyset$) **without** block-capacity constraints, the minimum terminal-separating out-star multicast cut $\min_{S_0 \subseteq S \subseteq V \setminus S_1} f_{\mathrm{mcast}}(S)$ reduces to a minimum $s$-$t$ cut on Lawler's auxiliary directed network $\mathcal{N}(D)$ having $\le |V| + 2|V| + 2 = 3n + 2$ nodes and $O(|V| + |E|)$ arcs, and is solvable in polynomial time.*

**Proof.**
(1) Write $f_{\mathrm{mcast}}(S) = \sum_{v \in V} r_v \psi_{e_v}(S)$, where $e_v = \{v\} \cup N^+(v)$ and $\psi_e(S) := \mathbf{1}\{e \cap S \ne \emptyset \wedge e \setminus S \ne \emptyset\}$. Symmetry $\psi_e(S) = \psi_e(V \setminus S)$ is immediate. For submodularity, since $r_v \ge 0$, it suffices to verify $\psi_e(A) + \psi_e(B) \ge \psi_e(A \cup B) + \psi_e(A \cap B)$ for each $e \subseteq V$. The RHS is $\le 2$, and equals $2$ iff both $A \cup B$ and $A \cap B$ properly intersect $e$, which forces $e \cap A \supseteq e \cap (A \cap B) \ne \emptyset$ and $e \setminus A \supseteq e \setminus (A \cup B) \ne \emptyset$ (so $\psi_e(A) = 1$) and symmetrically $\psi_e(B) = 1$ (LHS $= 2$). If the RHS equals $1$, either $\psi_e(A \cup B) = 1$ (so $\exists x \in e \cap (A \cup B), y \in e \setminus (A \cup B)$; whichever of $A, B$ contains $x$ omits $y$, giving LHS $\ge 1$) or $\psi_e(A \cap B) = 1$ (symmetrically LHS $\ge 1$).

(2) Set $M := 1 + \sum_{v \in V} r_v > \sum_{v \in V} r_v$ and construct $\mathcal{N}(D)$ on node set $V \cup \{s, t\} \cup \{v_{\mathrm{in}}, v_{\mathrm{out}} : v \in V_{\mathrm{act}}\}$, where $V_{\mathrm{act}} = \{v \in V : r_v > 0 \wedge N^+(v) \ne \emptyset\}$:
- Add arcs $(s, u)$ for $u \in S_0$ and $(u, t)$ for $u \in S_1$ of capacity $M$.
- For each $v \in V_{\mathrm{act}}$, add arc $(v_{\mathrm{in}}, v_{\mathrm{out}})$ of capacity $r_v$, and for every $u \in e_v$, add arcs $(u, v_{\mathrm{in}})$ and $(v_{\mathrm{out}}, u)$ of capacity $M$.
Since $S = V \setminus S_1$ induces an $s$-$t$ cut of capacity $\le \sum_{v \in V} r_v < M$ (verified below), every minimum $s$-$t$ cut has capacity strictly less than $M$. Let $(X, \bar{X})$ be any $s$-$t$ cut in $\mathcal{N}(D)$ ($s \in X, t \in \bar{X}$) of capacity $< M$: because no arc of capacity $M$ can cross $(X, \bar{X})$, we have $S_0 \subseteq S := X \cap V \subseteq V \setminus S_1$, and for each $v \in V_{\mathrm{act}}$:
- If $e_v \cap S \ne \emptyset$ and $e_v \setminus S \ne \emptyset$, pick $u_0 \in e_v \cap X$ and $u_1 \in e_v \cap \bar{X}$. Having cut capacity $< M$ forbids cutting $(u_0, v_{\mathrm{in}})$ or $(v_{\mathrm{out}}, u_1)$, forcing $v_{\mathrm{in}} \in X$ and $v_{\mathrm{out}} \in \bar{X}$, which cuts $(v_{\mathrm{in}}, v_{\mathrm{out}})$ at cost $r_v$.
- Conversely, for any $S$ with $S_0 \subseteq S \subseteq V \setminus S_1$, placing both $v_{\mathrm{in}}, v_{\mathrm{out}} \in X$ when $e_v \subseteq S$, both in $\bar{X}$ when $e_v \cap S = \emptyset$, and $v_{\mathrm{in}} \in X, v_{\mathrm{out}} \in \bar{X}$ when $\psi_{e_v}(S) = 1$ yields an $s$-$t$ cut of capacity exactly $f_{\mathrm{mcast}}(S) \le \sum_{v \in V} r_v < M$. By Max-Flow Min-Cut, Dinic's algorithm (executed in exact rational arithmetic) computes the exact optimum in polynomial time. $\blacksquare$

*(Approximation landscape remark)*: Beyond exact polynomial-time islands, correlation clustering admits constant-factor LP/pivoting approximations for MinDisagree on complete unweighted instances (Bansal–Blum–Chawla 2004; Ailon–Charikar–Newman 2008 3-approximation) and $O(\log n)$ LP/SDP rounding on general weights (Charikar–Guruswami–Wirth 2005; Demaine et al. 2006) — noting that while the affine shift $\Phi_{\mathrm{CPM}}^{\neq}(D_G, \mathcal{P}; \frac{1}{2}) = |E_G| - \mathrm{Dis}(G, \mathcal{P})$ preserves exact optima and NP-hardness, multiplicative approximation factors apply to the non-negative disagreement cost $\mathrm{Dis}$ (or positive agreement maximization) rather than shifted signed $\Phi_{\mathrm{CPM}}^{\neq}$ values — while directed sparsest/balanced cut admits $O(\sqrt{\log n})$ SDP rounding for symmetric/circulation variants (ARV 2009; Agarwal–Charikar–Makarychev–Makarychev 2005). Exact optimization for arbitrary general digraphs requires the bounded-treewidth XP dynamic programming and exact Branch-and-Bound algorithms proved in Section 5.

---

## 5. Exact Decomposition, Incidence-Treewidth XP DP, and Branch-and-Bound Algorithms

This section proves correctness and arithmetic-operation complexity of all exact solver engines implemented in [general_digraph_solver.py](general_digraph_solver.py). In the implementation, every finite `float` or `Fraction` input is converted internally via `fractions.Fraction` to its exact rational value (`eps = 0`, `tie_tol = 0`), ensuring all DP recurrences, Dinic residual augmenting paths, and Branch-and-Bound pruning inequalities execute in certified exact arithmetic without floating-point rounding or cancellation error.

### Theorem 5.1 (WCC Additive Decomposition, Local-to-Global RGS Isomorphism & CPM Branch-and-Bound Exactness)

*Let $D = (V, E, w)$ have weak connected components $\mathcal{P}_{\mathrm{WCC}}(D) = \{V_1, \dots, V_c\}$.*

1. **Exact Component Decomposition ($\gamma > 0$)**: *For every $\gamma > 0$, every global maximizer $\mathcal{P}^* \in \arg\max_{\Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(D, \cdot; \gamma)$ satisfies $\mathcal{P}^* \preceq \mathcal{P}_{\mathrm{WCC}}(D)$, and*
   $$
   \max_{\mathcal{P} \in \Pi(V)} \Phi_{\mathrm{CPM}}^{\neq}(D, \mathcal{P}; \gamma) = \sum_{a=1}^{c} \max_{\mathcal{P}_a \in \Pi(V_a)} \Phi_{\mathrm{CPM}}^{\neq}\bigl(D[V_a], \mathcal{P}_a; \gamma\bigr).
   $$
   *Moreover, selecting on each $V_a$ (ordered ascending by vertex index) the maximizer $\mathcal{P}_a^*$ with the lexicographically smallest local Restricted Growth String (RGS) yields the global maximizer $\bigsqcup_{a=1}^c \mathcal{P}_a^*$ with the **lexicographically smallest global RGS** on $V = \{0, \dots, n-1\}$, even when the component vertex sets $V_1, \dots, V_c$ are arbitrarily interleaved.*
2. **Admissibility of Dynamic Cluster-Affinity Upper Bound**: *For any symmetric pair-affinity matrix $S_{ij}$ on $\{0, \dots, m-1\}$ (covering both Directed CPM via $S_{ij} = w(u_i, u_j) + w(u_j, u_i) - 2\gamma$ and Leicht-Newman $Q_{\mathrm{dir}}$ via $S_{ij} = \frac{1}{m}(w(u_i, u_j) + w(u_j, u_i) - \frac{d_{u_i}^+ d_{u_j}^- + d_{u_j}^+ d_{u_i}^-}{m})$), let $(C_0, \dots, C_{p-1})$ be a partial partition of $\{0, \dots, t-1\}$ with accumulated internal score $\sigma_t = \sum_{q=0}^{p-1} \sum_{\{i, j\} \in \binom{C_q}{2}} S_{ij}$. Then every completion $\mathcal{P} \in \Pi(\{0, \dots, m-1\})$ extending $(C_0, \dots, C_{p-1})$ satisfies*
   $$
   \sum_{B \in \mathcal{P}} \sum_{\{i, j\} \in \binom{B}{2}} S_{ij} \le \sigma_t + \sum_{x=t}^{m-1} \max\!\left(0,\; \max_{0 \le q < p} \sum_{y \in C_q} S_{xy}\right) + \sum_{t \le x < z < m} \max(0, S_{xz}) =: \mathrm{UB}(t).
   $$

**Proof.**
(1) If any $C \in \mathcal{P}$ met $V_a$ and $V \setminus V_a$ non-trivially, Theorem 2.1(4)(i) with $S = C \cap V_a$ and $T = C \setminus V_a$ would fail since $W(S, T) + W(T, S) = 0 < 2\gamma |S|\,|T|$ for $\gamma > 0$. Thus every maximizer refines $\mathcal{P}_{\mathrm{WCC}}(D)$, establishing additive separability. For RGS order preservation across interleaved components, fix optimal partitions on all $V_b$ ($b \ne a$) and compare two distinct partitions $\mathcal{P}_a \ne \mathcal{P}_a'$ of $V_a$. Let $v^* \in V_a$ be the smallest vertex where their local RGS vectors differ, with $\mathrm{rgs}_{\mathrm{loc}}(\mathcal{P}_a)[v^*] < \mathrm{rgs}_{\mathrm{loc}}(\mathcal{P}_a')[v^*]$. On all vertices $< v^*$, $\mathcal{P}_a \sqcup \mathcal{P}_{-a}$ and $\mathcal{P}_a' \sqcup \mathcal{P}_{-a}$ induce identical prefix blocks with identical block-minimum vertices $m_B < v^*$. Because an RGS assigns labels to prefix blocks strictly in ascending order of their minimum element $m_B$ (and assigns $1 + \text{max prefix label}$ to a fresh block starting at $v^*$), inserting the fixed prefix blocks of $\mathcal{P}_{-a}$ with $m_B < v^*$ induces a strictly increasing map from local candidate labels at $v^*$ to global labels at $v^*$, so $\mathrm{rgs}_{\mathrm{glob}}(\mathcal{P}_a \sqcup \mathcal{P}_{-a})$ and $\mathrm{rgs}_{\mathrm{glob}}(\mathcal{P}_a' \sqcup \mathcal{P}_{-a})$ agree before $v^*$ and satisfy strict `<` at $v^*$.

(2) Partition all unordered pairs $\{i, j\} \in \bigsqcup_{B \in \mathcal{P}} \binom{B}{2}$ ($i < j$) into three disjoint sets: (i) $i < j < t$, whose sum is exactly $\sigma_t$ because $\mathcal{P}$ restricts to $(C_0, \dots, C_{p-1})$ on $\{0, \dots, t-1\}$; (ii) $i < t \le j$, where $j \in B \in \mathcal{P}$ implies $B \cap \{0, \dots, t-1\}$ is either $\emptyset$ (sum $0$) or equal to a single existing cluster $C_q$ ($0 \le q < p$, sum $\sum_{y \in C_q} S_{jy}$), bounded above by $\max(0, \max_{0 \le q < p} \sum_{y \in C_q} S_{jy})$; and (iii) $t \le i < j < m$, each contributing $S_{ij} \le \max(0, S_{ij})$. Summing over all three classes yields $\mathrm{UB}(t)$. $\blacksquare$

---

### Theorem 5.2 (Incidence-Treewidth Exact Nice-TD Dynamic Programming for General Digraph Multicast & Edge-Cut)

*Let $D = (V, E, w)$ with $r \ge 0$, capacities $\mathbf{B} = (B_0, \dots, B_{k-1}) \in \mathbb{Z}_{\ge 0}^k$ ($k \ge 2$), and $V_{\mathrm{act}} = \{v \in V : r_v > 0 \wedge N^+(v) \ne \emptyset\}$. Define the **bipartite out-star incidence graph** $\mathcal{I}(D) = (V \sqcup V_{\mathrm{net}}, E_{\mathcal{I}})$, where $V_{\mathrm{net}} = \{\eta_v : v \in V_{\mathrm{act}}\}$ and $E_{\mathcal{I}} = \{\{u, \eta_v\} : v \in V_{\mathrm{act}},\, u \in e_v\}$.*

1. **Incidence-Treewidth Structural Bounds**:
   - *For every directed out-forest (branching) $T$ of arbitrary maximum out-degree $\Delta^+$ (where every vertex has strict in-degree $\le 1$ and $T$ is acyclic), $\mathcal{I}(T)$ is an undirected forest, so $\mathrm{tw}(\mathcal{I}(T)) \le 1$ (whereas the clique-expanded primal hypergraph of active out-stars has treewidth at least $\max_{v \in V_{\mathrm{act}}} |N^+(v)|$, reaching $\Delta^+$ whenever a max-out-degree vertex has $r_v > 0$).*
   - *For every digraph $D$ with $\max_{v \in V_{\mathrm{act}}} |N^+(v)| \le 1$, $\mathrm{tw}(\mathcal{I}(D)) \le \max(2, \mathrm{tw}(G_{\mathrm{sym}}(D)))$; in particular, every directed cycle $C_n$ ($n \ge 2$) and every functional digraph ($\max_{v \in V} |N^+(v)| \le 1$) satisfies $\mathrm{tw}(\mathcal{I}(D)) \le 2$.*
   - **Universal Underlying-Treewidth Bound**: *For **every** general digraph $D$ (regardless of maximum out-degree),*
     $$
     \mathrm{tw}(\mathcal{I}(D)) \le 2\,\mathrm{tw}(G_{\mathrm{sym}}(D)) + 1.
     $$
     *(Note: arbitrary orientations of series-parallel graphs, where $\mathrm{tw}(G_{\mathrm{sym}}(D)) = 2$, need not satisfy $\mathrm{tw}(\mathcal{I}(D)) \le 2$: e.g., on $n = 7$ vertices with unit arcs $\{1\to 0,\, 3\to 4,\, 3\to 0,\, 5\to 1,\, 4\to 2,\, 0\to 6,\, 0\to 2,\, 3\to 6,\, 5\to 2\}$, $G_{\mathrm{sym}}(D)$ is series-parallel of treewidth $2$, whereas $\mathcal{I}(D)$ contains a $K_4$ minor on branch sets $\{\eta_3\}, \{6, \eta_0\}, \{4, \eta_4, 2\}, \{0, \eta_1, 1, \eta_5\}$ and has $\mathrm{tw}(\mathcal{I}(D)) = 3 \le 2(2)+1$.)*
2. **Exactness, Single-Charge Invariant & Join Complexity of Nice-TD Dynamic Programming**: *Given a rooted Nice Tree Decomposition $(\mathcal{T}, \{X_t\}_{t \in \mathcal{T}})$ of width $w$ of $\mathcal{I}(D)$ (for `multicast_conn` / `multicast_exit`) or of $G_{\mathrm{sym}}(D)$ (for `edge_cut`) with $X_{\mathrm{leaves}} = X_{\mathrm{root}} = \emptyset$, the bottom-up dynamic program over $(\mathcal{T}, \{X_t\})$ computes the exact global minimum over $\mathcal{A}_k(V, \mathbf{B})$ (or certifies infeasibility when $\sum_c B_c < n$) in*
   $$
   O\!\left(|\mathcal{T}| \cdot (w + k) \cdot \max(k, 4^k)^{w+1} \cdot \prod_{c=0}^{k-2} (\min(n, B_c) + 1)^2\right)
   $$
   *exact arithmetic operations (reducing for `edge_cut`, where no net nodes appear, to $O\bigl(|\mathcal{T}| \cdot (w + k) \cdot k^{w+1} \prod_{c=0}^{k-2} (\min(n, B_c) + 1)^2\bigr)$, and at $k = 2$ for multicast to $O\bigl(|\mathcal{T}| \cdot (w + 2) \cdot 16^{w+1} (\min(n, B_0) + 1)^2\bigr)$ — XP in $(k, w)$ and polynomial in $n$ for every fixed $k$ and bounded $\mathrm{tw}(G_{\mathrm{sym}}(D))$). In `solve_capacitated_treewidth_dp`, $(\mathcal{T}, \{X_t\})$ is constructed iteratively via a greedy min-fill heuristic and executed whenever the heuristic width $\le \texttt{max\_tw}$ and the state-budget guard holds (returning `None` otherwise so `solve_capacitated_digraph_partition` falls back seamlessly to exact Branch-and-Bound).*

**Proof.**
(1) **Out-forests**: In a directed out-forest $T$, every vertex has strict in-degree $\le 1$ and $G_{\mathrm{sym}}(T)$ is a forest without antiparallel 2-cycles. Obtain $\mathcal{I}(T)$ from the forest $G_{\mathrm{sym}}(T)$ as follows: for each $v \in V_{\mathrm{act}}$, delete all undirected edges $\{v, u\}$ for $u \in N^+(v)$ (note that because each $u$ has unique parent $v$, no two active vertices ever delete the same undirected edge!) and insert $\eta_v$ joined to $v$ and to each $u \in N^+(v)$; for inactive $v \notin V_{\mathrm{act}}$, delete $\{v, u\}$ ($u \in N^+(v)$). Replacing each disjoint parent-children star $\{v\} \cup N^+(v)$ in a forest by the isomorphic star centered at $\eta_v$ preserves acyclicity (or disconnects components when $r_v = 0$), so $\mathcal{I}(T)$ is a forest ($\mathrm{tw}(\mathcal{I}(T)) \le 1$).

**Max active out-degree $\le 1$**: If $|N^+(v)| = 1$ for every $v \in V_{\mathrm{act}}$ (write $N^+(v) = \{u_v\}$), then $\{v, u_v\} \in E(G_{\mathrm{sym}}(D))$. Take an optimal tree decomposition $(\mathcal{T}_0, \{B_t\})$ of $G_{\mathrm{sym}}(D)$ of width $w_0 = \mathrm{tw}(G_{\mathrm{sym}}(D))$. For each $v \in V_{\mathrm{act}}$, pick a node $t_v \in \mathcal{T}_0$ with $\{v, u_v\} \subseteq B_{t_v}$ and attach a leaf node $\ell_v$ to $t_v$ with bag $B_{\ell_v} := \{v, u_v, \eta_v\}$ ($|B_{\ell_v}| = 3$). Every vertex/edge of $\mathcal{I}(D)$ is covered, $\eta_v$ appears solely in $\ell_v$, and $v, u_v$ retain connected bag subtrees, proving $\mathrm{tw}(\mathcal{I}(D)) \le \max(2, w_0)$. In any functional digraph ($\max_{v \in V} |N^+(v)| \le 1$), every connected component of $G_{\mathrm{sym}}(D)$ has at most as many edges as vertices (a pseudotree with $\le 1$ cycle, hence $w_0 \le 2$), giving $\mathrm{tw}(\mathcal{I}(D)) \le 2$ (including all directed cycles $C_n$, $n \ge 2$).

**Universal bound $\mathrm{tw}(\mathcal{I}(D)) \le 2\,\mathrm{tw}(G_{\mathrm{sym}}(D)) + 1$**: Let $(\mathcal{T}_0, \{B_t\}_{t \in \mathcal{T}_0})$ be an optimal tree decomposition of $G_{\mathrm{sym}}(D)$ with $\max_t |B_t| = \mathrm{tw}(G_{\mathrm{sym}}(D)) + 1$, and define $B_t' := B_t \cup \{\eta_v : v \in B_t \cap V_{\mathrm{act}}\}$ on the same tree $\mathcal{T}_0$. Every $u \in V$ appears in some $B_t \subseteq B_t'$, and every $\eta_v \in V_{\mathrm{net}}$ appears in $B_t'$ wherever $v \in B_t$. Every edge $\{u, \eta_v\} \in E_{\mathcal{I}}$ has either $u = v$ (covered by any $B_t'$ with $v \in B_t$) or $u \in N^+(v)$ (so $\{v, u\} \in E(G_{\mathrm{sym}}(D))$, hence some bag $B_t$ contains $\{v, u\}$, and by definition $B_t'$ contains $\{v, u, \eta_v\} \supseteq \{u, \eta_v\}$). Finally, for each $u \in V$, $\{t : u \in B_t'\} = \{t : u \in B_t\}$ is connected, and for each $\eta_v \in V_{\mathrm{net}}$, $\{t : \eta_v \in B_t'\} = \{t : v \in B_t\}$ is also connected. Since $|B_t'| = |B_t| + |B_t \cap V_{\mathrm{act}}| \le 2|B_t| = 2(\mathrm{tw}(G_{\mathrm{sym}}(D)) + 1)$, we conclude $\mathrm{tw}(\mathcal{I}(D)) \le 2\,\mathrm{tw}(G_{\mathrm{sym}}(D)) + 1$.

(2) For each node $t \in \mathcal{T}$, let $U_t \subseteq V \sqcup V_{\mathrm{net}}$ be the union of all bags in $t$'s subtree, and $V_t := U_t \cap V$. By the Running Intersection Property of tree decompositions, for every element $z \in V \sqcup V_{\mathrm{net}}$, $\{t \in \mathcal{T} : z \in X_t\}$ is a connected subtree $\mathcal{T}_z$ of $\mathcal{T}$ whose unique highest node has a `FORGET(z)` parent (since $X_{\mathrm{root}} = \emptyset$). By structural induction on $t \in \mathcal{T}$, the DP table at $t$ indexed by `((c_u)_{u in X_t cap V}, (m_v)_{eta_v in X_t cap V_net}, (n_0, ..., n_{k-1}))` stores the exact minimum cost of all forgotten hyperedges $\{\eta_v \in (U_t \setminus X_t) \cap V_{\mathrm{net}}\}$ (or forgotten cut edges in `edge_cut`) over partial assignments $P_t : V_t \to \{0, \dots, k-1\}$ satisfying:
- $P_t(u) = c_u$ for all $u \in X_t \cap V$,
- $|P_t^{-1}(c)| = n_c \le B_c$ for all $c \in \{0, \dots, k-1\}$, and
- $m_v = \bigvee_{u \in e_v \cap V_t} (1 \ll P_t(u))$ for every $\eta_v \in X_t \cap V_{\mathrm{net}}$.

Verify the four inductive transitions:
- **Leaf ($X_t = \emptyset$)**: $V_t = \emptyset$, counts $(0, \dots, 0)$, cost $0$.
- **Introduce $x$ ($X_t = X_{t'} \cup \{x\}$, $x \notin X_{t'}$)**: Connectedness of $\mathcal{T}_x$ guarantees $x \notin U_{t'}$.
  - If $x = u \in V$: trying each core $c \in \{0, \dots, k-1\}$ with $n_c + 1 \le B_c$ increments $n_c$ by $1$ and updates $m_v \leftarrow m_v \mid (1 \ll c)$ for each $\eta_v \in X_{t'}$ with $u \in e_v$.
  - If $x = \eta_v \in V_{\mathrm{net}}$: for every $u \in e_v$, edge coverage of $\{u, \eta_v\} \in E_{\mathcal{I}}$ requires $\mathcal{T}_u \cap \mathcal{T}_{\eta_v} \ne \emptyset$. Since $\mathcal{T}_{\eta_v}$ is disjoint from $t'$'s subtree, no $u \in e_v$ can lie in $V_{t'} \setminus X_{t'}$ (otherwise $\mathcal{T}_u$ would be confined to $t'$'s subtree, disjoint from $\mathcal{T}_{\eta_v}$). Hence $e_v \cap V_t = e_v \cap X_{t'}$, so initializing $m_v = \bigvee_{u \in e_v \cap X_{t'}} (1 \ll c_u)$ is exact!
- **Forget $x$ ($X_t = X_{t'} \setminus \{x\}$, $x \in X_{t'}$)**: Now $x$ never appears above $t'$.
  - If $x = \eta_v \in V_{\mathrm{net}}$ (multicast modes): every $u \in e_v$ shares a bag with $\eta_v$ inside $t'$'s subtree, so $e_v \subseteq V_{t'}$. Thus $m_v = \bigvee_{u \in e_v} (1 \ll P_t(u))$ is the **complete** core bitmask of $e_v$, and charging $r_v (\mathrm{popcount}(m_v) - 1)$ (for `multicast_conn`) or $r_v \mathbf{1}\{\mathrm{popcount}(m_v) \ge 2\}$ (for `multicast_exit`) charges $\eta_v$ **at its unique Forget node and nowhere else**.
  - If $x = u \in V$ in `edge_cut` mode: for every $\{u, y\} \in E_{\mathrm{sym}}$, $\mathcal{T}_u \cap \mathcal{T}_y \ne \emptyset$ implies one of $\mathrm{top}(\mathcal{T}_u), \mathrm{top}(\mathcal{T}_y)$ is a strict ancestor of the other (since each Forget node forgets a single vertex, $\mathrm{top}(\mathcal{T}_u) \ne \mathrm{top}(\mathcal{T}_y)$). Hence $\{u, y\}$ is present in $X_{t'}$ at the Forget node of whichever endpoint is forgotten **first** (and absent at the second!), so charging $(w(u, y) + w(y, u))\mathbf{1}\{c_u \ne c_y\}$ for all $y \in X_t$ charges every edge of $D$ **exactly once**.
- **Join ($X_t = X_{t_1} = X_{t_2}$)**: Connectedness of $\mathcal{T}_z$ ensures $(U_{t_1} \setminus X_t) \cap (U_{t_2} \setminus X_t) = \emptyset$. Thus compatible partial assignments agreeing on $X_t \cap V$ satisfy exact inclusion-exclusion $|(V_{t_1} \cup V_{t_2}) \cap P^{-1}(c)| = n_c^{(1)} + n_c^{(2)} - |\{u \in X_t \cap V : c_u = c\}|$, idempotent mask union $m_v = m_v^{(1)} \mid m_v^{(2)}$ (since $V_t = V_{t_1} \cup V_{t_2}$), and additive disjoint forgotten cost $\mathrm{cost}_1 + \mathrm{cost}_2$ with **zero double-counting**.

At the root ($X_{\mathrm{root}} = \emptyset$, $V_{\mathrm{root}} = V$, $U_{\mathrm{root}} \setminus X_{\mathrm{root}} \supseteq V_{\mathrm{net}}$), every edge/hyperedge has been forgotten and charged exactly once. For the time bound, let $v = |X_t \cap V|$ and $h = |X_t \cap V_{\mathrm{net}}|$, so $v + h = |X_t| \le w + 1$. At any node $s$, every state in `dp_tables[s]` assigns all vertices of the fixed subset $V_s$ to cores, so $\sum_{c=0}^{k-1} n_c = |V_s|$ fixes $n_{k-1}$ from $(n_0, \dots, n_{k-2})$, leaving at most $C_{\mathbf{B}} := \prod_{c=0}^{k-2} (\min(n, B_c) + 1)$ feasible count vectors and at most $k^v (2^k)^h C_{\mathbf{B}}$ states in `dp_tables[s]`. At a `JOIN` node $t$ ($X_t = X_{t_1} = X_{t_2}$), grouping both child tables by the $k^v$ colorings of $X_t \cap V$ pairs at most $(2^k)^h C_{\mathbf{B}}$ left states with at most $(2^k)^h C_{\mathbf{B}}$ right states per coloring, examining at most $k^v (2^k)^{2h} C_{\mathbf{B}}^2 = k^v (4^k)^h C_{\mathbf{B}}^2 \le \max(k, 4^k)^{w+1} \prod_{c=0}^{k-2} (\min(n, B_c) + 1)^2$ pairs ($k^{w+1} C_{\mathbf{B}}^2$ in `edge_cut` where $h = 0$; $16^{w+1} (\min(n, B_0) + 1)^2$ at $k = 2$ for multicast) with $O(w + k)$ operations per pair (`INTRO` and `FORGET` nodes perform at most $O((w + k) \cdot k \cdot k^v (2^k)^h C_{\mathbf{B}})$ work, strictly dominated by `JOIN`), summing over $t \in \mathcal{T}$ to the stated bound. $\blacksquare$

---

### Theorem 5.3 (Admissibility of General $k$-Way Branch-and-Bound Lower Bounds & Exhaustive Empirical Verification)

*In `solve_capacitated_partition_bnb`, suppose vertices $V_{\mathrm{dec}} \subseteq V$ have been assigned to cores with remaining capacities $\mathrm{rem}[c] = B_c - |V_{\mathrm{dec}} \cap P^{-1}(c)| \ge 0$ and accumulated decided cost $C_{\mathrm{dec}}$.*

1. **Edge-Cut Admissible Lower Bound**: *For each unassigned vertex $x \in V \setminus V_{\mathrm{dec}}$ and core $c$, let $\phi(x, c) := \sum_{y \in V_{\mathrm{dec}} : P(y) \ne c} (w(x, y) + w(y, x))$. Then every capacity-feasible completion $P \in \mathcal{A}_k(V, \mathbf{B})$ satisfies*
   $$
   W_{\mathrm{out}}(P) \ge C_{\mathrm{dec}} + \sum_{x \in V \setminus V_{\mathrm{dec}}} \min_{\substack{0 \le c < k \\ \mathrm{rem}[c] > 0}} \phi(x, c).
   $$
2. **Multicast Capacity-Spill Admissible Lower Bound**: *Let $S_{\mathrm{mono}}$ be the set of active out-stars $e_v$ ($v \in V_{\mathrm{act}}$) whose currently assigned members $e_v \cap V_{\mathrm{dec}}$ are non-empty and monochromatic on some single core $c_0(v)$, while $|e_v \setminus V_{\mathrm{dec}}| > \mathrm{rem}[c_0(v)]$. Then in both `multicast_exit` and `multicast_conn`, every capacity-feasible completion $P \in \mathcal{A}_k(V, \mathbf{B})$ satisfies*
   $$
   C_{\mathrm{mcast}}(P) \ge C_{\mathrm{dec}} + \sum_{v \in S_{\mathrm{mono}}} r_v.
   $$

**Proof.**
(1) Partition all cut pairs $\{u, y\}$ ($u \ne y, P(u) \ne P(y)$) into: (i) $u, y \in V_{\mathrm{dec}}$ (sum $= C_{\mathrm{dec}}$); (ii) $x \in V \setminus V_{\mathrm{dec}}, y \in V_{\mathrm{dec}}$, where each such pair has a unique unassigned endpoint $x$ (which must receive a core $P(x)$ with $\mathrm{rem}[P(x)] > 0$), so summing $\phi(x, P(x)) \ge \min_{c : \mathrm{rem}[c] > 0} \phi(x, c)$ over $x \in V \setminus V_{\mathrm{dec}}$ never double-counts any edge; and (iii) $x, z \in V \setminus V_{\mathrm{dec}}$ (non-negative, dropped).

(2) For each $v \in S_{\mathrm{mono}}$, $C_{\mathrm{dec}}$ currently includes $0$ cost from $e_v$ (since $|P(e_v \cap V_{\mathrm{dec}})| = 1$). By pigeonhole, at most $\mathrm{rem}[c_0(v)] < |e_v \setminus V_{\mathrm{dec}}|$ of the remaining unassigned members of $e_v$ can be placed on core $c_0(v)$ in any capacity-feasible completion $P$, so at least one member of $e_v \setminus V_{\mathrm{dec}}$ receives a core $c' \ne c_0(v)$. Thus $|\{P(u) : u \in e_v\}| \ge 2$, adding at least $r_v$ in both `multicast_exit` and `multicast_conn`. $\blacksquare$

---

### 5.4 Summary of Built-In Exhaustive Cross-Validation (`general_digraph_solver.py`)

Running `python general_digraph_solver.py` executes **1,812 exhaustive and adversarial verification instances** in exact `int`/`Fraction` arithmetic across directed cycles, cyclic/transitive tournaments, multi-SCC condensation digraphs, complete bidirected cliques (with and without self-loops), reconvergent diamond DAGs, disconnected digraphs, floating-point weighted digraphs, $10^{400}$-scale integer/mixed digraphs, and $n = 1100$ deep graphs:

| Verification Suite Component | Ground-Truth Oracle | Tested Regime & Topologies | Instances | Mismatches |
|---|---|---|---:|---:|
| **Directed CPM (`solve_directed_cpm`)** + Traag Equilibrium Certificate + Phase Transitions ($\gamma_{\min}, \gamma_{\max}$, boundaries & Tournament Collapse) | Exhaustive Bell-number $B_n$ set-partition enumeration ($B_9 = 21,147$) | $n = 1 \dots 9$; cycles, tournaments, SCC-DAGs, cliques, diamonds, disconnected, loopy, float weights | $627$ | **$0$** |
| **Leicht-Newman Directed Modularity (`solve_directed_modularity`)** + Sharp Bounds $[-\frac{1}{2}, 1 - \frac{1}{k}]$ + Flux-Imbalance Chirality Identity | Exhaustive Bell-number $B_n$ set-partition enumeration | $n = 1 \dots 8$; multi-SCC cyclic/loopy digraphs + $C_4$ Eulerian vs. chiral reversal | $23$ (+ all $B_n$ bounds) | **$0$** |
| **Capacity-Constrained Cut & Multicast (`solve_capacitated_treewidth_dp` & `solve_capacitated_partition_bnb`)** | Exhaustive $k^n$ assignment enumeration | $k=2$ ($n \le 9$), $k=3$ ($n \le 7$), $k=4$ ($n \le 5$); `multicast_conn`, `multicast_exit`, `edge_cut`; infeasible, zero-core, tight, slack $\mathbf{B}$ | $1,040$ | **$0$** |
| **Unconstrained 2-Terminal Multicast Min-Cut (`solve_unconstrained_terminal_multicast_mincut`)** | Exhaustive $2^n$ terminal-cut enumeration | $n = 2 \dots 10$; multi-SCC cyclic digraphs via Lawler flow network + Dinic max-flow | $36$ | **$0$** |
| **Rooted Out-Tree Special-Case Consistency** ($\mathrm{tw}(\mathcal{I}(T)) \le 1$ fast path) | [tree_partition_dp.py](tree_partition_dp.py) `solve_tree_dp` | $n = 1 \dots 15$; random rooted out-trees with random capacities $(B_0, B_1)$ | $75$ | **$0$** |
| **Basic $\mathrm{MQ}_{1998}$ Disconnected-Component Pathology vs. $\mathrm{MQ}_{\mathrm{Turbo}}$, CPM, $Q_{\mathrm{dir}}$** | Exact rational evaluation | $K_{10}^{\leftrightarrow} \sqcup (10 \to 11)$ ($n = 12$): $\mathrm{MQ}_{1998}(\{V\}) = \frac{91}{144} > \frac{23}{40} = \mathrm{MQ}_{1998}(\mathcal{P}_{\mathrm{WCC}})$ | Exact | **$0$** |
| **Adversarial Numerical, Recursion & Scale Regressions** | Exact `Fraction` / `int` & brute-force oracles | Sub-$10^{-12}$ zero-cost & Dinic paths, $10^{16}$ dynamic-range CPM & lossless `induced_subgraph`, $10^{20}$ self-loop cancellation, $n = 500 \dots 1100$ iterative Dinic / Nice-TD / BnB / Tarjan SCC, $k = 100$ `bit_count()` Nice-TD, $10^{400}$ integer & mixed float CPM, input validation | $11$ | **$0$** |

---

## 6. Machine-Checked Lean 4 Verification (`MO84305/StructuralTheorems.lean`)

The core algebraic, order-theoretic, and local-optimality theorems of Sections 2–3 have been formalized and machine-checked with **zero `sorry`s and zero custom axioms** (`#print axioms` depends exclusively on standard Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]`) in [StructuralTheorems.lean](lean_project/MO84305/StructuralTheorems.lean) under `leanprover/lean4:v4.33.1` + `Mathlib v4.33.1` (matching Left to Solve's pinned `formal-conjectures@9097e2f` toolchain).

### 6.1 Reproducible Verification Command

```bash
cd lean_project
lake exe cache get   # first time only, to fetch Mathlib v4.33.1 precompiled .olean files
lake env lean MO84305/StructuralTheorems.lean
```

### 6.2 Theorem-to-Lean Cross-Reference Table (`namespace MO84305.StructuralTheorems`)

| Mathematical Result in This Document | Lean 4 Declaration in `StructuralTheorems.lean` | Verified Statement Summary |
|---|---|---|
| **§1.1 Self-Loop / Off-Diagonal Decomposition & Cut Bound** | `loopWeight_add_offDiagWeight`, `outWeightSetoid_le_offDiagWeight` | $W_{\mathrm{loop}}(D) + W_{\mathrm{off}}(D) = W_{\mathrm{tot}}(D)$ and $0 \le W_{\mathrm{out}}(\mathcal{P}) \le W_{\mathrm{off}}(D)$ |
| **Theorem 1.1(1) Conservation (`Setoid` & `SetPartition`)** | `conservation_setoid`, `SetPartition.inWeight_add_outWeight` | $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$ |
| **Theorem 1.1(2) Monotone Coarse Collapse** | `monotone_coarse_optimal` | Monotone $F$ on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$ is maximized at $\{V\}$ (`coarseSetoid V`) |
| **Theorem 1.1(3) Zero-Cut $\iff$ WCC Refinement** | `outWeightSetoid_eq_zero_iff_wcc_le` | $W_{\mathrm{out}}(\mathcal{P}) = 0 \iff \mathcal{P}_{\mathrm{WCC}}(D) \le \mathcal{P}$ |
| **Theorem 1.1(3) Principal-Filter Maximizer Set** | `strict_segment_maximizer_iff_wcc_le` | Under strict monotonicity on $\Delta \in (0, W_{\mathrm{off}}(D)]$, maximizers $= \{\mathcal{P} : \mathcal{P}_{\mathrm{WCC}}(D) \le \mathcal{P}\}$ |
| **Theorem 1.2(2) Acyclic Quotient $\implies$ SCC Refinement** | `scc_le_of_isAcyclicQuotient` (`acyclicQuotient_le_scc`) | $\mathrm{IsAcyclicQuotient}\; w\; \mathcal{P} \implies \mathcal{P}_{\mathrm{SCC}}(D) \le \mathcal{P}$ |
| **Theorem 1.2(2) SCC Condensation Acyclicity** | `isAcyclicQuotient_scc` | $\mathrm{IsAcyclicQuotient}\; w\; (\mathrm{sccSetoid}\; w)$ ($\mathcal{P}_{\mathrm{SCC}}(D)$ is unique $\le$-least) |
| **Theorem 1.2(3) Strict Containment Counterexample** | `scc_le_not_implies_acyclicQuotient` | Explicit `Fin 3` ($0 \to 1 \to 2$, $\{\{0,2\},\{1\}\}$) proof that $\mathcal{P}_{\mathrm{SCC}} \le \mathcal{P} \not\Rightarrow D/\mathcal{P}$ acyclic |
| **Theorem 1.3(1) / 2.1(1) CPM Self-Loop Invariance** | `cpmTotal_eq_loopWeight_add_cpmObjective` | $\Phi_{\mathrm{CPM}}^{\mathrm{tot}}(\mathcal{P}; \gamma) = W_{\mathrm{loop}}(D) + \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma)$ |
| **Theorem 2.1(1) CPM Pairwise Symmetrization** | `cpmBlock_eq_half_sym_sum`, `cpmObjective_symmetrization_invariance` | $\Phi_{\mathrm{CPM}}^{\neq}$ depends strictly on symmetrized off-diagonal weights $w(u,v)+w(v,u)-2\gamma$ |
| **Theorem 2.1(2) Tournament Collapse Corollary** | `cpmObjective_eq_zero_of_const_sym` | $w(u,v)+w(v,u) = 2\gamma \implies \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) = 0$ for all $\mathcal{P} \in \Pi(V)$ |
| **Theorem 2.1(2) Coarse-Collapse Multiway Criterion** | `cpm_coarse_sub_eq_outWeight_sub_interPairs`, `cpm_coarse_optimal_iff` | $\{V\}$ optimal $\iff \forall \mathcal{P},\, \gamma N_{\mathrm{out}}(\mathcal{P}) \le W_{\mathrm{out}}(\mathcal{P})$ (2-way mediant equivalence to $\gamma \le \gamma_{\min}(D)$ & strict uniqueness proved in §3) |
| **Theorem 2.1(2) Singleton-Collapse Sufficiency** | `cpm_singleton_optimal_of_ge_max` | $(\forall u \ne v,\, w(u,v)+w(v,u) \le 2\gamma) \implies \mathcal{P}_{\mathrm{sing}}$ globally maximizes CPM (converse & strict uniqueness proved in §3) |
| **Theorem 2.1(3) Comparative Statics Monotonicity** | `cpm_comparative_statics` | $\gamma_1 < \gamma_2 \implies N_{\mathrm{in}}(\mathcal{P}_2^*) \le N_{\mathrm{in}}(\mathcal{P}_1^*)$ and ($\gamma_1 \ge 0 \implies W_{\mathrm{in}}^{\neq}(\mathcal{P}_2^*) \le W_{\mathrm{in}}^{\neq}(\mathcal{P}_1^*)$; $\gamma_1 < 0$ case proved via Theorem 2.1(2) in §3) |
| **Theorem 2.1(4)(i) Traag Internal Cohesion (`split`)** | `cpm_maximizer_internal_cohesion` | Every CPM maximizer block split $C = S \sqcup T$ satisfies $2\gamma|S||T| \le W(S,T)+W(T,S)$ |
| **Theorem 2.1(4)(ii) Traag Loose Coupling (`merge`)** | `cpm_maximizer_loose_coupling` | Every CPM maximizer block pair $C \ne D$ satisfies $W(C,D)+W(D,C) \le 2\gamma|C||D|$ |
| **Theorem 3.1(2) Leicht-Newman Net-Flux Identity** | `directedModularity_eq_symModularity_add_flux_sq` | $Q_{\mathrm{dir}}(D,\mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}},\mathcal{P}) + \frac{1}{4m^2}\sum_{C\in\mathcal{P}}(W(C,V\setminus C)-W(V\setminus C,C))^2$ |

---

## References

1. **MathOverflow #84305** (`reddoc`, 2011): *Finding optimal vertex partitioning of graphs to maximize cohesion and minimize coupling*, https://mathoverflow.net/questions/84305 (Left to Solve `mo-84305`).
2. **S. Mancoridis, B. S. Mitchell, C. Rorres, Y. Chen, E. R. Gansner** (1998): *Using automatic clustering to produce high-level system organizations of source code*, Proc. 6th IEEE IWPC, pp. 45–52; **B. S. Mitchell, S. Mancoridis** (2006): *On the automatic modularization of software systems using the Bunch tool*, IEEE Trans. Software Eng. 32(3):193–208.
3. **V. A. Traag, P. Van Dooren, Y. Nesterov** (2011): *Narrow scope for resolution-limit-free community detection*, Phys. Rev. E 84, 016114.
4. **E. A. Leicht, M. E. J. Newman** (2008): *Community structure in directed networks*, Phys. Rev. Lett. 100, 118703.
5. **N. Bansal, A. Blum, S. Chawla** (2004): *Correlation clustering*, Machine Learning 56:89–113; **R. Shamir, R. Sharan, D. Tsur** (2004): *Cluster graph modification problems*, Discrete Appl. Math. 144:173–187.
6. **U. Brandes, D. Delling, M. Gaertler, R. Görke, M. Hoefer, Z. Nikoloski, D. Wagner** (2008): *On modularity clustering*, IEEE Trans. Knowl. Data Eng. 20(2):172–188.
7. **E. L. Lawler** (1973): *Cutsets and partitions of hypergraphs*, Networks 3(3):275–285.
8. **M. R. Garey, D. S. Johnson, L. Stockmeyer** (1976): *Some simplified NP-complete graph problems*, Theor. Comput. Sci. 1(3):237–267.
9. **A. Noack** (2003): *An energy model for visual graph clustering*, Proc. Graph Drawing (GD 2003), LNCS 2912, pp. 425–436; **A. Noack** (2009): *Modularity clustering is force-directed layout*, Phys. Rev. E 79, 026102.
10. **F. Chung** (2005): *Laplacians and the Cheeger inequality for directed graphs*, Ann. Comb. 9:1–19.
