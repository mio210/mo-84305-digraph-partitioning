# MO #84305 — Lean 4 statement and self-contained proofs

Companion files: [mo-84305.lean](statements/mo-84305.lean) (the Left to Solve statement, 1 `sorry` on `main`),
[MainProof.lean](lean_project/MO84305/MainProof.lean) (0-`sorry` machine-checked Lean 4 proof of `main` + Basic MQ properties),
[StructuralTheorems.lean](lean_project/MO84305/StructuralTheorems.lean) (0-`sorry` machine-checked Lean 4 proofs of general-digraph structural theorems),
[mo84305_source_analysis.md](mo84305_source_analysis.md) (source & literature analysis),
[general_digraph_theory.md](general_digraph_theory.md) (axiomatic theory, complexity dichotomy, and exact solver).
All finite-graph empirical claims below were cross-checked against exact-rational exhaustive enumeration scripts (`n ≤ 7`).

---

## 0. What Left to Solve asks for

`https://lefttosolve.com/p/mo-84305/agent.txt` (fetched 2026-12-10) lists the problem as **FORMALIZE**:
"open but has no Lean statement yet". The deliverable is `statements/mo-84305.lean`. It has to compile with
**exactly one `sorry`** (the body of `theorem main`), use namespace `OMA.S_mo_84305`, define everything it needs without `sorry`/`axiom`, and
"state the problem EXACTLY as the source states it". The rules also say: "If the source is ambiguous, pick the standard
reading and say so in a comment, citing the source", and "state existence/bounds as asked".

**The source** (question by reddoc, 2011-12-26):

> Given a directed graph, find an optimal vertex partitioning to maximize the edges inside partitions (strong cohesion)
> and minimize them between partitions (loose coupling). I've yet to find the exact metric to optimize for but is there
> an algorithm that can do something like this?

The asker's comment (2011-12-28) answers Boris Novikov's question "maximize the *number* of edges?":

> The number of edges is definitely not a good metric because it would always lead to a trivial partitioning (with a
> single partition containing all the vertices). I think the "density" of the edges (= number of edges over maximal
> possible edges in the partition squared) may be a better metric.

The answers: Musick points to energy models (Noack, LinLog) and says many variants are NP-hard. Venkat points to correlation clustering and asks
"where do you use the directed nature?". RobPratt's comment links Modularity (networks).

### 0.1 Why the literal reading is degenerate: the Conservation Identity

Notation used throughout: $D=(V,w)$ is a finite digraph with $w:V\times V\to\mathbb R_{\ge 0}$. Loops $w(v,v)$ and antiparallel pairs are allowed, and an unweighted digraph has $w\in\{0,1\}$.
$\Pi(V)$ is the set of partitions of $V$ into non-empty blocks. For $\mathcal P\in\Pi(V)$ write $u\sim_{\mathcal P}v$ if $u,v$ lie in the same block, and
$$W_{\rm in}(\mathcal P)=\sum_{u\sim v}w(u,v),\qquad W_{\rm out}(\mathcal P)=\sum_{u\not\sim v}w(u,v),\qquad W=\sum_{u,v}w(u,v).$$

**Theorem 1 (Conservation and monotone degeneracy).**
(a) $W_{\rm in}(\mathcal P)+W_{\rm out}(\mathcal P)=W$ for every $\mathcal P\in\Pi(V)$.
(b) Let $F:\mathbb R^2\to\mathbb R$ be such that $x\mapsto F(x,W-x)$ is strictly increasing. This holds, for example, when $F$ is non-decreasing in $W_{\rm in}$, non-increasing in $W_{\rm out}$, and strictly monotone in at least one of them. Let $\mathcal P_{\rm WCC}$ be the partition into weak components of the support digraph $\{(u,v):w(u,v)>0\}$. Then
$$\arg\max_{\mathcal P\in\Pi(V)}F(W_{\rm in}(\mathcal P),W_{\rm out}(\mathcal P))=\{\mathcal P:\ \mathcal P_{\rm WCC}\preceq\mathcal P\}$$
($\preceq$ = "refines"). So $\{V\}$ is always optimal, and it is the unique optimum iff $D$ is weakly connected.
(c) (Directed dual.) Let the quotient $D/\mathcal P$ have an arc $B\to B'$ ($B\ne B'$) whenever some $w(u,v)>0$ with $u\in B$, $v\in B'$. Among
the partitions whose quotient is acyclic, the strong-component partition $\mathcal P_{\rm SCC}$ is the finest. It has acyclic quotient, and it refines every partition with acyclic quotient.

*Proof.* (a) Every ordered pair $(u,v)$ satisfies exactly one of $u\sim v$, $u\not\sim v$.
(b) By (a), $F(W_{\rm in},W_{\rm out})=\varphi(W_{\rm out})$ with $\varphi(t)=F(W-t,t)$ strictly decreasing. Since $W_{\rm out}\ge 0$ and $W_{\rm out}(\{V\})=0$,
the maximizers are exactly the partitions with $W_{\rm out}(\mathcal P)=0$. Such a partition has no positive-weight arc joining two different blocks. Then by induction along
an undirected support path, each weak component lies inside one block, so $\mathcal P_{\rm WCC}\preceq\mathcal P$. Conversely, if every weak component lies inside one
block, then no support arc crosses blocks, so $W_{\rm out}=0$. $\{V\}$ is the unique such partition iff $\mathcal P_{\rm WCC}=\{V\}$.
(c) The condensation $D/\mathcal P_{\rm SCC}$ is acyclic. A directed cycle $C_1\to\dots\to C_r\to C_1$ ($r\ge2$, distinct SCCs) would make all
vertices of $C_1\cup\dots\cup C_r$ mutually reachable, contradicting maximality of SCCs. Now let $D/\mathcal P$ be acyclic, and suppose $u,v$ lie in the same SCC but in
different blocks. Concatenate a directed path $u\rightsquigarrow v$ with a directed path $v\rightsquigarrow u$, and map each vertex to its block. Delete repeated consecutive blocks. The result is a closed
directed walk in $D/\mathcal P$ through at least two distinct blocks, so it contains a directed cycle. This is a contradiction, so every SCC lies inside one block. $\square$

So any $F$ that rewards $W_{\rm in}$ and penalizes $W_{\rm out}$, and does nothing else, is solved by a connected-components routine. This is the trivial
partition the asker rejects. Competing PR `lefttosolve2/open-math-agents#165556` formalizes exactly this reading ("finest simultaneous optimum = weak
components"), so it states what the asker calls "definitely not a good metric". A faithful statement therefore needs a metric that
(i) penalizes missing arcs inside blocks, or (ii) normalizes by block size. The asker's density $e(C)/|C|^2$ does (ii).

---

## 1. The reading formalized in `statements/mo-84305.lean`

**Modeling scope (for human review).** MO #84305 explicitly leaves the optimization metric undecided (*"I've yet to find the exact metric to optimize for"*), while rejecting raw edge counts, suggesting per-block density $e(C)/|C|^2$, and engaging positively with energy models and correlation clustering in the thread. Selecting **Basic Modularization Quality (MQ)** below supplies a concrete published aggregation rule and coupling penalty extending that per-block density suggestion. It is **one canonical published reading** rather than a uniquely compelled transcription; Left to Solve's `FORMALIZE` human review is required to assess this modeling choice against alternatives such as correlation clustering / Constant Potts Model (§2.1) or Leicht–Newman directed modularity (§2.2). (`Credit: @<your GitHub handle>` at line 7 of `mo-84305.lean` is kept verbatim from Left to Solve's `agent.txt` skeleton.)

**Metric.** "Cohesion" and "coupling" are software-engineering terms. The asker's density "edges over maximal possible edges in the partition squared" is
the *intra-connectivity* $A_i=\mu_i/N_i^2$ of the cohesion-minus-coupling objective for directed module-dependency graphs, the
**Basic Modularization Quality** (Mancoridis, Mitchell, Rorres, Chen, Gansner, *Using automatic clustering to produce high-level system organizations
of source code*, IWPC 1998; objective of the Bunch tool). For a partition with clusters $1,\dots,k$:
$$A_i=\frac{\mu_i}{N_i^2},\qquad E_{ij}=\frac{\varepsilon_{ij}}{2N_iN_j}\ (i\neq j,\ \text{with } E_{ii}=0),\qquad
\mathrm{MQ}=\begin{cases}\dfrac1k\sum_i A_i-\dfrac{1}{k(k-1)/2}\sum_{i<j}E_{ij}, & k>1\\[4pt] A_1, & k=1.\end{cases}$$
Here $\mu_i$ is the number of arcs with both ends in cluster $i$, $N_i$ is the size of cluster $i$, and $\varepsilon_{ij}$ is the number of arcs between clusters $i$ and $j$ in **either** direction.
(The paper displays the coupling sum as $\sum_{i,j}E_{ij}$. Its worked 3-cluster example sums 3 inter-cluster terms, confirming the unordered-pair $i<j$ interpretation alongside the paper's bound $-1\le\mathrm{MQ}\le1$; read over ordered pairs with $\varepsilon_{ij}$ counted in both directions, the coupling term could reach $2$.)

**"Is there an algorithm"** is stated literally: there is a `Computable₂` map, i.e. a total function that a Turing machine computes, from finite digraphs to label lists decoding to vertex partitions
of maximum MQ. The source states no efficiency requirement, so the statement imposes none (see §1.3).

### 1.1 Encoding (Lean ↔ mathematics)

| Lean | Mathematics |
|---|---|
| `n : ℕ`, `E : List (ℕ × ℕ)` | digraph on `Fin n`: $u\to v$ iff $(u,v)\in E$ (`toDigraph`, Mathlib `Digraph`, loops allowed) |
| `c : Fin n → ℕ` | partition into the non-empty fibres of $c$ |
| `clusters c = univ.image c` | the set of used labels; $k=$ `(clusters c).card` |
| `clusterSize c a` | $N_a$ |
| `arcsFromTo n E c a b` | #arcs from cluster $a$ to cluster $b$ ($\mu_a$ when $a=b$) |
| `intraConnectivity`, `interConnectivity`, `MQ` | $A_a$, $E_{ab}$ (evaluated by `MQ` strictly on $a<b$), MQ ($\mathbb Q$-valued) |
| `ofLabels n l` | the labelling $i\mapsto l[i]$ (default `0` if $i\ge|l|$; indices $\ge n$ ignored) |

Properties of the encoding:
* **Every digraph and every partition is represented.** A digraph on `Fin n` is `toDigraph n E` with $E$ = its list of arcs. A partition
  $\{B_1,\dots,B_k\}$ is the fibre partition of $c(v)=j$ for $v\in B_j$. Every labelling `c : Fin n → ℕ` is realized as `ofLabels n l` for the length-$n$ list $[c(0),\dots,c(n-1)]$; conversely, an algorithm output list `l` need not have length $n$ (`[]` decodes to the 1-block all-`0` partition, short lists pad missing entries with `0`, and entries past index $n-1$ are ignored).
* **Duplicates and out-of-range pairs are harmless.** Arcs are counted as `#{p : Fin n × Fin n | (p.1,p.2) ∈ E ∧ …}`, so a repeated
  entry of $E$ is counted once, and an entry with a coordinate $\ge n$ never matches a vertex pair. Hence $\mu_a\le N_a^2$ and
  $\varepsilon_{ab}\le 2N_aN_b$.
* **Empty clusters and diagonal coupling never enter.** $k$ is the number of labels actually used, all sums range over `clusters c`, and `interConnectivity` is summed only over off-diagonal pairs `a < b` (so `interConnectivity n E c a a` is never evaluated by `MQ`). Unused labels never enter
  $k$, $1/k$ or $\binom k2^{-1}$.
* **Label invariance.** MQ depends only on the fibre partition (`MQ_fibre_invariant` in `MainProof.lean`), because the data are $k$, $N_a$ and arc counts between fibres. Relabelling by any bijection on used labels (even order-reversing) permutes the summands: in the unordered-pair sum, $E_{ab}=E_{ba}$ is symmetric, so the pairs `a < b` cover each unordered pair of distinct fibres once regardless of label order.
* **Boundary cases.** $n=0$: no clusters, $k=0$, and Lean's totalized division `x/0=0` gives MQ $=0$ (an explicit totalized extension beyond nonempty clustering; the empty partition is the only one). $k=1$: the explicit branch gives $A_1$.
  Clusters are non-empty, so no division by zero occurs when $k\ge1$.

### 1.2 Properties of MQ (proved here, used to justify the reading)

**Proposition 2 (range, symmetry).** (a) $-1\le\mathrm{MQ}\le 1$. (b) MQ is invariant under reversing all arcs, and more generally under any change
of $D$ that preserves, for every pair of vertices, the multiset of arcs between them up to orientation. (c) For $k\ge2$, $\mathrm{MQ}=1$ iff every block induces a complete
digraph with all loops and there are no arcs between blocks. For $k=1$, $\mathrm{MQ}=1$ iff $D$ is complete with all loops.

*Proof.* (a) Arcs inside cluster $i$ form a subset of $C_i\times C_i$, so $0\le A_i\le1$. Arcs between $C_i$ and $C_j$ form a subset of $(C_i\times C_j)\cup(C_j\times C_i)$, so $0\le E_{ij}\le1$.
For $k>1$, MQ is the average of $k$ numbers in $[0,1]$ minus the average of $\binom k2$ numbers in $[0,1]$. For $k\le1$, MQ is $A_1\in[0,1]$ or $0$.
(b) $\mu_i$ counts arcs whose endpoints both lie in $C_i$, and $\varepsilon_{ij}$ counts arcs with one endpoint in each of $C_i,C_j$. Both counts ignore orientation.
(c) MQ $=1$ forces both averages to their extremes: all $A_i=1$ ($\mu_i=N_i^2$) and all $E_{ij}=0$. $\square$

**Corollary 3 (non-degeneracy).** If $D$ is a disjoint union of $m\ge1$ complete loopy digraphs $K_1,\dots,K_m$, then the component partition
is the **unique** MQ-maximizer, with value $1$. A block with $A=1$ is complete with loops, so it lies inside one $K_t$. If $k\ge2$, the condition $E=0$ makes every block a union of components.
Combined, the blocks are exactly the components. When $m=1$, $k\ge2$ is impossible because $E_{ij}>0$. Now take two loopy $K_3$'s joined by a single arc. The digraph is weakly connected, so by Theorem 1 every
edge-count objective returns $\{V\}$. MQ returns the split, with value $17/18$ against $19/36$ for $\{V\}$ (brute force over all 203 partitions).

**Remark 4 (a documented pathology of Basic MQ).** Averaging $A_i$ over clusters penalizes small sparse clusters. Take $D=\overleftrightarrow{K_{10}}\sqcup(u\to v)$ (loopless bidirected
$K_{10}$ plus a disjoint arc). The component partition scores $\tfrac12(\tfrac{90}{100}+\tfrac14)=\tfrac{23}{40}$, but $\{V\}$ scores $\tfrac{91}{144}>\tfrac{23}{40}$ (checked
exactly). So Basic MQ can merge weakly disconnected parts. This is a property of Basic MQ, i.e. of Mancoridis et al.'s aggregation of the asker's density (the
$(1/k)$-averaging, the coupling term and the $k=1$ convention are theirs), not of the translation. The asker proposed only the per-block density; the additive
$\sum_i A_i$ keeps the components ($1.15>91/144$). Mitchell–Mancoridis' later TurboMQ $=\sum_C \frac{2\mu_C}{2\mu_C+\varepsilon_C}$ is the usual fix. Here it prefers the components ($2$ vs $1$), but it only ties when a component has no arcs (e.g. $\overleftrightarrow{K_{10}}\sqcup\{z\}$: $1=1$, with $0/0:=0$). The Lean statement keeps the published metric and does not "repair" it, because the rules forbid changing the problem.

### 1.3 Status of `theorem main`

```lean
theorem main :
    ∃ alg : ℕ → List (ℕ × ℕ) → List ℕ, Computable₂ alg ∧
      ∀ (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ),
        MQ n E c ≤ MQ n E (ofLabels n (alg n E))
```

**Theorem 5 (the answer to the literal question is "yes").** `main` is true (machine-checked with zero `sorry`s in `MO84305/MainProof.lean`).

*Proof (matching `MainProof.lean` step for step).*
1. *Candidate space (`allLists n n`).* Recursively define `allLists n 0 = [[]]` and `allLists n (j + 1) = (allLists n j).flatMap (fun l => (List.range n).map (· :: l))`, so `l ∈ allLists n n` iff `l.length = n` and every entry of `l` is `< n` (`mem_allLists`; $|\texttt{allLists}\ n\ n| = n^n$). Call `l` `Valid n l` if `∀ i < n, l.getD i 0 < n`; both `[]` (`valid_nil`, which decodes via `ofLabels n []` to the 1-block all-`0` partition) and every `l ∈ allLists n n` (`valid_of_mem`) are `Valid n`.
2. *Exact natural-number score via denominator clearing (`MQ_mul_DD`, `MQ_le_iff`).* Set $D_n = (n!)^4 > 0$ (`DD n`, positive even at $n = 0$ where $0! = 1$). For every `Valid n l`, the cluster count $k$ and every non-empty cluster size $N_a$ satisfy $1 \le k, N_a \le n$, hence divide $n!$, so $k N_a^2 \mid D_n$ and (when $k \ge 2$) $k(k-1) N_a N_b \mid D_n$. Multiplying $\mathrm{MQ}$ by $D_n$ gives $\mathrm{MQ}(n, E, \texttt{ofLabels}\ n\ l) \cdot D_n = (X_s(n, E, l) : \mathbb{Q}) - (Y_s(n, E, l) : \mathbb{Q})$, where $X_s, Y_s \in \mathbb{N}$ are bounded natural-number sums (taking the difference in $\mathbb{Q}$ avoids truncated $\mathbb{N}$-subtraction). Therefore $\mathrm{MQ}(l_1) \le \mathrm{MQ}(l_2) \iff X_s(l_1) + Y_s(l_2) \le X_s(l_2) + Y_s(l_1)$ in $\mathbb{N}$.
3. *Algorithm & optimality (`bruteForce`, `bruteForce_optimal`).* Define `bruteForce n E = (allLists n n).foldl (step n E) []`, where `step n E best l` switches to `l` iff $X_s(\text{best}) + Y_s(l) < X_s(l) + Y_s(\text{best})$ (so ties keep the earlier accumulator, e.g. `[]` when the all-`0` partition is already optimal or when $n = 0$). By induction along `foldl` (`foldl_step_spec`), the output dominates `[]` and every `l ∈ allLists n n`. Given any competitor `c : Fin n → ℕ`, let `rankLabel c v = #{a ∈ clusters c | a < c v} < n` (the rank of label `c v` among used labels in natural order). Then `rankLabel c` preserves both fibre equality and strict label order (`rankLabel_iff`), so $\mathrm{MQ}(c) = \mathrm{MQ}(\texttt{rankLabel}\ c)$ (`MQ_congr`), and `rankLabel c = ofLabels n l` for the length-$n$ list `l = (List.range n).map ... ∈ allLists n n`. Hence $\mathrm{MQ}(c) \le \mathrm{MQ}(\texttt{ofLabels}\ n\ (\texttt{bruteForce}\ n\ E))$.
4. *Computability (`primrec_bruteForce`).* Bounded sums over `List.range`, list membership on `ℕ × ℕ`, `List.getD`, factorial, natural division/multiplication/addition/subtraction, `allLists`, and `List.foldl` are all assembled directly from the `Primrec` combinators of `Mathlib.Computability.Primrec` (`primrec_bruteForce : Primrec₂ bruteForce`), yielding `Computable₂ bruteForce` via `Primrec₂.to_comp`. $\square$

> [!IMPORTANT]
> Under the Basic MQ reading chosen in §1 (which requires human review on Left to Solve because MO #84305 left the exact metric undecided), `main` is a literal formalization of "is there an algorithm", and it is *provable*: the question as asked has the affirmative answer of
> exhaustive search. The `Computable₂` conjunct keeps it non-vacuous: without it, `∃ alg` would follow from choice alone. The
> interesting variant, a **polynomial-time** algorithm, is not in the source, so adding it would be a strengthening the rules forbid. It is also out of reach. Directed
> modularity contains Newman modularity (the symmetric digraph of an undirected graph has $Q_{\rm dir}=Q$), whose maximization is NP-hard
> (Brandes et al., *On modularity clustering*, IEEE TKDE 2008). CPM at $\gamma=\tfrac12$ on symmetric digraphs is correlation clustering, NP-hard
> (Bansal–Blum–Chawla 2004). The exact complexity of Basic MQ maximization is, to our knowledge, not settled in the literature. Bunch uses
> hill-climbing and genetic heuristics.

---

## 2. Alternative regularizations

### 2.1 Directed Constant Potts Model / correlation clustering

$H_\gamma(\mathcal P)=\sum_{C\in\mathcal P}\bigl(W^{\ne}(C,C)-\gamma|C|(|C|-1)\bigr)$, where $W^{\neq}$ omits loops. Put $s(u,v)=w(u,v)+w(v,u)$ for $u\ne v$. Since
$|C|(|C|-1)=2\binom{|C|}2$,
$$H_\gamma(\mathcal P)=\sum_{\{u,v\}:\ u\sim v,\ u\neq v}\bigl(s(u,v)-2\gamma\bigr).\tag{$*$}$$

**Lemma 6 (symmetrization).** $H_\gamma$ depends on $w$ only through $s=w+w^{\mathsf T}$, by $(*)$. So CPM, like MQ (Prop. 2b), cannot see arc orientation.
For a tournament ($s\equiv1$) at $\gamma=\tfrac12$, *every* partition has $H=0$.

**Theorem 7 (CPM phase thresholds).** Let $n\ge2$ and
$$\gamma_{\min}=\min_{\emptyset\ne S\subsetneq V}\frac{W(S,\bar S)+W(\bar S,S)}{2|S|(n-|S|)},\qquad \gamma_{\max}=\max_{u\neq v}\frac{s(u,v)}2 .$$
(a) $\{V\}$ maximizes $H_\gamma$ iff $\gamma\le\gamma_{\min}$, and it is the unique maximizer iff $\gamma<\gamma_{\min}$.
(b) The singleton partition maximizes $H_\gamma$ iff $\gamma\ge\gamma_{\max}$, and it is the unique maximizer iff $\gamma>\gamma_{\max}$.
(c) $\gamma_{\min}\le\gamma_{\max}$, with equality iff $s$ is constant on unordered pairs.
(d) If $\gamma_1<\gamma_2$, $\mathcal P_i$ maximizes $H_{\gamma_i}$, and $N_{\rm in}(\mathcal P)=\#\{\{u,v\}:u\sim v, u\ne v\}$, then $N_{\rm in}(\mathcal P_1)\ge N_{\rm in}(\mathcal P_2)$. If moreover $\gamma_1\ge0$, then
$W^{\ne}_{\rm in}(\mathcal P_1)\ge W^{\neq}_{\rm in}(\mathcal P_2)$.

*Proof.* For $\mathcal P\in\Pi(V)$ let $N_{\rm out}(\mathcal P)$ be the number of unordered pairs it separates, and let $S_{\rm out}(\mathcal P)=\sum_{\text{separated }\{u,v\}}s(u,v)=W_{\rm out}(\mathcal P)$.
By $(*)$, $H_\gamma(\{V\})-H_\gamma(\mathcal P)=W_{\rm out}(\mathcal P)-2\gamma N_{\rm out}(\mathcal P)$.

*Multiway = 2-way (mediant step).* Let $\mathcal P=\{C_1,\dots,C_m\}$ with $m\ge2$. Each separated pair is separated by exactly two of the cuts $(C_i,V\setminus C_i)$, so
$W_{\rm out}(\mathcal P)=\tfrac12\sum_i W_{\rm out}(\{C_i,\bar C_i\})$ and $N_{\rm out}(\mathcal P)=\tfrac12\sum_i|C_i|(n-|C_i|)$, with every $|C_i|(n-|C_i|)>0$. By the mediant
inequality $\frac{\sum a_i}{\sum b_i}\ge\min_i\frac{a_i}{b_i}$ ($b_i>0$), $\frac{W_{\rm out}(\mathcal P)}{2N_{\rm out}(\mathcal P)}\ge\gamma_{\min}$. Bipartitions are themselves partitions $\ne\{V\}$, so
$\gamma_{\min}=\min_{\mathcal P\neq\{V\}}W_{\rm out}(\mathcal P)/(2N_{\rm out}(\mathcal P))$.

(a) $\{V\}$ is optimal iff $W_{\rm out}(\mathcal P)\ge2\gamma N_{\rm out}(\mathcal P)$ for all $\mathcal P\ne\{V\}$ (all of which have $N_{\rm out}\ge1$), iff $\gamma\le\gamma_{\min}$.
If $\gamma<\gamma_{\min}$, every inequality is strict. If $\gamma=\gamma_{\min}$, a minimizing bipartition ties.
(b) $H_\gamma(\text{singletons})=0$. If $\gamma\ge\gamma_{\max}$, every summand of $(*)$ is $\le0$, so $H_\gamma\le0$. If moreover $\gamma>\gamma_{\max}$, every summand is $<0$, so every $\mathcal P$ with $N_{\rm in}\ge1$ has $H_\gamma<0$.
If $\gamma<\gamma_{\max}$, merging a maximizing pair $\{u,v\}$ (all other vertices singletons) gives $H_\gamma=s(u,v)-2\gamma>0$. If $\gamma=\gamma_{\max}$, that partition ties.
(c) Each bipartition ratio is the average of $s/2$ over the separated pairs, so it is $\le\gamma_{\max}$. If $s\equiv 2M$ is constant, every ratio is $M$. Conversely, suppose
$\gamma_{\min}=\gamma_{\max}=M$. Then in every bipartition the average of $s$ over separated pairs is at least the maximum $2M$, so every separated pair has $s=2M$. Every pair
$\{u,v\}$ is separated by $\{\{u\},V\setminus\{u\}\}$.
(d) Write $H_\gamma=S_{\rm in}-2\gamma N_{\rm in}$. Adding $H_{\gamma_1}(\mathcal P_1)\ge H_{\gamma_1}(\mathcal P_2)$ and $H_{\gamma_2}(\mathcal P_2)\ge H_{\gamma_2}(\mathcal P_1)$ gives
$2(\gamma_2-\gamma_1)(N_{\rm in}(\mathcal P_1)-N_{\rm in}(\mathcal P_2))\ge0$. The first inequality then gives $S_{\rm in}(\mathcal P_1)-S_{\rm in}(\mathcal P_2)\ge2\gamma_1(N_{\rm in}(\mathcal P_1)-N_{\rm in}(\mathcal P_2))\ge0$
when $\gamma_1\ge0$. Finally, $S_{\rm in}=W^{\neq}_{\rm in}$. $\square$

**Hardness.** For an undirected graph $G$ viewed as a symmetric 0/1 digraph, $s\in\{0,2\}$, and $(*)$ at $\gamma=\tfrac12$ gives
$H=\#\{\text{edges inside}\}-\#\{\text{non-edges inside}\}$. This equals the correlation-clustering agreement count minus the constant $\#\{\text{non-edges}\}$, so maximizing $H_{1/2}$ is NP-hard
(Bansal–Blum–Chawla 2004).

### 2.2 Leicht–Newman directed modularity

For $m=W>0$, with $k^{\rm out}_u=\sum_v w(u,v)$ and $k^{\rm in}_v=\sum_u w(u,v)$:
$$Q_{\rm dir}(\mathcal P)=\frac1m\sum_{u\sim v}\Bigl(w(u,v)-\frac{k^{\rm out}_uk^{\rm in}_v}{m}\Bigr)=\sum_{C}\bigl(\epsilon_C-a_Cb_C\bigr),$$
where $\epsilon_C=W(C,C)/m$, $a_C=W(C,V)/m$ and $b_C=W(V,C)/m$. Note $\sum_C a_C=\sum_C b_C=1$.

**Theorem 8 (sharp bounds).** For every $\mathcal P$ with $k=|\mathcal P|$ blocks, $-\tfrac12\le Q_{\rm dir}(\mathcal P)\le1-\tfrac1k$ (loops allowed).
Equality on the right holds for $k=1$ always. For $k\ge2$ it holds iff $W_{\rm out}(\mathcal P)=0$ and $a_C=b_C=\tfrac1k$ for all $C$. Equality on the left holds iff $W_{\rm in}(\mathcal P)=0$ and exactly two blocks carry all the
weight, each with $a_C=b_C=\tfrac12$.

*Proof.* Upper. For $k=1$, $Q=1-1\cdot1=0$. Let $k\ge2$ and $x_C=\min(a_C,b_C)$. Arcs inside $C$ both leave and enter $C$, so $\epsilon_C\le x_C$, and $a_Cb_C\ge x_C^2$. Put $X=\sum_C x_C\le1$.
By Cauchy–Schwarz, $\sum_C x_C^2\ge X^2/k$, so $Q\le\sum_C(x_C-x_C^2)\le X-X^2/k$. This is increasing for $X\le k/2$, and $k/2\ge1$, so $Q\le1-1/k$. Equality needs $X=1$. Then $\sum_C\min(a_C,b_C)=\sum_C a_C=\sum_C b_C$, which forces $a_C=b_C$.
Equality also needs every $x_C=1/k$ and $\epsilon_C=x_C$, so $\sum_C\epsilon_C=1$ and $W_{\rm out}=0$. These conditions are also sufficient.
Lower. Let $t=W_{\rm out}/m$ and let $o_C$, $i_C$ be the cut weight leaving and entering $C$, divided by $m$. Then $a_C=\epsilon_C+o_C$ and $b_C=\epsilon_C+i_C$. The weight leaving $C$ enters other blocks, so
$o_C\le t-i_C$, i.e. $z_C:=\tfrac{o_C+i_C}2\le\tfrac t2$. Put $y_C=\tfrac{a_C+b_C}2=\epsilon_C+z_C$, so $\sum_C y_C=1$, $y_C\le1$ and $a_Cb_C\le y_C^2$. Then
$\sum_C a_Cb_C\le\sum_C y_C(\epsilon_C+z_C)\le\sum_C\epsilon_C+\tfrac t2\sum_C y_C=\sum_C\epsilon_C+\tfrac t2$, hence $Q\ge-\tfrac t2\ge-\tfrac12$. Equality needs
$t=1$ (so all $\epsilon_C=0$), $a_C=b_C$, and $\sum_C y_C^2=\tfrac12$ with every $y_C\le\tfrac12$. Since $\sum_C y_C^2\le\tfrac12\sum_C y_C=\tfrac12$, equality forces every non-zero $y_C$ to be $\tfrac12$. $\square$

**Proposition 9 (orientation).** $Q_{\rm dir}$ is invariant under reversing *all* arcs: $w\mapsto w^{\mathsf T}$ swaps $k^{\rm out}$ and $k^{\rm in}$, and the double sum is symmetric
under $u\leftrightarrow v$. It is **not** a function of the symmetrization $s$, unlike CPM (Lemma 6) and MQ (Prop. 2b). Take
$D_1=\{0\to2,1\to0,2\to1,3\to0,3\to1\}$ and $D_2=\{0\to2,1\to0,1\to2,1\to3,3\to0\}$. They have the same underlying graph, but $D_1$ has maximum $Q_{\rm dir}=0$, attained by
$\{V\}$ and by $\{\{0,1,2\},\{3\}\}$, while $D_2$ has maximum $2/25$, attained only by $\{\{0,2\},\{1,3\}\}$ (exhaustive check). Of the classical objectives,
modularity is therefore the one that answers Venkat's "where do you use the directed nature?".

### 2.3 Hardness, multicast cut, exact solvers

Theorems on the directed out-star (multicast) cut generalizing `goal.md`, on submodularity and polynomial-time islands, on strong NP-hardness of capacity-constrained
cuts, and on correctness of the exact solver are proved in
[general_digraph_theory.md](general_digraph_theory.md) and implemented in
[general_digraph_solver.py](general_digraph_solver.py). They are not repeated here.

---

## 3. Mathlib identifiers used in the Lean file

`Digraph` (structure with field `Adj`, `Mathlib/Combinatorics/Digraph/Basic.lean`), `DecidableRel`, `Finset.univ`, `Finset.image`,
`Finset.filter` (via the `{x | p x}` Finset-builder notation), `Finset.card` (`#s` notation, `open Finset`), `Finset.sum` (`∑ a ∈ s, f a`),
`List.getD`, `Computable₂` (`Mathlib/Computability/Partrec.lean`; needs `Primcodable` instances for `ℕ`, `List`, `×`, all in Mathlib).

Each identifier was checked against Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`, pinned by Left to Solve's `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` on `leanprover/lean4:v4.33.1`):
`structure Digraph (V : Type*) where Adj : V → V → Prop` (Combinatorics/Digraph/Basic.lean);
`def Computable₂ … [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β → σ)` (Computability/Partrec.lean);
`instance list : Primcodable (List α)` (Computability/Primrec/List.lean); `instance prod`, `instance ofDenumerable` (gives `ℕ`)
(Computability/Primrec/Basic.lean); `scoped prefix:arg "#" => Finset.card` (Data/Finset/Card.lean); the Finset-builder elaborator for
`{x | p x}` / `{x : α | p x}` when the expected type is `Finset _` (Data/Fintype/Basic.lean, documented in Data/Finset/Filter.lean);
`def List.getD (as : List α) (i : Nat) (fallback : α) : α` (Lean core).

> [!NOTE]
> **Machine-checked in Lean 4 (`v4.33.1` + Mathlib `v4.33.1`).**
> 1. **[mo-84305.lean](statements/mo-84305.lean)** passes Left to Solve's unmodified `tools/lint.py` (`"ok": true, "errors": []`) and compiles cleanly under `lake env lean` (`EXIT=0`, emitting only the single expected `declaration uses 'sorry'` warning on `theorem main`).
> 2. **[MainProof.lean](lean_project/MO84305/MainProof.lean)** repeats the definitions and statement of `mo-84305.lean` verbatim inside `namespace OMA.S_mo_84305` and compiles with **zero `sorry`s, zero errors, and zero warnings**, proving:
>    - `OMA.S_mo_84305.main` (Theorem 5: `bruteForce` is primitive recursive via `primrec_bruteForce : Primrec₂ bruteForce`, hence `Computable₂`, and globally maximizes `MQ` via `bruteForce_optimal`),
>    - `OMA.S_mo_84305.MQ_fibre_invariant` (§1.1: full label-permutation invariance of `MQ` depending only on the induced partition fibres),
>    - `OMA.S_mo_84305.MQ_mem_Icc` (Proposition 2(a): `-1 ≤ MQ n E c ∧ MQ n E c ≤ 1`),
>    - `OMA.S_mo_84305.MQ_arc_reversal` (Proposition 2(b): global arc-reversal invariance `MQ n (E.map Prod.swap) c = MQ n E c`),
>    - `OMA.S_mo_84305.twoLoopyK3Bridge` (Corollary 3: exact comparison `17/18 > 19/36` between the 2-cluster split and `{V}` on two loopy $K_3$s joined by a bridge arc; global optimality of `17/18` across all 203 partitions was verified by exhaustive enumeration),
>    - `OMA.S_mo_84305.pathology` (Remark 4: exact comparison `91/144 > 23/40` between `{V}` and the weak-component split on $\overleftrightarrow{K_{10}} \sqcup (10 \to 11)$ via `decide +kernel`).
>    `#print axioms` on all proved theorems reports only `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
> 3. **[StructuralTheorems.lean](lean_project/MO84305/StructuralTheorems.lean)** machine-checks Theorem 1 (conservation, monotone WCC degeneracy, and SCC acyclic-quotient refinement), Directed CPM symmetrization, tournament collapse, Traag's local cohesion-coupling optimality certificate, comparative statics, and the Leicht–Newman net-flux imbalance identity with zero `sorry`s.

## 4. Verification log

* **Lean 4 compilation & axiom audit** (`lean_project/`, `leanprover/lean4:v4.33.1` + Mathlib `v4.33.1`):
  `lake env lean ../statements/mo-84305.lean` (`EXIT=0`, 1 `sorry` on `main`) and `lake env lean MO84305/MainProof.lean` (`EXIT=0`, 0 `sorry`s, 0 warnings, axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$).
* An independent exact-rational Python mirror of the Lean `MQ` definition verifies label invariance, robustness to duplicate and out-of-range arcs, range $[-1,1]$ on 300 random digraphs, and every numerical example in §1.2.
* Exhaustive small-graph checks verify Theorem 1(a–c), Theorem 7(a–b) (including uniqueness, at $\gamma\in\{\gamma_{\min},\gamma_{\max}\}\pm$), the tournament tie,
  Theorem 8, Proposition 9 and Proposition 2(b) on random small digraphs (see also [general_digraph_solver.py](general_digraph_solver.py)).
