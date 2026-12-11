# 树形脉冲神经网络（SNN）两核最优映射：超图割结构、精确动态规划完整证明与通信收益验证

本文档完整给出 `goal.md`（[Left to Solve #84305](https://lefttosolve.com/p/mo-84305) / [MathOverflow #84305](https://mathoverflow.net/questions/84305) 树形两核多播特例）的数学理论完整证明、复杂度分析、穷举交叉验证与 LIF SNN 实验对比报告。

## 一键复现命令

在项目根目录下运行：

```powershell
# 一键运行全部测试（6,688 组小树交叉校验 + 17 项精确有理数/边界回归 + n=400/1500 大树校验 + 树形 LIF SNN 对比实验）
python run_all.py

# 单独运行数学穷举、精确 Fraction 对照与复杂度恒等式校验
python verify_exhaustive.py

# 单独运行树形 LIF SNN 映射与双核跨核包计数实验
python lif_snn_experiment.py
```

## 代码文件结构

- `tree_partition_dp.py`：精确树上前缀自动机动态规划求解器 `solve_tree_dp`（$O(n(1+\min(n,B_0)))$ 算术步与状态空间，内部将浮点数/有理数权重转为精确 `fractions.Fraction` 比较，`eps = 0` 零容差损失，含确定性消歧规则与严格输入校验）、无标志位单色松弛等价 DP `solve_tree_dp_monochromatic` 以及独立 $O(n2^n)$ 精确穷举求解器 `solve_bruteforce`。
- `verify_exhaustive.py`：穷举 $n=1\dots 4$ 的全部 $n^{n-2}$ 棵标号 Prüfer 树（共 $22$ 个有根实例），并结合 $n=5\dots 12$ 的四类极值拓扑（链、星、完全二叉树、毛毛虫树）与随机 Prüfer 树，构成 $209\times 32 = 6,688$ 个测试实例（覆盖不可行边界、零容量、紧平衡、松弛容量与零权/单位权/随机整数权/随机浮点权），以零容差同时对比 Route A、Route B、回溯直接求值、$2^n$ 穷举与独立 `Fraction` 精确有理数预言机；外加 $17$ 项针对 $<10^{-12}$ 微小浮点改进、$10^{16}+1$ 跨尺度精度抵消、$10^{400}$ 大整数与混合 `10**400 + float` 无溢出回退、$n=1500$ 深链无递归栈溢出及非法输入拒绝的回归测试，以及 DFS 前序区间复杂度上界定理与 $n=400$ 规模校验。
- `lif_snn_experiment.py`：离散时间步更新的前馈树形 LIF 脉冲神经网络（未划分参考仿真器 + 显式双核多播路由仿真器），包含 $10$ 神经元可手算例子及 $22$ 神经元 $3$ 层（深度 $2$）多时间尺度网络在 $6$ 组容量与输入分布（`S1`–`S6`）下的完整对比实验。
- `run_all.py`：统一验证入口。

---

## 一、一般有向图强 NP-困难性与树上最优值非凸性

### 定理 1（深度 2 有向无环图上的强 NP-困难性与树上非凸性）

对任意有向图 $G=(V,E)$ 与非负源权重 $r:V\to\mathbb{R}_{\ge 0}$，两核多播通信代价
$$
C(P)=\sum_{v\in V} r_v\,\mathbf{1}\bigl\{\exists u\in\operatorname{children}(v),\ P(u)\ne P(v)\bigr\}
$$
等价于出星超图 $\mathcal{H}=(V,\{e_v\}_{v\in V}, r)$（其中 $e_v=\{v\}\cup\operatorname{children}(v)$）上的对称次模超图割函数：
1. **无容量约束固定源汇极小割**：当无核容量约束（仅固定源点 $P(s)=0$、汇点 $P(t)=1$）时，$C(P)$ 的最小化可由 Lawler 超图流网络（为每个 $e_v$ 引入入点 $v_{\mathrm{in}}$、出点 $v_{\mathrm{out}}$，连有向边 $v_{\mathrm{in}}\to v_{\mathrm{out}}$ 容量 $r_v$，并对所有 $x\in e_v$ 连 $x\to v_{\mathrm{in}}$ 与 $v_{\mathrm{out}}\to x$ 容量 $+\infty$）上的 $s$-$t$ 最大流在多项式时间内精确求解。
2. **带容量约束的深度 2 DAG 强 NP-困难性**：一旦引入核容量约束 $(B_0,B_1)$，即便限制在深度为 $2$、权重按一元编码给出的有向无环图（DAG）上，判定是否存在合法映射使 $C(P)\le \tau$ 也是**强 NP-完全**的。
3. **树上容量最优值函数的非凸性**：即便在 $7$ 节点有向根树上，$g(k):=\min_{|P^{-1}(0)|=k} C(P)$ 关于 $k$ 也非凸，故无法通过无容量次模拉格朗日松弛 $\min_P \bigl(C(P)+\lambda |P^{-1}(0)|\bigr)$ 恢复全体容量下的最优解。

#### 证明

- **(2) 从最小平衡二分（Minimum Bisection）归约**：设无向图 $G_0=(V_0,E_0)$ 满足 $|V_0|=2m$、$|E_0|=M$，判定是否存在 $V_0=S\sqcup \bar S$（$|S|=|\bar S|=m$）使割边数 $|E_0(S,\bar S)|\le \tau$（不妨设 $\tau\le M$）是强 NP-完全问题。令簇大小 $L:=2M+1$，构造深度为 $2$ 的 DAG $D$：
  - 对每个 $u\in V_0$，创建中心节点 $u$（权重 $r_u=M+1$）及其 $L-1$ 个专属叶子节点 $u^{(1)},\dots,u^{(L-1)}$（权重 $0$），连边 $u\to u^{(j)}$，记簇 $C_u=\{u,u^{(1)},\dots,u^{(L-1)}\}$（$|C_u|=L$）；
  - 对每条无向边 $e=\{u,v\}\in E_0$，创建源节点 $x_e$（权重 $r_{x_e}=1$），连两条有向边 $x_e\to u$ 与 $x_e\to v$；
  - 令两核容量为 $B_0=B_1=mL+M$。构造规模 $|V(D)|=2m(2M+1)+M$ 与最大权重 $M+1$ 均为 $|V_0|+|E_0|$ 的多项式。
  - *充分性*：若 $V_0=S\sqcup\bar S$（$|S|=|\bar S|=m$）满足 $|E_0(S,\bar S)|\le\tau$，将 $u\in S$ 的整簇 $C_u$ 置入核 $0$，$u\in\bar S$ 的整簇 $C_u$ 置入核 $1$；将两端同在 $S$（或 $\bar S$）内的 $x_e$ 置入核 $0$（或核 $1$），跨割的 $x_e$ 置入核 $0$。此时核 $0$ 节点数为 $mL+|E_0(S)|+|E_0(S,\bar S)|\le mL+M=B_0$，核 $1$ 节点数为 $mL+|E_0(\bar S)|\le mL+M=B_1$；所有 $C_u$ 单色不计费，仅跨割的 $x_e$ 计费 $1$，故 $C(P)=|E_0(S,\bar S)|\le\tau$。
  - *必要性*：若合法映射 $P$ 满足 $C(P)\le\tau\le M$，则任何簇 $C_u$ 必单色（否则某个 $P(u^{(j)})\ne P(u)$ 将触发 $r_u=M+1>M$ 的代价）。设单色位于核 $0$ 的簇集合为 $S=\{u\in V_0:P(u)=0\}$，记 $a=|S|$，$b=2m-a=|\bar S|$。由于核 $0$ 至少包含这 $a$ 个簇的全部 $aL$ 个节点，有
    $$
    aL \le |P^{-1}(0)| \le B_0 = mL + M \implies (a-m)(2M+1)\le M \implies a-m \le \frac{M}{2M+1} < \frac{1}{2},
    $$
    故整数 $a\le m$；同理 $b\le m$，结合 $a+b=2m$ 必有 $a=b=m$。对任意跨割边 $e=\{u,v\}\in E_0(S,\bar S)$，因 $\{P(u),P(v)\}=\{0,1\}$，无论 $P(x_e)\in\{0,1\}$ 取何值，$x_e$ 必有至少一个子节点位于异核而贡献 $r_{x_e}=1$，从而 $|E_0(S,\bar S)|\le C(P)\le\tau$。
- **(3) 树上非凸反例**：取 $7$ 节点根树，根 $0$（$r_0=1$）连接两个中心 $1,2$（$r_1=r_2=10$），其中 $1\to\{3,4\}$、$2\to\{5,6\}$（叶子权重均为 $0$）。直接枚举得：
  - $k=0$：$P^{-1}(0)=\emptyset$，$g(0)=0$；
  - $k=1$：取 $P^{-1}(0)=\{0\}$ 仅切开根 $0$，得 $g(1)=1$；
  - $k=2$：遍历全部 $\binom{7}{2}=21$ 种双节点核 $0$ 选法 $S=P^{-1}(0)$：(i) 若 $0\in S$，另一节点无论取中心或叶子均同时切开 $0$ 与一个中心（代价 $11$）；(ii) 若 $0\notin S$ 且 $S$ 含至少一个中心（$\{1,2\}$ 或“一中心 + 一叶”），因 $P(0)=1$ 必切开 $0$，且被选中心的两个叶子至少有一个留在核 $1$ 故至少切开一个中心（代价 $11$ 或 $21$）；(iii) 若 $S\subseteq\{3,4,5,6\}$ 全取叶子（此时 $P(0)=P(1)=P(2)=1$ 不切开根 $0$），取**不同**中心下的两叶（如 $\{3,5\}$）会同时切开中心 $1,2$（代价 $20$），唯独取**同一**中心下的两叶（$\{3,4\}$ 或 $\{5,6\}$）仅切开单个中心（代价 $10$）。故 $g(2)=10$；
  - $k=3$：取整棵子树 $P^{-1}(0)=\{1,3,4\}$ 仅切开根 $0$，得 $g(3)=1$。
  于是 $g(2)=10 > 1 = \frac{1}{2}\bigl(g(1)+g(3)\bigr)$，$k=2$ 严格位于下凸包上方，任何线性拉格朗日乘子 $\lambda$ 均无法支撑 $k=2$。$\blacksquare$

---

## 二、树上前缀自动机动态规划：完整定义、最优性与单次计费证明

### 1. 状态定义、转移方程、边界条件与回溯

设 $T=(V,E)$ 为以 $\rho\in V$ 为根的 $n$ 节点有向根树（$n\ge 1$），每个节点 $v\in V$ 的有序直接子节点列表为 $\operatorname{children}(v)=(u_1,\dots,u_{d_v})$（叶子满足 $d_v=0$），有限非负权重为 $r_v\ge 0$，整数核容量为 $B_0,B_1\in\mathbb{Z}$。

- **全局可行性充要条件**：映射 $P:V\to\{0,1\}$ 满足 $|P^{-1}(0)|\le B_0$ 且 $|P^{-1}(1)|=n-|P^{-1}(0)|\le B_1$，当且仅当 $B_0\ge 0,\ B_1\ge 0$ 且核 $0$ 节点数 $k=|P^{-1}(0)|$ 落在区间
  $$
  k_{\min} := \max(0,\, n - B_1) \;\le\; k \;\le\; \min(n,\, B_0) =: k_{\max} = K.
  $$
  若 $B_0<0$ 或 $B_1<0$ 或 $k_{\min}>k_{\max}$，直接判定无可行解。以下设可行区间非空（特别地 $0\le K\le n$）。

- **前缀子集与状态语义**：对每个节点 $v\in V$ 及子节点前缀下标 $i\in\{0,1,\dots,d_v\}$，记已合并前缀节点集为
  $$
  V_{v,i} := \{v\} \sqcup \bigsqcup_{j=1}^{i} V(T_{u_j}), \qquad S_{v,i} := |V_{v,i}| = 1 + \sum_{j=1}^{i} s_{u_j} \quad \bigl(s_w := |V(T_w)|\bigr).
  $$
  对 $c\in\{0,1\}$、跨核标志 $f\in\{0,1\}$ 及核 $0$ 计数 $k\in\{0,\dots,\min(S_{v,i},K)\}$，定义局部前缀分配集与**不含源点 $v$ 自身**的内部多播代价：
  $$
  \Omega_{v,i}(c,f,k) := \Bigl\{ P:V_{v,i}\to\{0,1\} \;\Big|\; P(v)=c,\ |P^{-1}(0)|=k,\ \mathbf{1}\bigl\{\exists j\in\{1,\dots,i\},\ P(u_j)\ne c\bigr\}=f \Bigr\},
  $$
  $$
  C_{v,i}^{\circ}(P) := \sum_{w\in V_{v,i}\setminus\{v\}} r_w\,\mathbf{1}\bigl\{\exists z\in\operatorname{children}(w),\ P(z)\ne P(w)\bigr\}.
  $$
  对整棵子树 $V(T_v)=V_{v,d_v}$，定义 $\Omega_v(c,k):=\{P:V(T_v)\to\{0,1\}\mid P(v)=c,\ |P^{-1}(0)|=k\}$ 及完整子树代价
  $$
  C_v(P) := \sum_{w\in V(T_v)} r_w\,\mathbf{1}\bigl\{\exists z\in\operatorname{children}(w),\ P(z)\ne P(w)\bigr\}.
  $$

- **边界条件（$i=0$，$V_{v,0}=\{v\}$，$S_{v,0}=1$）**：
  $$
  \operatorname{pref}[v][0][c][f][k] = \begin{cases}
  0, & (c,f,k)=(0,0,1) \text{ 且 } K\ge 1,\\
  0, & (c,f,k)=(1,0,0),\\
  +\infty, & \text{其余所有状态（约定 } \min\emptyset = +\infty\text{）}.
  \end{cases}
  $$

- **前缀合并转移（$i=1,\dots,d_v$，并入第 $i$ 棵子树 $T_{u_i}$）**：对所有 $c,f\in\{0,1\}$ 及 $0\le k\le \min(S_{v,i},K)$，
  $$
  \operatorname{pref}[v][i][c][f][k] = \min_{\substack{f_{\mathrm{prev}},c_u\in\{0,1\}:\\ \max(f_{\mathrm{prev}},\,\mathbf{1}\{c_u\ne c\}) = f}} \;\min_{\substack{0\le k_1\le \min(S_{v,i-1},K)\\ 0\le k_2\le \min(s_{u_i},K)\\ k_1+k_2 = k}} \Bigl(\operatorname{pref}[v][i-1][c][f_{\mathrm{prev}}][k_1] + \operatorname{dp}[u_i][c_u][k_2]\Bigr),
  $$
  若某状态有限，则同步记录使上式取最小值的最优前驱指针 $\operatorname{ptr}[v][i][c][f][k]=(f_{\mathrm{prev}},c_u,k_1,k_2)$（按代码文档中的固定字典序迭代与严格 `<` 更新消歧）。

- **子树汇总步（唯一计入 $r_v$ 的位置）**：对 $c\in\{0,1\}$ 及 $0\le k\le \min(s_v,K)$，
  $$
  \operatorname{dp}[v][c][k] = \min_{f\in\{0,1\}} \Bigl(\operatorname{pref}[v][d_v][c][f][k] + f\cdot r_v\Bigr),
  $$
  并记录最优标志 $\operatorname{choice\_f}[v][c][k]\in\{0,1\}$（并列时优先选 $f=0$）。

- **根节点择优与自顶向下回溯**：在根节点 $\rho$ 处求
  $$
  C^* = \min_{c\in\{0,1\}}\;\min_{k_{\min}\le k\le k_{\max}} \operatorname{dp}[\rho][c][k],
  $$
  取最优根状态 $(c^*,k^*)$（并列时优先 $c=0$、再优先较大的 $k$）。回溯时将 $(\rho,c^*,k^*)$ 压栈；弹出 $(v,c,k)$ 时置 $P^*(v)=c$、$f\leftarrow \operatorname{choice\_f}[v][c][k]$、$k_{\mathrm{cur}}\leftarrow k$，按 $i=d_v,d_v-1,\dots,1$ 逆序读取 $(f_{\mathrm{prev}},c_{u_i},k_1,k_2)=\operatorname{ptr}[v][i][c][f][k_{\mathrm{cur}}]$，将 $(u_i,c_{u_i},k_2)$ 压栈并更新 $(f,k_{\mathrm{cur}})\leftarrow (f_{\mathrm{prev}},k_1)$，直至 $i=0$ 时到达基态 $(f,k_{\mathrm{cur}})=(0,\mathbf{1}\{c=0\})$。

---

### 定理 2（动态规划完备性、单次计费不变式与精确回溯定理）

按后序遍历计算上述 DP 表，则对每个节点 $v\in V$：
1. 对一切 $i\in\{0,\dots,d_v\}$、$c,f\in\{0,1\}$ 及 $0\le k\le\min(S_{v,i},K)$，恒有 $\operatorname{pref}[v][i][c][f][k] = \min_{P\in\Omega_{v,i}(c,f,k)} C_{v,i}^{\circ}(P)$；
2. 对一切 $c\in\{0,1\}$ 及 $0\le k\le\min(s_v,K)$，恒有 $\operatorname{dp}[v][c][k] = \min_{P\in\Omega_v(c,k)} C_v(P)$；
3. 每个源节点 $v$ 的权重 $r_v$ 在任意候选划分的求值链路上至多在 $v$ 的子树汇总步计入一次（当且仅当 $\exists u\in\operatorname{children}(v), P(u)\ne P(v)$ 时计入 $1\cdot r_v$，否则计入 $0$），绝无漏计或重复计费；
4. 根处最优值 $C^* = \min_{P\text{ 合法}} C(P)$，且回溯输出的映射 $P^*$ 满足核容量约束并精确达到 $C(P^*)=C^*$。

#### 证明

对树 $T$ 做自底向上的结构归纳（即假定 $v$ 的所有子节点 $u_1,\dots,u_{d_v}$ 已满足结论 (2)），并在节点 $v$ 内部对前缀下标 $i=0,1,\dots,d_v$ 做归纳证明结论 (1)：

- **内层归纳基（$i=0$）**：$V_{v,0}=\{v\}$ 上仅有唯一映射 $P(v)=c$，其核 $0$ 节点数为 $\mathbf{1}\{c=0\}$，无已合并子节点故跨核指示量为 $0$，且 $V_{v,0}\setminus\{v\}=\emptyset$ 使空和 $C_{v,0}^{\circ}(P)=0$。当 $c=0$ 且 $K=0$ 时，$\min(S_{v,0},K)=0<1$，任何令 $P(v)=0$ 的局部映射满足 $|P^{-1}(0)|\ge 1>B_0$，不可能扩展为全局合法映射。因此 $i=0$ 的边界表在所有 $0\le k\le\min(1,K)$ 上与 $\min_{P\in\Omega_{v,0}(c,f,k)} C_{v,0}^{\circ}(P)$ 完全一致。

- **内层归纳步（$i-1\to i$）**：设结论 (1) 对 $i-1$ 成立。因为 $T$ 是有向根树（无环且每个非根节点入度为 $1$），前缀集 $V_{v,i-1}$ 与第 $i$ 棵子树 $V(T_{u_i})$ **互不相交**，$V_{v,i}=V_{v,i-1}\sqcup V(T_{u_i})$。对任意映射 $P:V_{v,i}\to\{0,1\}$，令 $P_1:=P|_{V_{v,i-1}}$、$P_2:=P|_{V(T_{u_i})}$，则：
  1. $|P^{-1}(0)| = |P_1^{-1}(0)| + |P_2^{-1}(0)| = k_1 + k_2$。由于 $k_1,k_2\ge 0$，当 $k=k_1+k_2\le\min(S_{v,i},K)\le K$ 时，自动有 $k_1\le\min(S_{v,i-1},K)$ 且 $k_2\le\min(s_{u_i},K)$，故在 $K$ 处截断不会丢弃任何可组合成 $k\le K$ 的子状态对！
  2. $\mathbf{1}\{\exists j\le i,\ P(u_j)\ne P(v)\} = \max\bigl(\mathbf{1}\{\exists j\le i-1,\ P_1(u_j)\ne c\},\ \mathbf{1}\{P_2(u_i)\ne c\}\bigr)$。
  因此限制映射 $P\mapsto(P_1,P_2)$ 给出集合间的**严格双射**：
  $$
  \Omega_{v,i}(c,f,k) \;\xrightarrow{\;\sim\;}\; \bigsqcup_{\substack{f_{\mathrm{prev}},c_u\in\{0,1\}:\\ \max(f_{\mathrm{prev}},\,\mathbf{1}\{c_u\ne c\}) = f}} \;\bigsqcup_{\substack{0\le k_1\le\min(S_{v,i-1},K)\\ 0\le k_2\le\min(s_{u_i},K)\\ k_1+k_2 = k}} \Omega_{v,i-1}(c,f_{\mathrm{prev}},k_1) \times \Omega_{u_i}(c_u,k_2).
  $$
  进一步检查代价可加性：由 $V_{v,i}\setminus\{v\} = (V_{v,i-1}\setminus\{v\}) \sqcup V(T_{u_i})$，对任意 $w\in V_{v,i-1}\setminus\{v\}$，其所有子节点均属于同一棵已合并子树 $\subseteq V_{v,i-1}\setminus\{v\}$；对任意 $w\in V(T_{u_i})$，其所有子节点均属于 $V(T_{u_i})$。故两部分的跨核判定互不依赖，内部代价**精确无重叠相加**：
  $$
  C_{v,i}^{\circ}(P) = C_{v,i-1}^{\circ}(P_1) + C_{u_i}(P_2).
  $$
  在双射两侧同时取最小值并代入归纳假设 $\operatorname{pref}[v][i-1][c][f_{\mathrm{prev}}][k_1]=\min_{\Omega_{v,i-1}} C_{v,i-1}^{\circ}$ 与 $\operatorname{dp}[u_i][c_u][k_2]=\min_{\Omega_{u_i}} C_{u_i}$，即证结论 (1) 对 $i$ 成立。

- **子树汇总步与单次计费不变式（结论 (2) 与 (3)）**：取 $i=d_v$，有 $V_{v,d_v}=V(T_v)$，且按最终跨核标志做不交分解 $\Omega_v(c,k)=\Omega_{v,d_v}(c,0,k)\sqcup\Omega_{v,d_v}(c,1,k)$。对任意 $P\in\Omega_{v,d_v}(c,f,k)$，由定义有 $\mathbf{1}\{\exists u\in\operatorname{children}(v),\ P(u)\ne P(v)\}=f$，因此
  $$
  C_v(P) = C_{v,d_v}^{\circ}(P) + r_v\,\mathbf{1}\bigl\{\exists u\in\operatorname{children}(v),\ P(u)\ne P(v)\bigr\} = C_{v,d_v}^{\circ}(P) + f\cdot r_v.
  $$
  先对每个固定的 $f\in\{0,1\}$ 在 $\Omega_{v,d_v}(c,f,k)$ 上取最小，再对 $f\in\{0,1\}$ 取最小，即得 $\operatorname{dp}[v][c][k]=\min_{P\in\Omega_v(c,k)} C_v(P)$。由于 $C_{v,d_v}^{\circ}(P)$ 显式排除了 $v$，而 $v$ 在整棵树中仅作为自身子树 $T_v$ 的根汇总一次（其祖先合并 $T_v$ 时只累加已定值的 $\operatorname{dp}$ 而不重新考察 $v$ 的边），每个节点 $v$ 的权重 $r_v$ 恰在该唯一汇总步按指示量 $f\in\{0,1\}$ 计入至多一次。

- **全局最优性、回溯正确性与精确算术（结论 (4)）**：全局合法映射集合恰为 $\bigsqcup_{c\in\{0,1\}}\bigsqcup_{k=k_{\min}}^{k_{\max}}\Omega_\rho(c,k)$（此处所有合法映射均满足 $|P^{-1}(0)|=k\le k_{\max}=K$，故无任何合法划分被容量上界 $K$ 剪除），结合 $C_\rho(P)=C(P)$ 即知 $C^*=\min_{P\text{ 合法}} C(P)$。对回溯过程自顶向下归纳：每当栈弹出有限状态 $(v,c,k)$ 时，记 $f=\operatorname{choice\_f}[v][c][k]$，由指针记录规则知逆序解出的各子状态 $(u_i,c_{u_i},k^{(i)})$ 均有限，满足 $\sum_{i=1}^{d_v} k^{(i)} + \mathbf{1}\{c=0\} = k$、$\max_{1\le i\le d_v}\mathbf{1}\{c_{u_i}\ne c\}=f$ 且 $\operatorname{dp}[v][c][k] = f\cdot r_v + \sum_{i=1}^{d_v}\operatorname{dp}[u_i][c_{u_i}][k^{(i)}]$；展开到底即得 $|(P^*)^{-1}(0)|=k^*\in[k_{\min},k_{\max}]$（从而 $|(P^*)^{-1}(0)|\le B_0$ 且 $|(P^*)^{-1}(1)|=n-k^*\le B_1$）以及 $C(P^*)=\operatorname{dp}[\rho][c^*][k^*]=C^*$。最后，`tree_partition_dp.py` 将所有有限 `float`/`Fraction` 权重转为精确有理数 `fractions.Fraction`（整数权重保持任意精度 `int`）并以零容差严格不等号 `<` 更新，故代码实现与上述实数域精确递推完全等价。（附注：当 $r_v\ge 0$ 且 $d_v\ge 1$ 时，Route B 的全单色表 $M_v[c][k]=\operatorname{pref}[v][d_v][c][0][k]$，无约束表 $A_v[c][k]=\min_{f\in\{0,1\}}\operatorname{pref}[v][d_v][c][f][k]$，因 $r_v\ge 0$ 恒有 $\min(M_v,\,M_v+r_v)=M_v$，故 $\min(M_v[c][k],\,A_v[c][k]+r_v)=\min(\operatorname{pref}[0],\,\operatorname{pref}[1]+r_v)=\operatorname{dp}[v][c][k]$。）$\blacksquare$

---

## 三、前序区间双射与精确时间/空间复杂度证明

### 定理 3（DFS 前序区间注入与 $O\bigl(n(1+\min(n,B_0))\bigr)$ 时间/空间复杂度）

设 $K=\min(n,B_0)\in\{0,1,\dots,n\}$。树上前缀自动机 DP 所有边合并步的内层 $(k_1,k_2)$ 状态对总数满足精确代数上界：
$$
\Sigma(T,K) := \sum_{v\in V}\sum_{i=1}^{d_v} \bigl(\min(S_{v,i-1},K)+1\bigr)\bigl(\min(s_{u_i},K)+1\bigr) \;\le\; \begin{cases}
n - 1, & K = 0,\\[4pt]
3\min\!\left(\dbinom{n}{2},\,(2K-1)n\right) + (n - 1), & K \ge 1.
\end{cases}
$$
因此算法的总算术运算次数（时间复杂度）与总存储状态数（空间复杂度）均为
$$
O\bigl(n(1+\min(n,B_0))\bigr) \subseteq O(n^2).
$$

#### 证明

1. **$K=0$ 边界情形**：当 $K=0$ 时，每一项 $\min(S_{v,i-1},0)=\min(s_{u_i},0)=0$，树共有 $\sum_{v\in V} d_v = n-1$ 条有向边，故 $\Sigma(T,0)=\sum_{v,i} 1\cdot 1 = n-1$。

2. **$K\ge 1$ 时的二次核心和分解**：记 $a_{v,i}:=\min(S_{v,i-1},K)\ge 1$、$b_{v,i}:=\min(s_{u_i},K)\ge 1$，并令二次项之和为
   $$
   Q(T,K) := \sum_{v\in V}\sum_{i=1}^{d_v} a_{v,i}\,b_{v,i}.
   $$
   因 $a_{v,i},b_{v,i}\ge 1$，恒有 $a_{v,i}\le a_{v,i}b_{v,i}$ 且 $b_{v,i}\le a_{v,i}b_{v,i}$，展开乘积 $(a_{v,i}+1)(b_{v,i}+1)=a_{v,i}b_{v,i}+a_{v,i}+b_{v,i}+1$ 并对全树 $n-1$ 个合并步求和，立即得到
   $$
   \Sigma(T,K) \le 3\,Q(T,K) + (n-1).
   $$
   下面从两个角度紧致控制 $Q(T,K)$：

   - **上界 A（最近公共祖先 LCA 无序对双射：$Q(T,K)\le Q(T,n)=\binom{n}{2}$）**：
     对任意二元无序点对 $\{x,y\}\in\binom{V}{2}$，设其在根树 $T$ 中的唯一最近公共祖先为 $v=\operatorname{lca}(x,y)$。分两种互斥情形：
     - 若 $\{x,y\}$ 中有一点等于 $v$（不妨设 $x=v$），则另一点 $y\in V(T_v)\setminus\{v\}$ 必落入 $v$ 的某棵唯一直接子树 $V(T_{u_i})$（$1\le i\le d_v$），此时 $x\in\{v\}\subseteq V_{v,i-1}$ 且 $y\in V(T_{u_i})$；
     - 若 $x\ne v$ 且 $y\ne v$，因 $v=\operatorname{lca}(x,y)$，$x,y$ 必落入 $v$ 的两棵不同直接子树，不妨设 $x\in V(T_{u_j})$、$y\in V(T_{u_i})$ 且 $1\le j<i\le d_v$，此时亦有 $x\in V_{v,i-1}$ 且 $y\in V(T_{u_i})$。
     反之，在任意合并步 $(v,i)$ 处，任取 $(x,y)\in V_{v,i-1}\times V(T_{u_i})$，必有 $x\ne y$ 且 $\operatorname{lca}(x,y)=v$，且下标 $i$ 由不含 $v$（或后序较大）的那一侧子树唯一确定。故集合族 $\bigl\{V_{v,i-1}\times V(T_{u_i})\bigr\}_{v\in V,\,1\le i\le d_v}$ 与全集无序对 $\binom{V}{2}$ 构成**精确双射划分**，从而
     $$
     Q(T,K) \le Q(T,n) = \sum_{v\in V}\sum_{i=1}^{d_v} S_{v,i-1}\,s_{u_i} = \binom{n}{2}.
     $$

   - **上界 B（DFS 前序相邻区间注入：$Q(T,K)\le (2K-1)n$）**：
     按先访问根节点 $v$、再依次递归访问 $T_{u_1},\dots,T_{u_{d_v}}$ 的顺序对 $T$ 做深度优先前序编号 $\pi:V\xrightarrow{\sim}\{0,1,\dots,n-1\}$。由前序遍历的连续子树性质，在每个合并步 $(v,i)$ 处：
     - 已合并前缀 $\pi(V_{v,i-1}) = [l_{v,i},\, m_{v,i}-1]$ 是长度为 $S_{v,i-1}$ 的连续整数区间；
     - 当前子树 $\pi(V(T_{u_i})) = [m_{v,i},\, r_{v,i}-1]$ 是紧邻其右侧、长度为 $s_{u_i}$ 的连续整数区间（共享分割点 $m_{v,i}$）。
     在左侧区间尾部截取最后 $a_{v,i}=\min(S_{v,i-1},K)$ 个位置 $I_{v,i}^- := [m_{v,i}-a_{v,i},\, m_{v,i}-1]\subseteq \pi(V_{v,i-1})$，在右侧区间头部截取最前 $b_{v,i}=\min(s_{u_i},K)$ 个位置 $I_{v,i}^+ := [m_{v,i},\, m_{v,i}+b_{v,i}-1]\subseteq \pi(V(T_{u_i}))$，则 $|I_{v,i}^-\times I_{v,i}^+|=a_{v,i}b_{v,i}$。
     - **互不相交性**：因 $I_{v,i}^-\times I_{v,i}^+ \subseteq \pi(V_{v,i-1})\times \pi(V(T_{u_i}))$，由上界 A 的 LCA 双射性质，不同合并步 $(v,i)\ne (v',i')$ 对应的笛卡尔积 $I_{v,i}^-\times I_{v,i}^+$ 在 $\{0,\dots,n-1\}^2$ 中**两两互不相交**！
     - **带状距离约束**：对任意 $(p,q)\in I_{v,i}^-\times I_{v,i}^+$，有 $m_{v,i}-K \le p \le m_{v,i}-1 < m_{v,i} \le q \le m_{v,i}+K-1$，故距离满足
       $$
       1 \;\le\; q - p \;\le\; (m_{v,i}+K-1) - (m_{v,i}-K) = 2K - 1.
       $$
     在 $\{0,1,\dots,n-1\}^2$ 中满足 $1\le q-p\le 2K-1$ 的有序整数对总数至多为 $\sum_{\delta=1}^{\min(2K-1,\,n-1)} (n-\delta) < (2K-1)n$。由不交性求和立得 $Q(T,K)\le (2K-1)n$。

   结合上界 A 与上界 B 即得 $Q(T,K)\le \min\!\bigl(\binom{n}{2},\,(2K-1)n\bigr)$，代入 $\Sigma(T,K)\le 3Q(T,K)+(n-1)$ 得证核心不等式。

3. **总时间与空间复杂度**：
   - *时间*：每个合并步遍历 $2\times 2\times 2=8$ 组 $(c,f_{\mathrm{prev}},c_u)$，内层循环步数为 $8\,\Sigma(T,K)=O(n(1+K))$；子树汇总步总开销为 $\sum_{v\in V} 2(\min(s_v,K)+1)\le 2n(K+1)=O(n(1+K))$；树合法性检验、迭代 DFS 与自顶向下回溯均为 $O(n)$。故总**算术运算次数**为 $O\bigl(n(1+\min(n,B_0))\bigr)\subseteq O(n^2)$（对时间范围 $T$ 内的整数脉冲计数权重，单次算术为机器字 $O(1)$；对任意精度大整数或 `Fraction` 权重，位复杂度另乘操作数位长因子）。
   - *空间*：全局 `dp` 与 `dp_choice_f` 表共存储 $\sum_{v\in V} 4(\min(s_v,K)+1)\le 4n(K+1)$ 个状态；回溯指针表 `back_ptr` 在全树恰有 $n-1$ 个子节点合并步 $(v,i)$，每步存储 $4(\min(S_{v,i},K)+1)\le 4(K+1)$ 个四元组指针，总计不超过 $4(n-1)(K+1)$；滚动前缀表 `pref_curr`/`pref_next` 峰值仅 $O(1+K)$。故总空间复杂度精确为 $O\bigl(n(1+\min(n,B_0))\bigr)\subseteq O(n^2)$。$\blacksquare$

---

## 四、硬复位 LIF 次谐波发放率上界与连续饱和反超判据

### 定理 4（次谐波普遍上界与两连发饱和反超充要条件）

在 $1$ 时间步因果突触传递与硬复位（发放后 $V_u^+[t]=0$，初始静息 $V_u^+[-1]=0$）的纯根驱动 LIF 树中，设根 $0$ 的直接子节点 $u\in\operatorname{children}(0)$ 具有泄漏因子 $\beta_u\in[0,1]$、阈值 $\theta_u>0$ 及亚阈值突触权重 $0\le W_{0,u}<\theta_u$。在任意有限仿真时域 $t\in\{0,1,\dots,T-1\}$（$T\ge 1$）上记 $r_v=\sum_{t=0}^{T-1} s_v[t]$：

1. **普遍次谐波上界（任意输入轨迹均成立）**：对**任意**根脉冲序列 $(s_0[0],\dots,s_0[T-1])\in\{0,1\}^T$，恒有
   $$
   r_u \;\le\; \left\lfloor \frac{r_0 - s_0[T-1]}{2} \right\rfloor \;\le\; \left\lfloor \frac{r_0}{2} \right\rfloor.
   $$
   因此，若加权映射 $P_{\mathrm{opt}}$ 仅在 $m\le 2$ 个此类亚阈值子节点处产生跨核割（无其他跨核源）而等权基线 $P_{\mathrm{unif}}$ 切开根节点 $0$（代价 $\ge r_0$），则在**任意**独立验证输入分布下恒有 $C(P_{\mathrm{opt}})\le m\lfloor r_0/2\rfloor \le r_0 \le C(P_{\mathrm{unif}})$，绝不会发生包数劣于基线的反超。

2. **两连发触发条件下连续饱和的精确下界与 $\ge 3$ 支路反超判据**：若突触权重进一步满足**两连发触发充分必要条件**
   $$
   \frac{\theta_u}{1 + \beta_u} \;\le\; W_{0,u} \;<\; \theta_u \qquad (\beta_u\in(0,1]),
   $$
   且根 $0$ 在静息初态下于 $t=0,1,\dots,L-1$ 连续发放 $L$ 次脉冲，后接至少 $1$ 个排空时间步（$L\le T-1$，使第 $L$ 发根脉冲在 $t=L\le T-1$ 送达 $u$，此时 $r_0=L$），则 $u$ 精确达到次谐波上界：
   $$
   r_u = \left\lfloor \frac{L}{2} \right\rfloor = \left\lfloor \frac{r_0}{2} \right\rfloor.
   $$
   此时若 $P_{\mathrm{opt}}$ 切开 $m\ge 3$ 条此类两连发突发检测支路（$C(P_{\mathrm{opt}})=m\lfloor L/2\rfloor$）而 $P_{\mathrm{unif}}$ 仅切开根 $0$（$C(P_{\mathrm{unif}})=L$），则对一切 $L\ge 4$（以及 $L=2$；当 $m\ge 4$ 时对一切 $L\ge 2$）必有严格反超 $C(P_{\mathrm{opt}}) > C(P_{\mathrm{unif}})$。反之，若 $W_{0,u} < \frac{\theta_u}{1+\beta_u}$（需 $\ge 3$ 连发才触发，如 $\beta_u=0.5,\theta_u=1,W_{0,u}=0.6<\frac{2}{3}$ 时饱和发放率为 $\lfloor L/3\rfloor$），则 $3\lfloor L/3\rfloor \le L$，仅凭上界 $r_u\le\lfloor r_0/2\rfloor$ 并不会在 $m=3$ 时导致反超。

#### 证明

1. **普遍上界证明**：若 $r_u=0$ 显然成立。设 $u$ 在 $\{0,\dots,T-1\}$ 内的全部发放时刻依次为 $0<t_1<t_2<\dots<t_{r_u}\le T-1$，约定 $t_0:=0$。由硬复位规则，在时刻 $t_{q-1}$ 结束时（对 $q=1$ 为初始时刻 $t=-1$ 结束时，且 $t=0$ 时 $I_{\mathrm{syn}}[u][0]=0$ 故 $V_u^+[0]=0$）膜电位已归零。考察区间 $\tau\in[t_{q-1},\, t_q-1]\subseteq [0,\,T-2]$ 内的根脉冲数 $N_q := \sum_{\tau=t_{q-1}}^{t_q-1} s_0[\tau]$（对应送达时刻 $t=\tau+1\in[t_{q-1}+1,\,t_q]$）：
   - 若 $N_q=0$，则 $[t_{q-1}+1,\,t_q]$ 内无突触输入，$V_u^-[t_q]=0<\theta_u$，矛盾；
   - 若 $N_q=1$，设唯一根脉冲在 $\tau^*$，则 $V_u^-[\tau^*+1]=W_{0,u}<\theta_u$，此后无后续输入且 $\beta_u\in[0,1]$，故 $V_u^-[t_q]=\beta_u^{t_q-(\tau^*+1)}W_{0,u}\le W_{0,u}<\theta_u$，亦无法在 $t_q$ 发放，矛盾！
   故每个区间必有 $N_q\ge 2$。因各区间 $[t_{q-1},\,t_q-1]$（$q=1,\dots,r_u$）在 $[0,\,T-2]$ 内两两互不相交，求和即得
   $$
   2r_u \;\le\; \sum_{q=1}^{r_u} N_q \;\le\; \sum_{\tau=0}^{T-2} s_0[\tau] = r_0 - s_0[T-1] \;\le\; r_0 \implies r_u \le \left\lfloor \frac{r_0 - s_0[T-1]}{2} \right\rfloor \le \left\lfloor \frac{r_0}{2} \right\rfloor.
   $$

2. **两连发饱和精确计数与反超判据证明**：当 $\frac{\theta_u}{1+\beta_u}\le W_{0,u}<\theta_u$ 且 $s_0[t]=\mathbf{1}\{0\le t\le L-1\}$（$L\le T-1$）时，$u$ 在 $t=1,2,\dots,L$ 连续收到幅度 $W_{0,u}$ 的突触电流（$t=0$ 及 $t>L$ 无输入）：
   - $t=1$（第 $1$ 发到达）：$V_u^-[1]=W_{0,u}<\theta_u$，不发放，$V_u^+[1]=W_{0,u}$；
   - $t=2$（第 $2$ 发到达）：$V_u^-[2]=\beta_u W_{0,u}+W_{0,u}=(1+\beta_u)W_{0,u}\ge\theta_u$，触发第 $1$ 次发放并硬复位 $V_u^+[2]=0$；
   - 由归纳知 $u$ 以周期 $2$ 循环，恰在每个偶数到达时刻 $t=2,4,\dots,2\lfloor L/2\rfloor$ 发放并归零（若 $L$ 为奇数，第 $L$ 发使 $V_u^+[L]=W_{0,u}<\theta_u$，随后 $t>L$ 纯衰减永不越过阈值），故精确有 $r_u=\lfloor L/2\rfloor$。
   写 $L = 2q + \varepsilon$（其中 $q = \lfloor L/2\rfloor$，$\varepsilon = L\bmod 2\in\{0,1\}$），则当 $m=3$ 时，$3\lfloor L/2\rfloor - L = 3q - (2q + \varepsilon) = q - \varepsilon = \lfloor L/2\rfloor - (L\bmod 2)$（对偶数 $L\ge 2$ 为 $L/2\ge 1$，对奇数 $L\ge 5$ 为 $(L-3)/2\ge 1$，仅在 $L\in\{1,3\}$ 时分别为 $-1,0\le 0$；当 $m\ge 4$ 时 $m\lfloor L/2\rfloor - L = (m-2)q - \varepsilon \ge 2q - 1 \ge 1$ 对一切 $L\ge 2$ 成立）。在实验 `S6` 中，$\beta_u=0.5,\ \theta_u=1.0,\ W_{0,u}=0.75\ge \frac{1}{1+0.5}=\frac{2}{3}$，$L=77\le T-1=79$，故每条突发支路精确发放 $\lfloor 77/2\rfloor=38$ 次，三条支路合计 $3\times 38=114 > 77$（净超 $38 - 1 = 37$ 包），完整解释了分布漂移下的反超机制。$\blacksquare$

---

## 五、穷举交叉验证与树形 LIF SNN 对比实验结果

### 1. 数学穷举与精确有理数校验汇总（`verify_exhaustive.py`）

运行 `python verify_exhaustive.py` 的实测输出：

- **穷举与随机交叉校验规模**：$6,688$ 组小树实例（其中可行 $5,016$ 组、不可行 $1,672$ 组，$n\le 12$），Route A（`solve_tree_dp`）、Route B（`solve_tree_dp_monochromatic`）、回溯直接评估（`compute_partition_cost`）、$2^n$ 穷举（`solve_bruteforce`）与独立 `Fraction` 精确预言机达成 **零容差（`tol = 0`）100% 一致（0 误差）**。
- **专项精确性与输入校验回归**：$17$ 项专项测试全部通过，包括极小微差反例 `r = [0.0, 5e-13, 0.0], (B0,B1)=(2,1)`（精确选中零代价映射 `(1, 0, 0)`）、$10^{16}+2$ 对抗 $10^{16}+1+1+1=10^{16}+3$ 跨尺度浮点舍入陷阱、$10^{400}$ 超大整数与混合 `10**400 + float` 无溢出精确 `int`/`Fraction` 回退、`Fraction(1,3)` vs `Fraction(1,7)`、$n=1500$ 深链无栈溢出，以及对 `bool`/`NaN`/`±inf`/负权重/非整数容量的严格 `ValueError` 拦截。
- **大树与复杂度上界校验**：在全部测试树及 $n=400$ 随机 Prüfer 树（$B_0=B_1=200$，`dp_merge_ops = 466,320`，耗时约 $52\text{ ms}$）上，定理 3 的 LCA 恒等式与前序区间上界 100% 成立。

### 2. 树形 LIF SNN 双核映射对比表（`lif_snn_experiment.py`）

> **实验口径声明**：所有输入刺激均为代码中显式定义的**确定性合成脉冲序列（Synthetic Inputs）**；跨核通信统计为**软件事件计数（Software Event Count）**，结论严格限于跨核多播数据包通信量（硬件传输延迟与物理能耗需在实际神经形态芯片上测量）。按照 `goal.md` 完成条件，**仅在实际验证包数严格下降的设置（`S1`–`S4`）中报告通信收益**；无下降的 `S5` 与反超的 `S6` 完整保留并给出拓扑/分布成因。

| 设置编号 | 网络 ($n$) | 容量 $(B_0,B_1)$ | 逐神经元逐时间步脉冲一致性 | 标定输入代价（基线 / 加权） | 独立验证跨核包数（等权基线） | 独立验证跨核包数（加权最优） | 验证包数差值（基线 $-$ 加权） | 是否报告通信收益 |
|---|---:|---:|:---:|:---:|---:|---:|---:|:---|
| `S1-HandCalc-Tight` | `HandCalc-10` ($10$) | $(3, 7)$ | **EXACT**（完全一致） | `5 / 2` | $15$ | $4$ | $+11$ | **是**（下降 $73.3\%$） |
| `S2-Hier22-Asym5x17` | `Hier-22` ($22$) | $(5, 17)$ | **EXACT**（完全一致） | `23 / 8` | $31$ | $10$ | $+21$ | **是**（下降 $67.7\%$） |
| `S3-Hier22-Asym7x15` | `Hier-22` ($22$) | $(7, 15)$ | **EXACT**（完全一致） | `23 / 12` | $31$ | $15$ | $+16$ | **是**（下降 $51.6\%$） |
| `S4-Hier22-Slack8x17` | `Hier-22` ($22$) | $(8, 17)$ | **EXACT**（完全一致） | `23 / 8` | $31$ | $10$ | $+21$ | **是**（下降 $67.7\%$） |
| `S5-Hier22-TopoRes11x11` | `Hier-22` ($22$) | $(11, 11)$ | **EXACT**（完全一致） | `23 / 23` | $31$ | $31$ | $0$ | **否**（保留：拓扑共振平局） |
| `S6-Hier22-OODShift7x15` | `Hier-22` ($22$) | $(7, 15)$ | **EXACT**（完全一致） | `23 / 12` | $77$ | $114$ | $-37$ | **否**（保留：饱和分布漂移反超） |

#### 关键实验现象与理论对应说明

1. **可手算模型 `S1`（$n=10,\ B_0=3,\ B_1=7$）**：标定轨迹（$T=12$）上 $r^{\mathrm{cal}}=(5,5,1,1,4,4,4,1,1,1)$。等权基线将 `{0, 3, 9}` 置入核 $0$，切开高频根 $0$（标定代价 $5$，独立验证 $T=40$ 上产生 $15$ 个跨核包）；加权最优映射将三个突发支路叶子 `{7, 8, 9}` 置入核 $0$，仅切开低频两连发门控节点 `{2, 3}`（标定代价 $1+1=2$，独立验证包数降至 $2+2=4$，净省 $11$ 包）。由定理 4(1)，因仅切开 $m=2$ 条亚阈值支路，该映射在**任意**验证输入下恒不劣于切开根节点的基线。
2. **松弛容量收益 `S4`（$B_0=8,\ B_1=17$）**：虽然 $B_0=8$ 允许在核 $0$ 放置最多 $8$ 个节点，DP 自动利用核 $1$ 的余量选取 $k^*=5\in[5,8]$（仅移出两条突发支路的 $3+2=5$ 个叶子，只切 `{3, 4}`），避免了紧容量 `S3`（$k=7$ 必须切 `{3, 4, 5}` 三条支路）的第 $3$ 处割点，独立验证包数从 $15$ 进一步降至 $10$。
3. **保留零收益设置 `S5`（$B_0=11,\ B_1=11$ 拓扑共振）**：在 `Hier-22` 中，高频中继子树 $|T_1|+|T_2|=9+2=11=B_0$，恰好允许在根节点 $0$ 处仅做**单一源割**即令全部 $5$ 棵功能子树各自保持单色；而若不切根 $0$，要凑满核 $0$ 的 $11$ 个节点（全部突发叶子仅 $7$ 个）就必须额外切入高频中继中心 $1$（$r_1\approx r_0$）。因此等权基线与加权最优收敛到同一单根割结构（验证包数同为 $31$，无下降，不报告收益）。
4. **保留反超设置 `S6`（$B_0=7,\ B_1=15$ 分布外连续饱和控制组）**：映射仍在稀疏脉冲标定集 `hier_cal_60` 上求解（切开 $m=3$ 个两连发门控 `{3, 4, 5}`，标定代价 $12 < 23$，同分布验证 `S3` 上 $15 < 31$），但验证输入切换为 $t=0\dots 76$ 连续 $L=77$ 步恒定发放的极端饱和流。因 $W_{0,u}=0.75 \ge \frac{\theta_u}{1+\beta_u}=\frac{2}{3}$，由定理 4(2) 每条突发门控达到次谐波上界 $\lfloor 77/2\rfloor=38$，跨核包数变为 $3\times 38=114 > 77$。这精确印证了 `goal.md` 的核心原则：**动态规划的数学最优性严格针对给定权重向量成立，而独立输入上的实际通信收益取决于发放率分布结构是否保持。**
