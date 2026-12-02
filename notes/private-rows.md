# Sampling with private rows or synchronous commitments

## Access, cost and comparator

A job samples one root-to-leaf path. For each fixed input its complete leaf marginal must be exactly the specified law. Costs are nonnegative edge fees paid once per union of output paths. Dependence between jobs and unlimited local computation are allowed. The benchmark knows every law and minimizes expected union cost over all joint distributions. A finite linear program computes it with a variable per leaf tuple, its union cost as objective coefficient, and one marginal constraint per job and leaf. We index each nonroot edge by its child $v$. If $p_i(v)$ denotes job $i$'s subtree probability, its probability of use is at least $\max_i p_i(v)$.

**Batch access.** Root rows are free. All root decisions are irrevocable before any child row is visible. Afterward the scheduler can receive every child row, including those for jobs absent from that child. On the upper-bound algorithm all jobs move together at the root and only the rows at the occupied child are needed. More generally, a scheduler with a fixed radius of descendant-row lookahead must commit the batch at each level after reading the permitted rows. Inserting a free deterministic chain before the hidden row places it just outside any prescribed finite radius. The root commitment still selects which jobs can reach the costly leaves. At depth two, full one-level descendant preview already gives full information. The upper bound and the weighted envelope sampler are in [Section 2 of the paper](../manuscript/sampling.pdf).

**Asynchronous private rows.** A scheduler may choose the order of its jobs adaptively and delay all leaf decisions. It can learn a hidden row after its job commits to either root branch. Learning the row earlier counts as one preview of that job. The lower bound permits free access to all information from already committed jobs, arbitrary memory and correlated decisions. A shared-prefix evaluator that discloses all private rows in one call changes the number and timing of observations. If it is available before root commitments for free, the hard instance is solved exactly by one evaluation. If it becomes available only on the first arrival, that arrival can inform later commitments. The batch lower bound still applies to an implementation requiring simultaneous irrevocable root moves.

A **co-adapted** coupling imposes another condition. Each job must take its prescribed transition even conditional on the entire joint past. The ordinary marginal constraint conditions only on that job's own prefix. Seeing all child kernels in advance does not remove a co-adaptation constraint. A sampler receiving just independent black-box draws also lacks the numeric rows used by the algorithms here. All logarithms below are natural unless a base is displayed.

## A family with an exact full-information optimum

The root chooses a paid branch $A$ with probability $p=s/d$ or a free bypass $B$. Each job $i$ has a support $K_i$ of exactly $s$ out of $d$ leaves under $A$ and is uniform on it after entering. Only those terminal edges have unit cost. A full-information scheduler draws one master label $X$ uniformly from $[d]$. Job $i$ takes $A/X$ if $X\in K_i$ and $B$ otherwise. Each of its allowed paid leaves has unconditional probability $1/d$. A label in $U=\bigcup_iK_i$ must be used with probability at least $1/d$ under *any* coupling, and the master uses it with exactly that probability. Hence $\mathrm{OPT}=|U|/d$. A public collection of jobs covering all labels guarantees $\mathrm{OPT}=1$.

The hidden information controls which jobs should enter $A$ together. They all have explicitly known root law and the computational tree has only one branching vertex below the root. A selected leaf can serve only jobs whose support contains it.

### A six-job instance with exact value

Set $d=4$, $s=2$, and give the six named jobs the six distinct pairs of labels in an unknown order. Against a uniform assignment of those pairs, fix the subset admitted to $A$ by the batch. Conditional on its size $m$, the active supports are a uniform $m$-edge subgraph of $K_4$. Each paid output set covers its edges. The mean minimum vertex-cover sizes are

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mean minimum cover | 0 | 1 | 6/5 | 9/5 | 2 | 2 | 3 |

Each entry is at least $2m/5$. Exact root marginals force $\mathbb E m=3$, giving cost at least $6/5$ for some fixed assignment. For equality, with probability $2/5$ bypass all jobs. Otherwise bypass one uniformly chosen job and admit the other five. The two labels outside the omitted pair cover all active supports. Each active job samples uniformly from its intersection with these two labels. Both paid labels are required by the five active pairs. Every job is admitted with probability $(3/5)(5/6)=1/2$. Symmetry under swapping the labels of its pair gives fair conditional choices for each fixed input. Cost is $(3/5)2=6/5$ against offline cost one.

## Hidden supports and the cost of early inspections

Let a public indexed pool of $M$ supports have hitting number $\tau$. Thus every set meeting every support has at least $\tau$ elements. Each of $N$ additional jobs receives an independent, uniformly random pool index. This input distribution is independent of the sampler's coins. Duplicated supports are allowed. Add public covering jobs if needed. Let $Q$ count the private jobs whose hidden rows were read before their irrevocable root choice, and $C$ count the distinct paid leaves. Then for any positive integer $L$,
$$
\boxed{\quad
\frac{\mathbb E C}{\tau}+\frac{\mathbb E Q}{N}
\ \ge\ p-\frac{L}{N}-M(1-1/M)^L .
\quad}
$$
Expectations in this display average both input and sampler. Some fixed assignment satisfies the same inequality for its two expected costs.

To prove this, defer generating the index of a private job until its first relevant action. For an unpreviewed job irrevocably admitted to $A$, take the next index from one infinite iid uniform tape. Use separate independent randomness for first previews and bypass commitments. This gives the original iid input distribution when named jobs are chosen adaptively, since each previously unknown job has independent uniform type conditionally on the entire transcript. It also implements simultaneous commitments by processing the already chosen decisions in any order. Pre-generating every input index gives the same joint law. The first $L$ entries of the admission tape fail to include all types with probability at most $\delta=M(1-1/M)^L$, by a union bound. This statement concerns the unconditional infinite tape even if the scheduler stops using it early.

Write $J$ for the number of private jobs admitted. If $J>Q+L$ and the tape prefix is complete, the output must meet every support, so $C\ge\tau$. Pathwise, $J/N\le Q/N+L/N+C/\tau+\mathbf1_{\text{incomplete tape}}$. Exact root marginals give $\mathbb E J=Np$ on every fixed input. Taking expectations proves the inequality. The proof uses the marginal probabilities and the requirement that the selected leaves lie in the realized supports. The latter holds almost surely for each input by exactness. It does not impose joint-history conditional fairness.

### An explicit logarithmic gap

Take $d=2k$, $s=k$, $M=\binom{2k}{k}$, and use the pool of every $k$-subset. Its hitting number is $k+1$, since the complement of every set of size at most $k$ contains a full support, while any $k+1$ labels hit every support. Two known complementary support jobs cover all labels. Use $N=Mk^4$ private jobs and $L=2kM$. Since $M\le4^k$,
$$
\frac{\mathbb E C}{k+1}+\frac{\mathbb E Q}{N}
\ \ge\ \frac12-\frac{2}{k^3}-(4/e^2)^k .
$$
With zero previews, the lower bound differs from $(k+1)/2$ by $o(1)$ in absolute cost. To achieve that upper bound on every assignment, send everyone to $A$ on one fair coin and bypass everyone otherwise. In $A$ use each support's earliest label in a shared uniform random permutation. The first $k+1$ positions hit every support. Thus this explicit family's minimax cost is $(k+1)/2-o(1)$, while its offline cost is one. With $r=N+2$ this gives $(1/4-o(1))\log_2 r$. Conversely a scheduler guaranteeing constant expected output cost individually on every assignment needs at least $(1/2-o(1))N$ expected early private-row reads on some fixed assignment. If every such read costs $\lambda$, the relevant combined objective is $C+\lambda Q$ and these two terms can be priced separately.

If a first arrival in $A$ reveals every row at once, an asynchronous scheduler can process jobs as pilots until one enters using fresh independent root coins. Its first paid output is uniform on that pilot's support. After this reveal, use an independent uniform master label for all remaining jobs. Conditional on its role, each job has the required leaf law. There are at most two paid leaves. This explains why the private-read lower bound cannot be applied to that shared evaluator. The input family has offline cost one. The bound by two paid leaves applies even on inputs whose offline cost is smaller.

### The sharp leading term

It suffices to find a pool for which the product $p\tau$ approaches $\ln r$. Use an integer $k$ tending to infinity, $d=k^6$, $s=k^5$, $p=1/k$, and $M=\lceil e^k\rceil$. Draw $M$ independent uniform $s$-subsets of $[d]$ once to construct the pool. Let $t=\lfloor k^2-6k\ln k\rfloor$, positive for all sufficiently large $k$. For any fixed $t$-set $T$, one random support misses it with probability
$$
a=\frac{\binom{d-t}{s}}{\binom{d}{s}}
 =\prod_{j=0}^{t-1}\left(1-\frac{s}{d-j}\right)
 \ge \exp(-t/k-O(1)).
$$
Indeed, $s/(d-j)\le k^{-1}(1+O(k^{-4}))$ and $\ln(1-z)\ge-z-O(z^2)$ uniformly here. The accumulated quadratic error is bounded since $t\le k^2$. Therefore $Ma\ge c k^6$ for an absolute $c>0$ and all sufficiently large $k$. The probability that *any* $t$-set hits the entire pool is at most $d^t(1-a)^M\le\exp(O(k^2\ln k)-c k^6)<1$. Fix a public pool with $\tau>t$. This argument establishes existence of the pools.

Add $k$ public partition jobs of size $s$ so every label is covered on every input. Use $N=Mk^4$ private jobs and $L=2kM$ in the preceding lemma. With no previews,
$$
\mathbb E C\ \ge\ \tau\big(1/k-2/k^3-Me^{-2k}\big)
\ \ge\ k-O(\ln k).
$$
Here expectations also average over the iid assignments of the **fixed** public pool. Some fixed assignment costs at least that much, and the partition jobs ensure its offline cost is one. The total job count satisfies $\ln r=k+O(\ln k)$, so the ratio is $(1-o(1))\ln r$. For intermediate job counts use the largest construction fitting the budget and duplicate known jobs to fill it. Consecutive $\ln r$ values have ratio tending to one. The harmonic upper bound gives the matching asymptotic for the entire common-root depth-two class.

The random pool argument uses a classical hitting-set obstruction. The timing of the root decisions converts its hitting number into a lower bound against an offline **coupling with the same leaf marginals**, which has cost exactly one. Group Steiner tree also involves selecting a subtree that reaches at least one member of each group. Its standard optimization and LP benchmarks impose a coverage condition on a single tree. The present comparator specifies a distinct probability distribution per job, including the probability that a job bypasses a group on a given outcome. [Halperin, Kortsarz, Krauthgamer, Srinivasan and Wang](https://doi.org/10.1137/S0097539704445718)

These constructions use zero fees on the bypass and trunk to isolate terminal work. Assigning unit fees to both root edges adds at most two to the offline and algorithm costs, preserving an order-$\ln r$ separation even with all edges of unit cost. The sharp leading constant proved above is for the stated arbitrary nonnegative weights. In a system charging only nonterminal computations, attach a deterministic computation under each paid label to realize its fee on an evaluated prefix.

## Two jobs on an arbitrary tree

For any two prescribed laws $P,Q$, the offline optimum is exactly $\sum_{v\ne\mathrm{root}} w_v\max(P_v,Q_v)$, where $P_v,Q_v$ are the respective subtree probabilities. This follows from the classical tree Wasserstein formula, since twice the cost of the union equals the two root-to-leaf distances plus the distance between the sampled leaves. It also follows from maximal agreement coupling of prefixes. [Evans and Matsen, Eq. (5)](https://matsen.fredhutch.org/papers/evans2012phylogenetic.pdf) · [Mathey-Prevot and Valette on the Evans–Matsen formula](https://arxiv.org/abs/2110.02115) · [Völlering](https://arxiv.org/abs/1608.01511) · [Ernst, Kendall, Roberts and Rosenthal](https://arxiv.org/abs/1702.03917)

The following finite specialization of the MEXIT recursion of Ernst, Kendall, Roberts and Rosenthal (Theorem 6, proof) needs the two rows at each visited prefix and its two unconditional prefix masses. Rows below that prefix can remain unread. Maintain that both paths visit $v$ with probability $z_v=\min(P_v,Q_v)$. For children $j$ compute $p_j=P_j$, $q_j=Q_j$ from parent masses and rows. Put $z_j=\min(p_j,q_j)$, $a_j=(p_j-q_j)_+$, $b_j=(q_j-p_j)_+$, $a=\sum a_j$, $b=\sum b_j$, $D=\min(a,b)$. If both paths are present, send them together to $j$ with probability $z_j/z_v$. With the remaining probability $D/z_v$, send them to independently chosen children with distributions $a_j/a$ and $b_j/b$, respectively. Their positive supports are disjoint. A lone $P$ path uses $a_j/a$ and a lone $Q$ path uses $b_j/b$. Cases of zero total mass never invoke the corresponding division. Since $z_v=\sum_j z_j+D$ and $D+(P_v-Q_v)_+=a$, the unconditional $P$ flux to child $j$ is $z_j+a_j=p_j$. The same identity with $P,Q$ swapped gives the $Q$ flux. Different paths cannot reconverge in a tree, so the induction maintains joint mass $z_j$ at every child. This proves edge-by-edge optimality for all weights. Even a lone path generally needs access to its absent partner's row at the current vertex.

For example, $P$ always takes $A$ and chooses fairly between its leaves $x,y$. Law $Q$ takes $A/x$ or the bypass with equal probabilities. Unit leaf fees and free root moves give offline cost one by pairing $A/x$ with $A/x$. A co-adapted scheduler must keep $P$'s conditional chance of $y$ at $1/2$ on the joint root history in which $Q$ entered $A$. It therefore pays for both leaves with probability $1/4$ and has expected cost $5/4$. Full numeric information and a causal choice of rows to inspect are compatible with the optimal marginal coupling as long as the extra co-adaptation restriction is absent.


[Depth-three construction](heterogeneous-admissions.md) · [Repeated branching](repeated-branching.md) · [Lean lemmas](../JointSampling/SharedTree.lean) · [Exact finite checks](../checks/tree.py)
