# A squared logarithm from heterogeneous admission probabilities

With common root rows, a weighted depth-two batch has a sharp leading price of $\ln r$. At depth three even a common **fair binary** root can have price $\Omega((\ln r)^2)$. There are two distinct subtrees in which jobs branch again, with complementary orderings of the admission probabilities. The example uses unit terminal fees and all other edges free. Making every edge cost one preserves the order of the lower bound. On the flat-support subclass that generates the example the upper bound is also $O((\ln r)^2)$. Both statements compare exact leaf marginals with the unrestricted full-information optimum. [Depth-two results and access definitions](private-rows.md)

## A depth-two building block with unequal root rows

Let $[d]$ be the paid leaves under $A$, and let $B$ be the free bypass. Job $i$ has a nonempty hidden support $K_i$ of size $s_i$, goes to $A$ with known probability $p_i=s_i/d$, and picks a uniform element of $K_i$ there. The support sizes can vary. Write $a=|\bigcup_iK_i|/d$. A master label uniform on $[d]$ serves exactly those jobs whose sets contain it, so $\mathrm{OPT}=a$ as before.

Draw a single uniform $U$ on $[0,1]$ and admit $i$ if $U<p_i$. After commitment, give each admitted job the earliest of its labels in one independent uniform label permutation. This gives exact marginals for each fixed input. Conditional on $U=u>0$, any active support has size at least $du$, and all supports lie in a universe of size $ad$. Draw repeated iid uniform proposals from that union for the analysis. Their order of first appearance is a uniform permutation. This represents the same output law, including if the implementation only sees active rows. Each unfinished job succeeds per trial with probability at least $u/a$. The harmonic potential calculation gives expected cost at most $aH_r/u$ conditional on $u$. At most $r$ labels can be paid for, and none are needed for $u>a$. Hence
$$
\mathbb E C\le\int_0^a\min(r,aH_r/u)\,du
=aH_r\big(1+\ln(r/H_r)\big).
$$
This holds for every $d$ and every size profile. The bound is for unit paid-leaf fees.

## Different densities force different tails of the same output cost

Fix a large integer $k$. A terminal label is $(u,x)\in\{0,1\}^{k-1}\times[2k]$, so $d=k2^k$. For $1\le j\le k$ a tier-$j$ support specifies a bit prefix $b$ of length $j-1$ and a $k$-subset $S$ of $[2k]$. It contains exactly the labels for which $u$ starts with $b$ and $x\in S$. Each support therefore has density $p_j=2^{-j}$. Its public pool has $M_j=2^{j-1}\binom{2k}{k}\le M=2^{3k}$ types.

The hitting number of this pool is exactly $t_j=(k+1)2^{j-1}$. In each bit-prefix block the chosen labels must have at least $k+1$ distinct second coordinates, or their complement contains a full $k$-set. Conversely $k+1$ distinct coordinates in each disjoint block suffice. This yields explicit pools at every scale on the same paid-label universe.

Each tier has $N=M 2^k k^3$ independent private jobs assigned a uniform pool index at that tier. Add two public complementary half-support jobs so the offline optimum is one. An unpreviewed job commits to $A$ before its own support is disclosed. The argument allows adaptive ordering and full information on all previously committed jobs. Alternatively, the batch may receive all rows once it has committed the entire relevant level.

Let $C$ be the *total* number of paid leaves over all tiers. Let $J_j$ be the number of admitted tier-$j$ jobs. For $L=4kM$, the first $L$ entries of an independent admission tape for that tier contain every type except on an event of probability at most $\delta=M e^{-4k}$, by the coupon argument. If $J_j\ge L$ and this tape is complete, the output meets every pool member and $C\ge t_j$. Since $0\le J_j\le N$ and $\mathbb E J_j/N=p_j$,
$$
\Pr(C\ge t_j)\ \ge\ p_j-L/N-\delta .
$$
This is a tail bound averaged over the iid input assignment and the sampler. There is no assumption that the tail events for different tiers are independent.

Since $L/N=4/(2^k k^2)$ and $\delta=o(2^{-k})$, the right side is at least $p_j/2$ uniformly for large $k$. Set $t_0=0$. Integrating these disjoint intervals of the cost tail gives
$$
\mathbb E C\ \ge\ \sum_{j=1}^k(t_j-t_{j-1})\Pr(C\ge t_j)
\ \ge\ k^2/8.
$$
Indeed $t_j-t_{j-1}\ge(k+1)2^{j-2}$. Every paid leaf is charged just once in $C$. A sum of the separate tiers' expected costs could overcount shared leaves. The tail argument works because high-cost and low-cost scales coexist even under arbitrary correlations. Here $r=kN+2$ and $\ln r=\Theta(k)$. Some fixed assignment therefore has ratio $\Omega((\ln r)^2)$. Together with the integral upper bound this gives tight order for the unequal-admission flat-support class at depth two.

## Common root, depth three

The root chooses $b=0$ or $b=1$ with probability $1/2$ for every job. Each branch has its own paid and bypass branches and its own $d$ terminal labels. A tier-$j$ job uses density $p_j$ in branch zero and $p_{k+1-j}$ in branch one. Its supports for the two branches come independently from their designated pools. In each branch two public anchor jobs have complementary half supports. The known transition at the second step thus depends on the first step, and there is a separate hidden family under each gate.

With free foresight, draw a common branch, then a uniform master label there. The selected jobs' paid paths all coincide, and the anchors cover the universe. Every terminal label in each branch has a witness job with unconditional marginal $1/(2d)$, so the optimum is exactly one.

In either branch $b$ and for each density $p_j$, precisely $N$ private jobs have that conditional admission probability. Their expected gate admissions equal $Np_j/2$ for every fixed input, irrespective of how root and child decisions were correlated. The hidden support of a job at that branch remains independent uniform given earlier observations until its gate commitment. For batch access all uncommitted gates at the relevant level remain hidden. For private asynchronous access the same statement applies per job and branch, including when its other branch's support is known, by independence. Using the same unconditional coupon estimate gives
$$
\Pr(C_b\ge t_j)\ge p_j/2-L/N-\delta\ge p_j/4
$$
for large $k$, where $C_b$ counts paid labels under branch $b$. Summing tail intervals in each branch gives $\mathbb E C_b\ge k^2/16$. The two terminal edge sets are disjoint, so $\mathbb E(C_0+C_1)\ge k^2/8$. Averaging gives one fixed input at common-root depth three with the claimed squared-logarithmic ratio. Consecutive construction sizes have asymptotically equal logarithms and known jobs can be duplicated to fill an intermediate budget.

The matching order on the subclass follows by synchronizing the fair root and running the preceding unequal-admission upper bound in the chosen branch. Its offline optimum with any nonempty supports is the mean of the two branch envelope costs, since uniform master labels attain all terminal lower bounds. With unit fees on every edge the same hard example adds at most six to the offline optimum, two first-level edges and four second-level edges in the whole tree. Thus increasing depth under the common-root condition can change the asymptotic loss even with unit computation fees.

The mechanism already occurs at the first gate whose admission probabilities differ. A separate construction yields a power of the logarithm at any fixed number of hidden branching levels, and a polynomial at growing depth. [Repeated branching hierarchy](repeated-branching.md) The order for arbitrary weighted deeper trees, and the consequences for an asynchronous shared evaluator which reveals every job's hidden row on the first arrival at that prefix, are separate questions. Independent sampling always costs at most $r$ times the offline optimum because each edge's union probability is at most the sum of its marginals.
