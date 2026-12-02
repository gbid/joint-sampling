# Further bounds for fair binary requests

The graph, arrival model and fairness condition are defined in [Section 5 of the paper](../manuscript/sampling.pdf). Each incident key in a bipartite graph contributes one half to the optimal expected cost.

## A bounded-degree obstruction that approaches factor two

Let $R_d$ be the best worst-case online ratio on bipartite graphs of maximum degree $d$. Set $q_1=1/2$ and $q_{d+1}=q_d-q_d^2/2$. For every $d\ge1$,

$$
2(1-q_d)\ \le\ R_d\ \le\ 2-\frac{2}{d+1}.
$$

In particular $89/64\le R_3\le3/2$. Since $1/q_{d+1}-1/q_d=1/(2-q_d)\ge1/2$, we have $q_d\le2/(d+3)$. Together with the upper bound from random priority, this determines the order of the improvement over factor two: $2/(d+1)\le2-R_d\le4/(d+3)$.

Construct a random block of degree $d$ on $2^d$ vertices, with two equally sized hidden sides. A one-edge block is the base case. For a degree-$(d+1)$ block, fully reveal one degree-$d$ child and then a fresh independent degree-$d$ child, each of size $s=2^d$. Flip a fair coin to align their bipartitions. Add a uniform perfect matching from each side of the first child to the opposite side of the second, revealing these new edges last. The result is a simple connected regular bipartite graph. All choices of the adversary are independent of the sampler's tape, and the block order can be public.

Inductively, for *every* incoming algorithm state independent of a fresh block, at most an expected fraction $q_d$ of its keys can survive unused. A leaf has exactly one unused endpoint. Let $X$ and $Y$ be the unused fractions in the two children before exposing their new matching. Given the full past at that instant, each vertex mates with a uniform vertex of the opposite child, since the relative alignment is still hidden. Thus the expected number of new matching edges with two unused endpoints is $sXY$. The matching forces a separate loss on each of them. The conditional mean of the sum of unused keys in units of $s$ is at most $X+(1-X)Y$.

Now condition on the past after the *first* child. We have $0\le X\le1$ and the induction bound gives $\mathbb E[Y\mid\text{past}]\le q_d$, regardless of decisions influenced by that first child's outcomes. Consequently the expected parent fraction is at most
$$
\tfrac12\mathbb E[X+(1-X)q_d]
\le\tfrac12\big(q_d+(1-q_d)q_d\big)=q_{d+1}.
$$
This avoids assuming independent child counts. Averaging gives a fixed bad input with offline cost half its vertex count. Even a sampler choosing arbitrarily biased endpoints obeys the unused-count bound. The randomized matching lower bound is attained *on this input distribution* by the unrestricted rule that always takes an already chosen endpoint when one is available. That rule's marginal fairness need not hold on every input.

The closest algorithmic primitive is online correlated selection, where arriving pairs receive irrevocable choices. Standard OCS encourages previously unselected keys to be chosen, which serves online matching. Our objective rewards reusing an existing choice. [Fahrbach, Huang, Tao and Zadimoghaddam](https://arxiv.org/abs/2005.01929) · [Gao et al.](https://arxiv.org/abs/2106.04224)

## A dense obstruction for stateful schedulers

On bipartite graphs of unrestricted degree, the optimal online competitive ratio is exactly 2 as a supremum. The upper bound follows from paying at most $n$. The two-class weak product of Emek et al. (§4.2) yields a distribution of orders on hidden balanced bicliques that forces ratios approaching 2. Knowing the final graph up to relabeling and knowing the merge schedule in advance preserves the lower bound.

Start with $2^h$ disjoint edges on $2^{h+1}$ named vertices. Merge blocks in a fixed balanced binary tree. Every child block is already a complete balanced bipartite graph. At a merge, flip an independent hidden fair coin to decide how the two children's color classes align. Reveal all missing cross edges to complete the parent biclique. Use a fixed order within each newly determined batch. Internal edges of a child are invariant under swapping its colors, so all previous observations are independent of the pending relative alignment. All coins can be sampled before the run. The final graph is $K_{2^h,2^h}$.

The keys never chosen in a completed block form an independent set and hence lie on a single side. Conditional on the full history before a merge, let $x,y$ be the two children's unused counts. With probability $1/2$ their unused sides align, leaving at most $x+y$ unused; otherwise at most $\max(x,y)$ survive. An empty unused set may be given either side. For the parent's unused count $Z$,

$$
\mathbb E[Z^2\mid\text{history}]
\le \tfrac12\big((x+y)^2+\max(x,y)^2\big)
\le \tfrac43(x^2+y^2).
$$

For $x\ge y$, the second inequality after multiplication by 6 reduces to $2x^2-6xy+5y^2\ge0$, which follows from $(2x-3y)^2+y^2\ge0$. The other case is symmetric. Each leaf has one unused endpoint. Induction therefore gives $\mathbb E[Z_{\mathrm{root}}^2]\le(8/3)^h$ without assuming the two child counts are independent. By Cauchy–Schwarz and the offline cost $2^h$, some fixed instance has expected cost ratio at least

$$
2-\big(\sqrt{2/3}\big)^h.
$$

This argument also applies to strategies allowed to bias their outputs. It exploits integral irrevocable choices and the hidden bipartition. In ordinary online vertex cover Tang and Zhang prove a factor 2 lower bound even for fractional algorithms against their own offline benchmark. On our balanced biclique examples the constant fractional assignment $1/2$ is optimal, so that fractional lower bound and this construction address different mechanisms. [Tang and Zhang, 2026](https://arxiv.org/abs/2608.04994)

## The general offline problem

An exact geometric characterization also gives computational hardness beyond bipartite graphs. Let $\mathrm{STAB}(G)$ be the convex hull of incidence vectors of independent sets. Then the optimal expected cost for fair binary requests is

$$
n-\max\left\{\sum_v q_v:\ q\in\mathrm{STAB}(G),\ q_v\le1/2\ \forall v\right\}.
$$

For any coupling, its unused set is independent, and each incident vertex is unused with probability at most $1/2$. Conversely take any feasible vector and draw a random independent set $S$ with these inclusion probabilities. Reserve its vertices as unused. On edge $uv$ choose $u$ whenever $v\in S$, and $v$ whenever $u\in S$. When neither is reserved, choose $u$ with conditional probability $(1/2-q_v)/(1-q_u-q_v)$. The upper bounds on both $q$'s make that a valid probability when this event has positive mass. These choices simultaneously realize every fair edge marginal, and every member of $S$ stays unused. The optimum follows in both directions.

To reduce maximum independent set to exact offline cost, replace every vertex of an arbitrary graph $H$ by a pair of adjacent twins, and replace each original edge by all four edges between its pairs. Every independent set projects injectively onto an independent set in $H$. For a maximum independent set of $H$, draw one uniform twin per selected vertex; the resulting independent set has size $\alpha(H)$ and all its inclusion probabilities are at most $1/2$. The new optimum is exactly $2|V(H)|-\alpha(H)$. This establishes NP-hardness even with all request marginals equal to one half.


The cubic gap between 89/64 and 3/2 remains open here. The bounded-degree construction uses a matching-only variant of the hidden-alignment idea in online set packing. [Prior work and attribution](graph-prior-work.md) · [Lean lemmas](../JointSampling/FairEdges.lean)
