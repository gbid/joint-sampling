# Repeated hidden branching gives a polynomial price of limited information

A common binary root decides whether each job stops or enters a subtree. Once admitted, the job must continue to a terminal leaf. With $h$ hidden branching levels and $2k$ available children per vertex, a family with exact offline cost one has batch minimax expected terminal cost
$$
(1-o(1))\left(\frac{k+1}{2}\right)^h
\ \le\ \text{minimax cost}\ \le\ \left(\frac{k+1}{2}\right)^h .
$$
Here $k\ge2$, $h\ge1$, and the relative error tends to zero as $k+h$ increases. With fixed $h$ this gives $\Omega_h((\ln r)^h)$ for $r$ jobs. With only four children per branching level it gives $r^{\ln(3/2)/\ln(48)-o(1)}$ as depth increases. The exponent is about $0.1047$. Binary branching and unit costs on all evaluated edges also permit this polynomial lower bound.

## Tree, laws and information

After the free root gate, the tree is a complete $2k$-ary tree with $h$ levels. The gate admission probability for every job is $p=2^{-h}$. At each internal vertex $v$ a job $i$ has a $k$-subset $K_{i,v}$ of its $2k$ children and its conditional row is uniform on that subset. Each terminal edge has unit fee, so $C$ counts distinct leaves reached by admitted jobs. Rows at structurally unreachable prefixes may be defined arbitrarily. Each row for a private job is sampled independently and uniformly from the $M=\binom{2k}{k}$ types to define a random input. The adversarial result is for a fixed assignment drawn from this family.

The batch learns current rows only after *all* arrivals at the corresponding level have been irrevocably selected. It may read every job's row there and coordinate the next level arbitrarily. The asynchronous private version may process jobs in any order. It may learn a job's row at $v$ as soon as its arrival at $v$ is irrevocable, and retain all previously read rows. Information about every other private row is independent of this unqueried one. In particular, picking a pilot to visit $v$ does not reveal the other jobs' rows there. The lower bound needs this last condition in the asynchronous model. Choice of a private input distribution does not impose independence on the algorithm's output paths. Correctness is required separately for every fixed input.

## One master word suffices offline

Every job's allowed subtree has exactly $k^h$ words out of $(2k)^h$. Draw a uniform word $X$ from the entire tree. A job enters the root gate exactly when every step of $X$ is allowed along its corresponding prefix. If it enters, let it follow $X$. Its admission probability is $(k/(2k))^h=p$. Conditional on admission each allowed word is uniform, and each allowed child at every reached prefix has the same number of allowed completions. Thus every prescribed path marginal is exact.

Include $2^h$ known jobs to cover the leaves. Partition the $2k$ child labels into two halves of size $k$. For each length-$h$ bit pattern add an anchor job requiring the specified half at each level, independently of its prefix. Every word belongs to one anchor's allowed subtree. It must therefore be paid for with probability at least $p/k^h=(2k)^{-h}$ under any exact coupling. Summing over the words gives the lower bound one. The master realizes exactly one distinct paid leaf on every outcome.

## The matching algorithm on every input

Send every job through the root gate on one common Bernoulli-$p$ outcome and bypass all otherwise. At each occupied vertex use a fresh, independent uniform permutation of its $2k$ children. Each present job chooses its earliest allowed child. The row is correct conditional on the past, since the current permutation is fresh. Each set of $k$ children intersects the first $k+1$ positions. At most $k+1$ children are therefore occupied per parent. At most $(k+1)^h$ terminal fees are incurred conditional on admission, proving the upper bound. This algorithm works on every assignment of the promised private rows.

## How forced branching persists for many levels

Define occupancy thresholds
$$
n_0=16k(h+1),\qquad n_t=2Mk\,n_{t-1},\qquad
N=2^h(k+h)^2 n_h.
$$
Use $N$ private jobs besides the $2^h$ anchors. Call a vertex with $t$ remaining branching levels *heavy* if at least $n_t$ private jobs irrevocably arrive. For each vertex expose its private rows from its own infinite iid uniform tape, in the order of its incoming commitments. Deferred decisions give the same distribution as sampling the rows for the named jobs first. In the batch model, any fixed order can be used after that level's arrivals commit. In the private asynchronous model the next arriving job can depend on previous rows, yet its own fresh row at this vertex is still independent of that choice. Unused rows can be generated separately to complete the fixed input. The infinite tapes allow estimates at vertices receiving fewer than the required arrivals, without conditioning on their eventual occupancy.

For a vertex with $t\ge1$ remaining levels, a fixed type's count $Z$ among the first $n_t$ entries is binomial with mean $2k n_{t-1}$. Independence gives
$$
\mathbb E 2^{-Z}=(1-1/(2M))^{n_t}\le e^{-k n_{t-1}} .
$$
Thus the chance of $Z<k n_{t-1}$ is at most $(2/e)^{k n_{t-1}}\le e^{-k n_{t-1}/4}$. There are fewer than $(2k)^h$ internal vertices. Except on a global event of probability at most
$$
\delta=(2k)^h M e^{-k n_0/4},
$$
every such tape has at least $k n_{t-1}$ occurrences of every type among its first $n_t$ entries. From $M\le4^k$ and $n_0=16k(h+1)$, $\delta/p$ tends to zero as $k+h$ increases.

On this good event, every heavy parent has at least $k+1$ heavy children. Otherwise at least $k$ children are light. Pick a full $k$-set $S$ of those children. At least $k n_{t-1}$ admitted jobs have row exactly $S$, and every one must enter one of those $k$ children. The children together contain at most $k(n_{t-1}-1)$ private jobs, a contradiction. This is a deterministic statement about actual occupancy, permitting arbitrary history-dependent correlations and all feasible choices at the parent.

The number $J$ of private gate admissions has expectation $Np$ on every fixed input. Since $0\le J\le N$, $\Pr(J\ge n_h)\ge p-n_h/N$. On the good event and with a heavy root of the admitted subtree, induction forces at least $(k+1)^h$ heavy leaves. The union bound between these two events suffices. Consequently
$$
\mathbb E C\ \ge\ (k+1)^h(p-n_h/N-\delta)
=\left(\frac{k+1}{2}\right)^h
\left(1-(k+h)^{-2}-\delta/p\right).
$$
Averaging over the finite input distribution yields a fixed assignment with this expected lower bound. If a heavy parent could send some of its jobs to an additional bypass, the deterministic occupancy argument would fail. Here the only bypass decision occurs at the root.

For fixed $h$, $r=N+2^h$ has $\ln r=\Theta_h(k)$, using $2^k\le\binom{2k}{k}\le4^k$. For fixed $k=2$, $M=6$, $n_h=24^h n_0$ and $r=48^h$ times a polynomial in $h$. The polynomial exponent follows from $((k+1)/2)^h=(3/2)^h$. Known duplicate jobs can fill the budgets between consecutive sizes. These estimates establish a polynomial lower bound and leave the optimal general dependence between that power and the trivial $r$ upper bound open.

## Binary trees, unit costs and longer previews

For $k=2$, encode each of the four child labels by two binary decisions. The first binary probability is the fraction of the allowed pair having the indicated first bit. Given a first bit of positive probability, the second binary row is the normalized restriction to that bit. At boundary vertices the selected two-bit block must lie in the same allowed pair as before. Giving away the full pair upon entry to a block only strengthens the bounded-information scheduler, so the proof applies to binary encodings with exact path marginals. The offline master uses a uniform word of $2h$ bits.

With unit fees on every edge the same master pays at most $2h+2$ on the binary tree, including the root's paid and bypass branches. All terminal fees forced by the proof are still present. Dividing by $2h+2$ preserves the positive exponent in $r$. For an evaluator able to read a fixed number of descendant rows before the next commitment, insert a sufficiently long deterministic segment after each child choice and before the next hidden row, including after the initial gate. This preserves terminal cost and all marginal laws. With unit fees it increases the master's path cost by at most a constant factor for any fixed preview radius. The binary and unit-cost conclusions concern synchronous level commitments or private asynchronous rows under the access convention above.

The two-job exact result under a joint row evaluator in the accompanying note is compatible with this lower bound. It concerns a fixed pair and a different way of accessing absent jobs' rows. The comparison here permits arbitrary computation, including knowing the entire family and the label halves used by the anchors, while the actual hidden rows follow the stipulated reveal order. [Model definitions and pair result](private-rows.md)
