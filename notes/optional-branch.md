# Exact path sampling with a reusable conditional row

Suppose a batch contains finitely many jobs. Job $i$ enters prefix $A$ with public probability $p_i$ and otherwise takes a free bypass. At $A$ its prescribed conditional leaf distribution is $P_i$ on a common finite alphabet. Cost counts distinct emitted leaves below $A$, each with unit fee. Exactness requires every individual path marginal. Correlation between jobs is free. The comparator OPT knows every row and minimizes expected union cost over all exact couplings. It is the optimum of a finite linear program. The shared-access algorithm can schedule commitments sequentially. Once one job irrevocably enters $A$, all the $P_i$ become available. Local computation and private randomization are free. This model applies when a cached logits vector and public decoding rules determine every job’s row. A batch that locks in every root decision before releasing the logits has a different information constraint.

With many hidden sibling branches, even a common uniform root law permits an asymptotically sharp logarithmic gap under shared access. The hidden partition of branch names, the matching harmonic upper bound and the fixed-branch qualifications are in [the main paper](../manuscript/sampling.pdf).

## Reusing the first visit removes the logarithmic gap on this tree

For every collection of root masses and conditional distributions there is an exact shared-access sampler with expected cost at most

$$
\frac{2}{1-e^{-1}}\,\mathrm{OPT}\qquad \bigl(2/(1-e^{-1})<3.164\bigr).
$$

This holds even if OPT is arbitrarily close to zero. It also holds if a separate option permits speculative inspection of all rows for one unit. The algorithm uses only genuine entries. Computing and sampling the optimal coupling may be expensive. The theorem covers one optional common prefix with free bypass and unit priced output leaves. A tree with several uninspected continuation prefixes is outside its scope.

**Proof.** Write $p=\max_i p_i$ and $b=1-e^{-1}$. If $p=0$, bypass every job. Otherwise OPT is at least $p$ by looking at a job with the largest root mass. Independently open a gate with probability $q$. If it stays closed, bypass all jobs. If it opens, consider jobs in a fixed order. While $A$ is unvisited, admit job $i$ with probability $p_i/q$ using fresh coins. Every skipped job has taken its final bypass. Upon the first admission reveal every row, sample the admitted job’s leaf from its own conditional law, then handle the remaining jobs.

If $p>b$, set $q=1$. After the first admission draw one fresh sample of an optimal offline coupling on the full job set and retain the outputs of the remaining jobs. The pilot costs at most one unit and the rest have expected cost at most OPT. The ratio is at most $1+1/p<2/b$.

If $0<p\le b$, set $q=p/b$. After the first admission generate independent samples from an optimal offline coupling. Take $m=\lfloor 1/p\rfloor$ samples, and take one extra independent sample with probability $a=1/p-m$. Thus the number of copies is finite and has mean $1/p$. For a remaining job with public mass $x=p_i$, the probability $s_x$ of seeing at least one active proposal satisfies

$$
1-s_x=(1-x)^m(1-ax)\le e^{-(m+a)x}=e^{-x/p},
\qquad s_x\ge (1-e^{-1})x/p=x/q .
$$

The second inequality uses the chord of the concave function $1-e^{-t}$ on $0\le t\le1$. When at least one proposal is active, take the first active leaf and retain it with probability $(x/q)/s_x$. Otherwise bypass. Jobs of zero mass always bypass. Each independent copy has the prescribed conditional leaf law given admission. Selecting the first successful copy and making an independent retaining decision preserves that law. Conditional on the gate, job $i$ has exactly the desired rescaled distribution whether it receives its own pilot coin or an earlier job already revealed the rows. Whether an earlier admission occurred depends only on earlier pilot coins. The proposal copies are fresh and independent of those coins. Multiplying by $q$ establishes the prescribed unconditioned marginal.

A pilot contributes at most one unit when the gate opens. The remaining paid leaves form a subset of the union of the proposals. Consequently the expected union cost is at most $q + q\,\mathrm{OPT}/p$, which is at most $2\,\mathrm{OPT}/b$.

**Direct comparison on the support-set construction.** In the equal-size construction take $p=s/d$ and $P_i$ uniform on an $s$-subset $K_i\subseteq[d]$. If $\bigcup_iK_i=[d]$, the uniform master label $X\in[d]$ has cost exactly one. Job $i$ emits $X$ precisely when $X\in K_i$. Also each label is forced with probability at least $1/d$, so OPT is exactly one. A first genuine entry lets a sequential shared-access sampler use that same master for all later jobs. Use independent pilot coins of probability $p$ up to the first admission. At that admission, draw the master uniformly. Give the pilot $X$ when $X\in K_i$, and otherwise an independent uniform label of $K_i$. The pilot has the correct uniform conditional law. The pilot and all later jobs cost at most two leaves, and at most one if the master lies in the pilot support. Conditional on there being a pilot, expected cost is at most $2-p$. By comparison, if each job’s row is private until its *own* admission, or a synchronous batch commits all its root choices before seeing any rows, the first admitted job cannot reveal the remaining supports. The private-row coupon lower bound relies on this distinction.

[The three-job example and its proof appear in Section 4 of the paper.](../manuscript/sampling.pdf)
