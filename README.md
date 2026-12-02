# The cost of revealing conditional laws in joint sampling

When several jobs draw the same output, its cost is paid once. Suppose all jobs draw from the same known distribution over branches of a depth-two tree. A first visit to a branch reveals every job's conditional law there. How much does a scheduler lose by learning those laws as it goes?

The optimal worst-case ratio to the fully informed coupling is **$(1+o(1))\ln r$ for $r$ jobs**. A sampler achieves $H_r$ for arbitrary nonnegative edge fees. The matching leading lower bound uses a growing number of uniformly likely branches. It allows arbitrary scheduling order and a unit-price preview of all rows at any branch. A companion theorem gives the exact **$5/4$** online ratio for fair binary requests on bipartite graphs with at most as many edges as incident keys.

[Read the paper (PDF)](manuscript/sampling.pdf) · [Typst source](manuscript/sampling.typ) · [Bibliography](manuscript/references.bib)

## Proofs and checks

The paper gives both competitive-ratio proofs. Lean checks the finite coupling counts, inspection accounting, posterior-fiber bijection, harmonic potential and other lemmas. The adaptive conditioning and limiting arguments are written proofs. The package pins Lean and Mathlib 4.34.1. The checks use Python's standard library.

```sh
lake exe cache get
lake build
python3 checks/hidden_groups.py
python3 checks/tree.py
python3 checks/edges.py
typst compile manuscript/sampling.typ manuscript/sampling.pdf
```

[Verification coverage and expected results](notes/verification.md)

## Supplementary results

- With a single optional branch, one reusable inspection suffices for a constant-factor sampler even when jobs have different admission probabilities. [Proof](notes/optional-branch.md)
- With private rows or synchronous commitments, a single paid branch already gives the logarithmic lower bound. Further levels can amplify it. [Depth two and the preview tradeoff](notes/private-rows.md) · [Unequal admissions](notes/heterogeneous-admissions.md) · [Repeated branching](notes/repeated-branching.md)
- For binary requests, the additional notes give bounded-degree and dense lower bounds, the general offline characterization, and attribution to online set packing and correlated sampling. [Graph extensions](notes/graph-extensions.md) · [Graph prior work](notes/graph-prior-work.md)

This AI-assisted research note is available for independent review. Publication priority and peer review have not been established.
