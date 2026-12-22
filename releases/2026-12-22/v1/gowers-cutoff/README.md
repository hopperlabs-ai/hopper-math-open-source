# A question of Gowers on union-closed families

**Eric Garthoffner, HopperLabs · 22 December 2026 · Version 1 · No external peer review**

[Read the paper](paper.pdf) · [Paper source](paper.tex) · [Checker](check.py) · [Lean proof](../../../../proofs/2026-12-22/v1/gowers-cutoff/Fano.lean) · [Checksums](SHA256SUMS)

A family of finite sets is *union-closed* if the union of any two members is a member. In the [2016 Polymath discussion](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154515) of Frankl's conjecture, Gowers asked two questions about such families.

1. Is there one point *x* that, for every *r*, lies in at least as many members of size at least *r* + 1 as there are members of size at least *r* that omit it?
2. Is there such a point for each *r*, if the point may change with *r*?

**The answer to the second question is no.** A family of 2,137 sets on 112 points, built from the Fano plane, fails at *r* = 94. Every point lies in 308 of the relevant members and is omitted by 324. The proof is one page and needs no computer. In larger examples of the same kind the ratio of the two counts tends to zero.

## Earlier work

- The **first** question was answered before this paper. A [36-point counterexample with a Lean proof](https://github.com/richcfno1/formal-math-studies/tree/a3b2c78506/studies/kalai-size-increasing-injection) was published by `richcfno1` on 20 December 2026. No single *r* defeats all of its points, so it leaves the second question open.
- The 112-point and 84-point families come from our working paper [D14](../../../2026-12-21/v2/d14/paper.pdf). The first of our papers to answer the second question is [D12](../../../2026-12-21/v2/d12/paper.pdf).
- We searched the 2016 discussion, the Polymath wiki, MathOverflow, arXiv, Zenodo and public code repositories in December 2026 and found no other answer to the second question. We may have missed one. [Tell us](../../../../CORRECTIONS.md).

## What is not claimed

- Frankl's conjecture is unaffected. In these examples every point lies in well over half of the sets.
- We do not know the smallest counterexample.
- The family on 84 points and the statement about symmetry are not part of the Lean proof.

## Check it

```sh
python3 -IB check.py          # both families
python3 -IB check.py --all    # every pair of members, about two minutes
```

The Lean source proves the counts for every block size of at least 2, the 112-point case, the statement about constant factors and the negative answers to both questions. It uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run [`build.sh`](../../../../proofs/2026-12-22/v1/gowers-cutoff/build.sh) with `MATHLIB_ROOT` set to a built checkout of that revision.

The examples, proofs, programs and text were produced with substantial assistance from AI systems. Contact: eric@ericgart.com
