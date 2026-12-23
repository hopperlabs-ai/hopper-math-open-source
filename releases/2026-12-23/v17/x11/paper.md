> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x11).

# Selmer counts and Cassels–Tate square orders

A descent gives a size after the rank and rational torsion have been accounted for. A perfect alternating pairing constrains the shape of a finite group. These arguments answer different questions. We separate them before interpreting the analytic order reported for a congruent-number curve.

## 1. Accounting for the rank

For an elliptic curve over the rationals the 2-descent sequence has kernel $E(\mathbb Q)/2E(\mathbb Q)$ in the 2-Selmer group and quotient $\mathrm{Sha}(E)[2]$. Write s for the dimension of the Selmer group over the field of two elements, t for the dimension of rational 2-torsion, and r for the rank. Decomposing the finitely generated rational points into their free and finite parts gives

$$
\dim\mathrm{Sha}(E)[2]=s-t-r.
$$

In the finite part the kernel and cokernel of multiplication by two have equal order. If only an upper bound R for rank is available, the dimension is at least $\max(0,s-t-R)$. A lower bound for the rank gives the reverse inequality. A reported pure Selmer dimension may have already subtracted t.

## 2. A separate square-order lemma

Let G be a finite abelian group with a perfect alternating pairing to $\mathbb Q/\mathbb Z$. For nontrivial G choose x of maximal order m. By perfection the character paired with x has order m, so some y pairs with x to $1/m$ after rescaling. Its order is m by maximality. Pairing a relation with both generators shows that x and y generate a subgroup H of order $m^2$ with perfect restriction. Every element of G has a unique correction in H that makes it orthogonal to H, by perfection on H. Thus G splits as H plus its orthogonal complement, whose restriction is again perfect. Induction proves the assertion, with the trivial group as base.

To apply this proof one must supply finiteness or a suitable finite quotient, perfection and alternation. Restricting a perfect pairing to a torsion subgroup can introduce a radical. For example the usual determinant pairing modulo four divided by four vanishes on the subgroup of elements killed by two in $(\mathbb Z/4)^2$.

## 3. Arithmetic audit

For $E_n:y^2=x^3-n^2x$ with nonzero n the three rational roots give t = 2. The H10 entry for n = 256056295825417 reports counts 36061184 and 18046976. These are Tunnell's counts of integer solutions, $A(n)=\#\{(x,y,z):2x^2+y^2+8z^2=n\}$ and $B(n)=\#\{(x,y,z):2x^2+y^2+32z^2=n\}$ (J. B. Tunnell, A classical Diophantine problem and modular forms of weight 3/2, Invent. Math. 72 (1983), 323–334). The first minus twice the second is −32768. For odd squarefree n, Tunnell's theorem says that $A(n)\ne2B(n)$ exactly when $L(E_n,1)\ne0$. The curve $E_n$ has complex multiplication by the Gaussian integers, so $L(E_n,1)\ne0$ gives rank zero by the theorem of Coates and Wiles (On the conjecture of Birch and Swinnerton-Dyer, Invent. Math. 39 (1977), 223–251). The pure Selmer dimension, with t already subtracted, comes from Monsky's matrix (appendix to D. R. Heath-Brown, The size of Selmer groups for the congruent number problem, II, Invent. Math. 118 (1994), 331–370). With pure Selmer dimension 12 and rank zero the first calculation gives 4096 elements killed by two. With rank two it would give 1024. The reported analytic order 65536 concerns the full group under additional hypotheses. Even square order cannot determine that number from the killed-by-two subgroup.

The W14 and H10 calculations require a new check of squarefreeness, the count convention, the nonvanishing implication for rank and the Selmer matrix. Retain the analytic formula and its normalization on a separate worksheet. For the importance of pairing hypotheses see Poonen and Stoll, [The Cassels–Tate pairing on polarized abelian varieties](https://arxiv.org/abs/math/9911267).
