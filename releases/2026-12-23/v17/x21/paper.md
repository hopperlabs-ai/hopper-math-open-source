> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x21).

# A four-copy object in the cuspidal model

First-order solvability depends on the space of allowed extensions. An exclusion proved after identifying off-diagonal parameters cannot rule out an object in the larger space. The four-copy construction tests a single object against all directions in the strict algebra. It supersedes the broader exclusion wherever that exclusion included this model. Simultaneous geometric lifting would require additional equations.

## Four copies pass all sixteen first-order tests in the cuspidal model


**One four-copy object handles every first-order Weil direction in the strict $a_6=0$ algebra.** In the twelve mixed directions the witnesses solve the original differential equations after clearing a denominator of three. Four product directions vanish before passing to cohomology. A direct verifier checks the equations over the Eisenstein integers. A second check regenerates the twelve mixed solutions from two seeds and detects each of twelve one-term deletions.

The example **is not simple**. It has a nonzero square-zero endomorphism. It uses matrix coefficients and diagonal terms, outside the scalar crossing scan. The construction does not give a smooth lift, a solution beyond first order in all sixteen parameters, a semiregularity theorem or a proof of the Hodge conjecture.

The first-order test used here is vanishing of the obstruction in each Weil direction. It is the counterpart, in the model, of the weaker semiregularity condition in Question 11.4 of E. Markman, [*Secant sheaves and Weil classes on abelian varieties*, p. 20](https://arxiv.org/pdf/2509.23403v2#page=20). Markman asks whether the semiregularity theorem still holds when the semiregularity map is only assumed injective on the image of the evaluation map from second Hochschild cohomology. On an abelian variety the composite of the two maps is contraction with the Chern character, so that assumption says exactly that the evaluation map, which gives the first-order obstruction, vanishes on every class annihilating the Chern character. Here the test is carried out in a dg model built from the cuspidal cubic $y^2=x^3$, the case $a_6=0$, and not on a product of smooth elliptic curves. Neither the semiregularity map nor a Chern character is computed, so it is not shown that the sixteen directions are the classes annihilating a Chern character. For the Eisenstein field $\mathbb Q(\sqrt{-3})$, B. Severn, [*Weil classes on every abelian sixfold of Weil type for $\mathbb Q(\sqrt{-3})$*](https://hexagonmath.org/2610.00387) (Hexagon 2610.00387, version 2, 20 October 2026), claims that the Weil classes are algebraic on every abelian eightfold of Weil type of signature $(4,4)$ with split discriminant. That text is primarily AI-generated and states that no expert other than its author has checked it. Nothing here uses or tests that claim.

## 1. The exact question

The inputs are the round-five model, strict relations, Hochschild map and matrix conventions. This note tests the algebra as specified there. It does not require that the algebra already describe a smooth elliptic curve. Work over $\mathbb Z[\omega]$, $\omega^2+\omega+1=0$, and invert three for the boundary conclusions.

At each vertex $i$ modulo four, $a_i,h_i$ are odd, $b_i$ is even and central. The relations and differential are
$$
 h_i^2=b_i^2=0,\qquad a_i h_i+h_i a_i=1,\qquad
 d h_i=a_i^2,\qquad da_i=db_i=0 .
$$
The odd letters at different vertices anticommute. In particular $a_i^2$ must be kept during the strict calculation. In units of one third the degrees of $a,h,b$ are $1,-1,2$. Their local weights are $1,-1,-1$ modulo three. The character twist $\tau_c$ multiplies a word by $\omega^{c\cdot\mathrm{wt}}$. Composition in path order with a right factor of character $c$ twists the left factor by $\tau_c$.

For a character-zero gluing $E$ the test is $dE+E^2=0$. On an odd word of character $c$ the differential becomes
$$
 D_c U=dU+\tau_c(E)U+UE .
$$
All formulas below are homogeneous for these degrees and have total weight zero modulo three, as required to stay on one third. Write $\epsilon_i$ for the character vector at site $i$.

## 2. The square

Order the copies by $00,01,10,11$, or $0,1,2,3$. Use matrix units $e_{st}$ in path order. Put
$$
 P=\operatorname{diag}(1,0,0,1),\quad Q=I-P,\quad
 X=e_{01}+e_{23},\quad Y=e_{02}+e_{13}.
$$
Let $N_j=X$ for even $j$ and $Y$ for odd $j$. Let $\eta_0=\eta_1=-1$ and $\eta_2=\eta_3=1$. Define
$$
 M_j=b_{j-1}P+b_{j+1}Q+\eta_j (b_j+b_{j+2})N_j,
 \qquad E=\sum_{j=0}^3(a_j M_j-h_j M_j^2).                    \qquad(\text{1})
$$
The two even-parity copies have the forward cycle, and the other two its reverse. The bit changes provide two commuting maps in the square.

**Why (1) solves the gluing equation.** The opposite sums $M_0+M_2$ and $M_1+M_3$ are scalar, so opposite matrices commute. Adjacent matrices commute because $XY=YX=e_{03}$ and each remaining commutator has a factor $(b_i-b_{i+2})(b_i+b_{i+2})=0$. Write $M_j=H_j+T_j$ for its diagonal and arrow parts. Both square to zero separately. In the cube, $T_j H_j T_j=0$ since $N_j P=Q N_j$, $N_j Q=P N_j$ and $N_j^2=0$. The only remaining term $H_j T_j H_j=b_{j-1}b_{j+1}T_j$ cancels with the opposite vertex's term. Hence $\sum_j M_j^3=0$. The cross terms of $E^2$ vanish by commutation and odd signs. At each site $a_j^2 M_j^2$ cancels the differential term, and what remains is $-\sum_j M_j^3=0$.

**Simplicity fails for a concrete reason.** The matrix unit $e_{03}$ commutes with all $M_j$, is closed and squares to zero. No boundary can have constant matrix term $e_{03}$. Indeed set $b=0$, then the twisted differential reduces to $d$, whose image is in the ideal generated by the central $a_j^2$. Killing those squares still leaves $1$ nonzero, for instance on the exterior module on four variables with $a_j$ exterior multiplication and $h_j$ contraction. Thus $e_{03}$ gives a non-scalar degree-zero class.

## 3. Strict boundaries

The eight degree-one representatives furnished by the specified Hochschild map are
$$
 C_j^s=b_j\left(a_j I-(1+\omega^s)h_j M_j\right),
       \qquad s\in\{1,-1\}.
$$
The first term is the evaluation at the vertex. Only $a_j$ in (1) contributes to the derivation. Any occurrence of $b_j$ in $M_j$ is annihilated by the other $b_j$. The verifier checks $D_{s\epsilon_j}C_j^s=0$ for all eight.

For each ordered pair $(l,k)$ take
$$
 c=\epsilon_l-\epsilon_k,\qquad
 B_{lk}=\tau_{-\epsilon_k}(C_l^+)C_k^- .
$$
When $l=k$ this is zero since $b_l^2=0$. For $l\ne k$ the certificate gives matrices $T_0,\dots,T_3$ by rows
$$
 [j,i,s,t,p,q]\qquad\text{meaning}\qquad
 T_j\ \mathrel{+}=\ (p+q\omega)b_i e_{st}.
$$
The key 02 means plus at 0 and minus at 2. Define
$$
 U_{lk}=\sum_j\left(a_j T_j-
      h_j\{\omega^{c_j}\tau_c(M_j)T_j+T_jM_j\}\right).
$$
The checked identity in the strict algebra is
$$
                    \boxed{D_c U_{lk}=3 B_{lk}} .                 \qquad(\text{2})
$$
Thus $U_{lk}/3$ gives a boundary. For example the certificate for 02 has
$$
 \begin{aligned}
 T_0&=\left[-(1+2\omega)b_0+(2+\omega)b_2\right](e_{10}+e_{32}),\\
 T_2&=\left[(1-\omega)b_0+(1+2\omega)b_2\right](e_{10}+e_{32}),\\
 T_1&=T_3=0.
 \end{aligned}
$$
The 01 seed is listed in the same file. Equation (2) is a simultaneous first-order statement for this **fixed** $E$ by linearity in the tangent direction. Combining first-order witnesses does not solve the quadratic equations at second order.

## 4. Checks and discovery trail

* The direct calculation checks the gluing with 64 terms, all eight closed representatives and all sixteen directions. It uses only the displayed relations. It expands the differential by the signed Leibniz rule, moves each odd letter through the others, and replaces $h_i a_i$ by $1-a_i h_i$. It uses neither a rank computation nor the discovery scripts.
* For an additional check, rotate every vertex forward by one, swap the two bits in the copy labels, and multiply each matrix unit by $(-1)^{s_1+t_1}$ using the old high bits. This preserves (1). Conjugation exchanges the signs and reversing the order contributes a minus sign. The symmetry reader checks each transformed equation from the seeds 01 and 02 alone. Deleting the first coefficient of each of the twelve individual lists breaks its equation. Deleting a single arrow term in $M_0$ gives 21 nonzero gluing residual terms. See the control results.
* Pair calculations explain why the special reverse cycle was worth testing. The two-copy calculation gives 14 of 16 for one arrow type and 12 for the split sum. A mixture of the two arrow types on just two copies failed in the samples. The square uses separate commuting arrows. The small-complex output locates sparse solutions modulo 1,000,003. Its ranks are discovery data. Only the exact boundaries above are needed for the sixteen passes.

This is a private result. The immediate questions are independent verification against the original model, the obstruction at order two, the role of the extra endomorphism, and what changes when $a_6\ne0$. No identification with a smooth geometric object is assumed.

## Why the reversal matters

Companion to the four-copy construction. The statements here concern the $a_6=0$ algebra and cycles with nonzero coefficients. Work over a field of characteristic different from two and three containing a primitive cube root $\omega$. Statements about sampled ranks refer to the prime 1,000,003.

## 1. A small model for maps between two weighted cycles

Let $A,B$ be the two successor permutations, with coefficients $\alpha_i,\beta_i$ on the arrows out of source $i$. Work in character $c$. The incoming coefficients at target $j$ are
$$
 L_{A(i)}=\alpha_i\omega^{c_{A(i)}-c_i} b_i,\qquad R_{B(i)}=\beta_i b_i.
$$
Write $S=k[b_0,\ldots,b_3]/(b_0^2,\ldots,b_3^2)$. Over $S$ introduce exterior generators $e_j$ of scaled degree one, with $b_i$ of scaled degree two. The small differential is
$$
 \partial=\sum_j (L_j-R_j)e_j\wedge -\sum_j L_j R_j\,\iota_j .      \qquad(\text{3})
$$
Ordinary degree one means scaled degree three. Map an ordered exterior monomial to the ordered product of $a_j-(L_j+R_j)h_j$. Locally the differential sends $1$ to $(L_j-R_j)(a_j-(L_j+R_j)h_j)$ and the displayed lift of $e_j$ to $-L_jR_j$. These identities follow from $L_j^2=R_j^2=0$. Tensoring with the Koszul rule proves the chain-map assertion. Filter by total $b$ count. On the associated graded the map is the inclusion of $1,a$ into the one-site untwisted complex, tensored over the sites and the fixed $b$ monomials. That inclusion gives cohomology, since $d h=a^2$ and $d(ah)=-a^3$. The finite filtration gives the quasi-isomorphism. Restricting to scaled degrees divisible by three preserves the comparison.

Label the targets by their left sources and rescale $b_i$ to absorb the left coefficient. Put
$$
 \sigma=A^{-1}B,\qquad r_i=\frac{\beta_i}{\alpha_i\omega^{c_{A(i)}-c_i}} .
$$
The complex factors over the cycles of $\sigma$. Since $\sigma$ is an even permutation on four letters, its possible decompositions are $1+1+1+1$, $1+3$ and $2+2$. For each block let $T$ be the indicator that the product of its ratios is one **and** every ratio has cube one. The contributions through the degrees needed to compute degree three in the product are

| Block | Scaled 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 1 | $T$ | 1 | 1 | $T$ |
| 2 | 0 | $T$ | $1+T$ | unused |
| 3 | 0 | 0 | $T$ | $1+2T$ |

Multiply the Hilbert polynomials and take degree three. In particular a shared edge followed by a triple gives
$$
              \dim \operatorname{Ext}^1_c=M+T+2MT,                \qquad(\text{4})
$$
where $M$ is the indicator that the shared edge matches after twisting and $T$ belongs to the triple. In the $2+2$ case the same expression uses the two block indicators.

## 2. Verification of the table

Number a block cyclically so that $\sigma(i)=i+1$. Its wedge vectors are $x_i=e_i-r_i e_{i+1}$ with coefficient $b_i$. At size one there is only the map $1\mapsto(1-r_0)b_0 e_0$. At size two a degree-one class requires a common line for $x_0,x_1$ and annihilation by $r_1\iota_0+r_0\iota_1$. The first requires $r_0r_1=1$, the second $r_1=r_0^2$. In degree two the image of $y_0 b_0+y_1 b_1+t e_0e_1$ has coefficient
$$
             y_0x_1+y_1x_0-t(r_1 e_1-r_0e_0)
$$
at $b_0b_1$. Its rank is one in the special case and two otherwise.

At size three set $P=r_0r_1r_2$. Any two $x_i$ are independent, and all three are independent unless $P=1$. There are no classes in degrees zero and one. For degree two write a cocycle as $\sum y_i b_i+v$ with $v$ an exterior two-form. The equations $x_i\wedge v=0$ force $v=0$ unless $P=1$. With $v=0$ the pair equations force every $y_i=0$. If $P=1$, take a relation $\sum \lambda_i x_i=0$, so $\lambda_{i+1}=r_i\lambda_i$. Write $v=t_i x_i\wedge x_{i+1}$, with $t_i\lambda_{i+2}$ independent of $i$. The equations give $y_i=-t_i r_i^2$ and $y_{i+1}=-t_i r_i$. For a nonzero $v$ compatibility is exactly $r_{i+1}^2=r_i r_{i+2}$ for each $i$, equivalent to all cubes being one.

For degree three write a cochain as
$$
 t e_0e_1e_2+\sum_i b_i(u_i e_i+v_i e_{i+1}+w_i e_{i+2}).
$$
The two-$b$ equations give
$$
 u_i-u_{i-1}=-r_{i-1}w_i,\qquad
 v_{i+1}=-r_{i+1}u_i-tr_i,\qquad
 (1-P)w_i=t(r_{i+1}r_{i-1}-r_i^2).
$$
The cyclic compatibility equation and the three-$b$ equation are $\sum r_{i-1}w_i=0$ and $\sum r_{i+1}w_i=0$. The common additive constant in the $u_i$ is the boundary of a scalar. If $P\ne1$, substitution makes both sum equations identities and only $t$ is free. If $P=1$ and a cube differs from one then $t=0$ and the two sums are independent, leaving one degree of freedom. When $P=1$, proportionality of their coefficient vectors is equivalent to all cubes being one. In that case $t$ and two components of $w$ are free. This proves (4).

## 3. Reconciling the trials

For 0123 versus 0213 the common edge is $3\to0$. The composition input matches only that edge in the second experiment. Its seeds yield nine one-dimensional spaces, as in the log. For all coefficients one, the single-edge and triple conditions hold on the same nine characters. Each then has dimension four, for total 36. If instead the first coefficient on the right is $\omega$ and all others are one, the two sets of nine are disjoint and the total is 18. Matching the product alone need not suffice.

For the reverse cycle 3210 with all coefficients one there are two two-cycles. Both indicators are one on the same nine characters, yielding 36 again. Here products give a different answer. In the small-complex tests the two-way product span has rank six in each opposite-pair character, and each of the four target classes lies in its span. The bilinear table separates the two products at a fixed zero-character first argument. The later direct strict witnesses avoid reliance on the numerical span test.

For completeness, when composing two small complexes with corresponding coefficient lists $L,M$ and $M,R$, multiply exterior letters from different sites with their usual signs and replace a repeated $e_j$ by $-(L_j+M_j+R_j)$. Twist the first input by the second character before applying the rule. At one site the difference between strict multiplication of the lifts and the lift of this rule is $D H+H\partial$ with $H(e_j\otimes e_j)=h_j$ and zero on other inputs. Indeed on $e_j\otimes e_j$ the difference is $a_j^2+R_j+(L_j-R_j)a_jh_j=D h_j$, and on the two single-letter cases it is $(R_j-M_j)h_j$ and $(L_j-M_j)h_j$, respectively. Tensoring the local homotopies proves compatibility on cohomology.

The checker also compares (4) and the table with 648 direct per-character observations across twelve weighted trials and both map directions. Its field ranks do not assert a geometric lifting result. The two separate scripts for the small triangular matrices and the square use matrix left and right multiplication in (3), replacing $L_jR_j$ by $L_j^2+L_jR_j+R_j^2$ as operators, since now the individual squares need not vanish. In every positive case they solve a finite linear system and substitute the witness. The strict verification of the square uses no matrix reduction.

# Beyond first order on eight parameters

The following result extends the square calculation on a restricted parameter subspace. In the same strict model the four product parameters act trivially and the four ordered opposite-pair parameters admit a simultaneous polynomial solution. No conclusion follows for the other eight mixed directions beyond first order.

## 1. Formulas

Work over $R=\mathbb Z[\omega]$, where $1+\omega+\omega^2=0$. Write $W_{ij}=3t_{ij}$ to clear denominators. This makes the coordinates unrestricted when three is invertible. Indices of the four vertices are taken modulo four. The even central $b_j$ have square zero. The odd $a_j,h_j$ anticommute at distinct sites, and
\[
 h_j^2=0,\qquad a_jh_j+h_ja_j=1,\qquad dh_j=a_j^2,\qquad da_j=db_j=0 .
\]
The twist $\tau_c$ acts by $\omega^{c_j}$ on $a_j$ and $\omega^{-c_j}$ on $h_j,b_j$. A product of terms with characters $c,d$ is $\tau_d(U_c)U_d$ in character $c+d$. A word of total weight zero is insensitive to a common shift of the four character entries. All complete terms here have this property.

Use copy states $00,01,10,11$. Set $P=\mathrm{diag}(1,0,0,1)$, $Q=1-P$, $X_0=e_{01}+e_{23}$, $X_1=e_{02}+e_{13}$ and $Y_r=X_r^{\mathsf T}$. Let $\eta=(-1,-1,1,1)$ and $r=j\bmod 2$. Put
\[
 D_j=b_{j-1}P+b_{j+1}Q,\qquad
 M_j=D_j+\eta_j(b_j+b_{j+2})X_r,\qquad
 E_0=\sum_j(a_jM_j-h_jM_j^2).
\]
For each ordered opposite pair $(i,k)$ take $c=e_i-e_k$, $r=i\bmod 2$, $\lambda=\omega^{c_r}$, $\Delta=1+2\omega$ and
\[
 f_c=b_r+\lambda b_{r+2},\quad T_r=\Delta f_cY_r,\quad
 T_{r+2}=-\lambda^{-1}T_r .
\]
Other $T_j$ are zero, and these matrices depend on $c$. The correction in character $c$ is
\[
 L_c=\sum_{j=r,r+2}\left[
 a_jT_j-h_j\big(\omega^{c_j}\tau_c(M_j)T_j+T_jM_j\big)\right],
 \qquad E=E_0+\sum_{(i,k)}t_{ik}L_{e_i-e_k}.                         \tag{1}
\]
Here the sum ranges over the four ordered opposite pairs. In particular $L_c$ is the **negative** of the corresponding numerator of the first-order solution.

Let $\phi_i^s$ be $a_i b_i$ times the identity in character $s e_i$ for $s=\pm1$. On terms with one odd letter the operator $\partial_i^s$ replaces $a_i$ by $-(1+\omega^s)h_i b_i$ and increases the character by $s e_i$. It kills all other letters. All $a_i$ are written before their even coefficients. Set $C_i^s(E)=\phi_i^s+\partial_i^s E$. The curved equation for the ordered convention is exactly
\[
 0=dE+EE+\sum_{(i,k)}3t_{ik}\, C_i^+(E) C_k^-(E),                    \tag{2}
\]
where this sum includes the four diagonal entries. Indeed two successive partials annihilate every term in (1). All higher terms of the exponential defining the product vanish. Expanding the last term gives curvature, the two differential corrections and the first product correction. Thus a polynomial check of (2) covers every order. The antisymmetric convention averages this expression with the reversed, negatively signed last product over a field of characteristic zero. Both ordered equations are checked separately.

## 2. Why the nonlinear terms cancel

The constant and first-order coefficients vanish by the strict identities, or by the independent calculation in §3. Diagonal deformations always contain $b_i^2$. For an opposite pair, $\partial_i^s L_c$ vanishes unless $c$ is on the same pair. When nonzero, it contains $b_i b_{i+2}$ by (1). Multiplication by the other $C_{i+2}$ kills it. Thus the last term in (2) is unchanged when $E$ there is replaced by $E_0$.

It remains to check products of the $L_c$. Write a bar for interchanging $P,Q$ and put $A_j=D_j+\omega^{c_j}\overline D_j$. The coefficients of each odd letter in $L_c$, up to scalars and signs, are sums of terms of three forms.
\[
 f_c Y_r,\qquad f_c Y_r A_j,\qquad
 b_r b_{r+2}\big(\alpha X_rY_r+\beta Y_rX_r\big).
\]
This follows by moving $D_j$ across $Y_r$, which changes parity. In the last form the matrix is diagonal on bit $r$ alone. For two corrections on the same bit, a last-form term kills the product by repeated $b$'s. The other products contain two successive moves by $Y_r$ with at most diagonal matrices between them, hence vanish. The twists do not change these arguments.

Consider corrections on different bits $r,s$. A last-form term on $r$ commutes with $Y_s$, has no twist from the other bit, and kills any accompanying $A$ on $s$ by repeated $b$'s. For two lowerings, $Y_r$ and $Y_s$ commute. Moving $A_j$ on $r$ through $Y_s$ bars it. The twist removes precisely this change after multiplication by $f_{c'}$ on $s$, since
\[
 f_{c'}\tau_{c'}(b_s)= f_{c'} b_{s+2},\qquad
 f_{c'}\tau_{c'}(b_{s+2})= f_{c'} b_s,
 \qquad f_{c'}\tau_{c'}(\overline A_j)=f_{c'} A_j.
\]
The first two equations follow immediately from the two square-zero relations. This proves equality of the coefficient products in the two twisted orders. The odd letters at the different sites anticommute, so the two orders cancel. Consequently the square of the sum of corrections vanishes, proving (2).

## 3. Independent calculations and limits

The normal-form calculation builds the complete polynomial with all twelve original mixed witnesses and all sixteen independent parameters. It groups by commutative parameter monomials, retaining character twists in every noncommutative product. Its output lists the raw nonzero coefficients of degrees two and three. Restricting to the eight indicated variables kills every one. Each of the other eight variables has a nonzero pure quadratic coefficient **for this fixed linear formula**. A raw residual can be a boundary. Other first-order representatives or higher corrections could remove it.

The exterior calculation starts directly from (1) and uses no earlier project code or witness tables. On the exterior algebra of four letters write $h_i$ as contraction and $a_i$ as exterior multiplication plus $x_i$ times contraction. Then $a_i^2=x_i$ for independent indeterminates $x_i$. The representation is faithful over the polynomial coefficient ring. Indeed every $a_i-x_i h_i$ is exterior multiplication, so these operators and the contractions generate all matrix units by projecting to the vacuum and extracting and inserting basis words. The defining relations span the algebra by at most $4^4$ ordered products over the ring, the exact rank of this matrix algebra. The same argument extends over the truncated $b$ ring and four copies. The differential on the one-letter expression replaces each $h_i$ by $x_i$.

The second result has zero residual in both orders on the $4\cdot 16=64$ basis states. Terms of different parameter monomials and different $x,b$ monomials are kept separate. Reversing the sign of $T_r$ alone in each of the four corrections produces 528 nonzero coefficient entries in each trial.

The two finite-field runs and the exact calculation are separate evidence. In particular the second-order reader's other choice of representatives had 32 nonzero projected pair terms out of 66 among the twelve mixed directions. This is compatible with the exact family here and does not decide the full deformation problem.

## Reproduction of the extension

The new edition repeats both coefficient calculations. The exterior representation gives zero nonzero entries on 64 basis states in each order. Reversing the specified sign in each of the four nontrivial corrections gives 528 nonzero entries per trial. The normal-form calculation tests the algebra before representation. The strict check, input witnesses and both calculations accompany this edition under necklace-pairs-20261222 and necklace-families-20261222.
