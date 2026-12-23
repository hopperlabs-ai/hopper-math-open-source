> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-16.md#x08).

# Buffered correlation and spatial smearing

Reflection positivity is a sign condition on an entire class of observables. A measured change in correlation concerns a finite list of observables. We give the preservation argument for a time-local map, construct failures when the map mixes time slices, write out the inequality that composes buffered correlations across scales and use these to interpret the buffered lattice experiments. No hypothesis below is verified for a lattice gauge measure.

## 1. Pullback on the positive half

Let θ be time reflection for a probability measure μ. Write $A_+$ for the bounded observables measurable on the positive half, choosing the reflection plane and boundary convention once. Suppose $\int \overline{F\circ\theta} F\,d\mu\ge0$ for every such F. Let B send configurations to coarse configurations, commute with reflection in the sense $B\theta=\theta'B$, and satisfy $F\circ B\in A_+$ for each positive-half coarse observable F. Then for $\nu=B_*\mu$,

$$
\int \overline{F\circ\theta'}F\,d\nu
=\int \overline{(F\circ B)\circ\theta}(F\circ B)\,d\mu\ge0.
$$

This proves preservation for a spatial operation performed independently within each slice by the same reflection-compatible rule. It gives neither a strict gap nor a Markov property. The latter would require conditional independence after information has been discarded.

## 2. A two-slice control

Take independent symmetric signs X and Y on the negative and positive slices. Reflection exchanges them. The original form is the squared modulus of the mean. Define the new pair by $(X-Y,Y-X)$. The map commutes with the exchange. For the positive coordinate observable the form becomes $-E[(X-Y)^2]=-2$. Thus equivariance alone fails. This signed example tests the logic of the hypothesis and makes no prediction for a particular lattice averaging kernel.

Averages with positive weights can fail as well. Take signs $x_{-1},x_0,x_1,x_2$ on four slices with weight $T(x_{-1},x_0)T(x_0,x_1)T(x_1,x_2)$, where T equals a on equal signs and b on opposite signs and $a>b>0$. Reflection exchanges $x_0$ with $x_1$ and $x_{-1}$ with $x_2$. The matrix T has eigenvalues $a\pm b>0$, so the form is nonnegative on functions of $x_1,x_2$. With $\lambda=(a-b)/(a+b)$ the normalized weight has $E[x_ix_j]=\lambda^{|i-j|}$. For $f=x_1-x_2$ the form is

$$
E[(x_0-x_{-1})(x_1-x_2)]=\lambda(1-\lambda)^2>0.
$$

Adding to f its translate by one slice gives $x_0-x_2$, for which the form is $E[(x_1-x_{-1})(x_0-x_2)]=-\lambda(1-\lambda^2)<0$. Commuting with reflection does not repair this. The operator that adds to F the same function with $x_0$ and $x_1$ exchanged has positive weights and commutes with reflection. At $a=3$, $b=1$ it sends $x_1-3x_2$, of form $1/8$, to $x_0+x_1-6x_2$, of form $-3/2$. In both cases the averaged observable has left the positive half.

## 3. Composing correlations across a buffer

Let $\mathcal L$ and $\mathcal R$ be sub-σ-algebras of $\mathcal M$ on a probability space, and let f and g be real, square integrable and of mean zero. Norms are in $L^2$. Suppose $\theta_0,\theta_1,\varepsilon\in[0,1)$ satisfy three conditions.

* Coarse correlation. $|E[uv]|\le\theta_0\text{‖}u\text{‖}\text{‖}v\text{‖}$ for all mean-zero $u\in L^2(\mathcal L)$ and $v\in L^2(\mathcal R)$.
* Fibre correlation. $|\mathrm{Cov}(f,g\mid\mathcal M)|\le\theta_1\,\mathrm{Var}(f\mid\mathcal M)^{1/2}\,\mathrm{Var}(g\mid\mathcal M)^{1/2}$.
* Buffer error. $|\mathrm{Cov}(f,h\mid\mathcal L)|\le\varepsilon\,\mathrm{Var}(f\mid\mathcal L)^{1/2}\,\mathrm{Var}(h\mid\mathcal L)^{1/2}$ for all $h\in L^2(\mathcal M)$, and the same for g with $\mathcal R$ in place of $\mathcal L$.

**Proposition.** If $\theta_0<s\le1$ and

$$
(1-\varepsilon^2)(s-\theta_0)(s-\theta_1)\ge\varepsilon^2(1-s^2),
$$

then $|E[fg]|\le s\text{‖}f\text{‖}\text{‖}g\text{‖}$.

**Proof.** The case $s=1$ is Cauchy–Schwarz, so let $s<1$. Put $u=E[f\mid\mathcal M]$, $r=f-u$, $U=E[f\mid\mathcal L]$ and $E_u=u-U$. Define $v,\rho,V,E_v$ from g and $\mathcal R$ in the same way. The buffer condition with $h=u$ bounds $\mathrm{Var}(u\mid\mathcal L)$ by $\varepsilon^2\,\mathrm{Var}(f\mid\mathcal L)$. Since $\mathrm{Var}(f\mid\mathcal L)=\mathrm{Var}(u\mid\mathcal L)+E[r^2\mid\mathcal L]$, integration gives

$$
(1-\varepsilon^2)\text{‖}E_u\text{‖}^2\le\varepsilon^2\text{‖}r\text{‖}^2,\qquad(1-\varepsilon^2)\text{‖}E_v\text{‖}^2\le\varepsilon^2\text{‖}\rho\text{‖}^2 .
$$

Write $c=s-\theta_0$. We claim that

$$
2E[uv]\le s(\text{‖}u\text{‖}^2+\text{‖}v\text{‖}^2)+\frac{1-s^2}{c}(\text{‖}E_u\text{‖}^2+\text{‖}E_v\text{‖}^2).\qquad(1)
$$

Put $P=U+V$, $D=U-V$, $G=E_u+E_v$ and $H=E_u-E_v$. Since $E_u\perp U$ and $E_v\perp V$,

$$
\langle E_u,V\rangle+\langle E_v,U\rangle=\tfrac{1-s}2\langle G,P\rangle-\tfrac{1+s}2\langle H,D\rangle .
$$

Expanding squares with this relation shows that 2c times the difference of the right and left sides of (1) equals

$$
(1-s)(1+\theta_0)\left\lVert G-\frac{c}{1+\theta_0}P\right\rVert^2+(1+s)(1-\theta_0)\left\lVert H+\frac{c}{1-\theta_0}D\right\rVert^2
$$
$$
+\,\frac{2c(1-s^2)}{1-\theta_0^2}\Big(\theta_0(\text{‖}U\text{‖}^2+\text{‖}V\text{‖}^2)-2\langle U,V\rangle\Big).
$$

The last bracket is nonnegative by the coarse condition, which proves (1). The fibre condition gives $2E[r\rho]\le\theta_1(\text{‖}r\text{‖}^2+\text{‖}\rho\text{‖}^2)$. The hypothesis on s says exactly that $\theta_1+\varepsilon^2(1-s^2)/((1-\varepsilon^2)c)\le s$. Adding the two bounds therefore yields $2E[fg]\le s(\text{‖}f\text{‖}^2+\text{‖}g\text{‖}^2)$. The conditions are unchanged when f and g are multiplied by nonzero constants. Scale the two norms to be equal and choose the sign of f. ∎

The additive rule $\max(\theta_0,\theta_1)+2\varepsilon$ is a weaker consequence. If this number s is at most one then $\varepsilon\le1/2$, and for $\varepsilon>0$ we have $(1-\varepsilon^2)(s-\theta_0)(s-\theta_1)\ge3\varepsilon^2$. For $\varepsilon=0$ let s decrease to the maximum.

The rule can be iterated. Suppose the conditions hold for all f and g measurable for two finer algebras $\mathcal L'$ and $\mathcal R'$. The resulting s is a coarse correlation for these two algebras and serves as $\theta_0$ at the next finer scale. In an arithmetic example start from $0.95$ and use $\theta_1=0.179491$ with errors $\varepsilon_j=\theta_1^j$ for $j=1,\ldots,22$. The additive rule accumulates to about $1.3875$ and says nothing, while the least admissible s in the proposition stays below $0.954$ throughout. The value of $\theta_1$ is taken from blocks of size two in the free Maxwell field, and its use at every scale is an assumption. W11 has Lean versions of the proposition and of the additive rule for finite sets with integer weights. Nobody has independently compared those statements with the ones here.

A small exceptional set cannot be charged through an $L^2$ norm alone, as an example with eight atoms shows. Let Z be 1 with probability $p=1/100$. Given $Z=0$ let A and B be independent and uniform on $\{2,3\}$. Given $Z=1$ let $A=B$, with values 0 and 1 of total probability $1/200000000$ each and values 2 and 3 sharing the rest equally. On the good fibre $Z=0$ the correlation of A and B is zero. The function equal to 1 at 0, to −1 at 1 and to 0 elsewhere has mean zero and takes the same value at A and B, so their maximal correlation is one. Let C be the least constant with $|E[f(A)\mid Z]|\le C\text{‖}f(A)\text{‖}$ for all f. By Cauchy–Schwarz $C^2$ is the larger of $\sum_aP(a\mid z)^2/P(a)$ over $z=0,1$, which is $1010200/1010101$. The candidate bound, good correlation plus $C^2p$, is below $0.010001$ and is false. With the largest density ratio $P(a\mid z)/P(a)=100$ in place of $C^2$ the bound becomes one.

## 4. Finite evidence and the next experiment

For a correlation r normalized by $r(0)=1$ put $\alpha(R)=2|r(R)|/(1+r(2R))$. Suppose that on a periodic direction of length L

$$
r(x)=\sum_nc_n\frac{\cosh(m_n(L/2-x))}{\cosh(m_nL/2)},\qquad c_n\ge0,\quad\sum_nc_n=1,\quad m_n\ge m_0\ge0 .
$$

Then $\alpha(R)\le1/\cosh(m_0R)$ for $0\le R\le L/2$. Indeed $\cosh(mL/2)+\cosh(m(L/2-2R))=2\cosh(m(L/2-R))\cosh(mR)$, so $1+r(2R)\ge2\cosh(m_0R)\,r(R)$. The positive coefficients are a hypothesis on the observable, and they come from reflection positivity in the direction in which x is measured. A value of α below one does not imply a gap.

The W10 record for SU(2) reports α(1) in the Polyakov-loop channel at β = 2.65 as 0.716(5), 0.477(6) and 0.276(5) on spatial sizes 8, 12 and 16 with time extent 16. The decrease is in the volume at one fixed buffer. The loop winds around the lattice, so its correlation depends on the spatial size. At size 16 the buffers R = 2 and 3 give 0.150(8) and 0.118(11). In the scalar channel α(1) lies on all fifteen SU(2) ensembles between 0.028 and 0.063 for plaquettes of links smeared within the plane and between 0.060 and 0.105 for bare ones. Values for chosen observables do not bound a maximal correlation. V13 describes twelve SU(3) ensembles with spatial lengths 6, 8 and 10 and time extent 12. These numbers are transcribed from the experiment records. Even exact zeros in sampled leakage tests would leave the support of the transformation to be checked from its definition.

Use the same observable, conditioning rule, binning and estimator for each buffer. Save the unbinned data, account for autocorrelation by independent chains or block estimates, report uncertainty and repeat the signed control and the U(1) comparison. H07 describes the selected observable. A bound for each fixed block can lose all force as the block grows, as the comparison in M053-G illustrates. A continuum claim would require estimates uniform in both volume and cutoff together with a construction of the limiting theory.
