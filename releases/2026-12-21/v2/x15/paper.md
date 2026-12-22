> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-18.md#x15).

# Spatial fluctuations and selection of the winning power

A bound proved for each prescribed exponent can fail for the exponent selected by observing the sample. We reduce selection to a simultaneous comparison of candidate powers under a uniform band estimate. The uniqueness of the largest digit enters separately. The endpoint question for a finite set of winners remains open.

## Which powers control the spatial fluctuations?


**Conditional result.** If the proposed uniform band estimate holds, at most three fixed powers capture the largest and smallest centered fluctuations over the entire interval $2\le r\le\infty$ to logarithmic error. This remains true if the power is chosen after looking at the random sample and frequency. At a tie the limiting fluctuation has an explicit split normal distribution. A single Brownian motion describes all the transitions jointly, including powers that approach a tie on a moving scale.

Finite checks · Results · Earlier density and regularity packet

## 1. Input and scope

Use the model and notation of SpatialCritique §1. For clarity, $X_i$ are independent identically distributed on $[a,b]\subset(0,\infty)$ with an $L^u$ density for some $u>1$, mean $\gamma$ and positive variance $\sigma^2$. The independent finite digit law has at least two distinct digits, positive probabilities $\pi_i$ and the Diophantine hypothesis in Bands (2). Let $S_n=\sum_{i=1}^n X_i$, $S_0=0$, $Z_n=S_n-\gamma n$, $M_n=\max_{0\le k\le n}Z_k$, and $n=N(L)=\max\{k:S_k\le\log L\}$ for $L\ge1$. Given the scales, let $\mu$ be the law of $\sum_{i\ge0} e^{-S_i}D_i$ for iid digits $D_i$. Let $F_L$ be the inverse transform of $\chi(\cdot/L)\widehat\mu$, with $\chi$ smooth, supported in $(1/2,3)$ and one on $[1,2]$.

For $\psi(q)$ the log torus mean of the $q$th power of the absolute digit characteristic function, put $p=\min(2,p_*)$ where $p_*\psi'(p_*)-\psi(p_*)=\gamma$. Define
$$
 \ell(t)=t\log\sum_i\pi_i^{1/t}\quad(t>0),\qquad \ell(0)=\log\max_i\pi_i,\qquad
 A=(-\gamma-\psi(p))/p,\quad B_r=-(1-1/r)\gamma-\ell(1/r).
$$
Let $J=p/(p-1)$ for $p>1$, and $J=\infty$ otherwise. Put $E_r=A$ for $r\le J$ and $\min(A,B_r)$ for larger $r$. Our object is
$$
 U_r(L)=\log\|F_L\|_r+(E_r/\gamma)\log L,\qquad
 \alpha=1/p+A/\gamma=-\psi(p)/(p\gamma)>0 .
$$
For $p>1$ set
$$
 D=1/J,\qquad d=D-1/r\in[0,D]\quad(r\ge J),\qquad
 g(d)=A-B_r,\quad h(d)=\max(g(d),0),\quad
 \beta(d)=-\ell(D-d)/\gamma=\alpha+d-g(d)/\gamma.
$$

The analytic input is SmoothnessReview (S2) with the clarifications in SpatialCritique §§1–4. Those two notes share an author. The following is the precise assumption used here, on a common event uniformly in all powers and real $L\ge1$, with error $O(\log(2+n))$.
$$
 \begin{aligned}
 U_r(L)&=\alpha Z_n+O(\log(2+n)) &&(r\le J),\\
 U_r(L)&=(\alpha-h(d)/\gamma)Z_n+
      \max_{0\le k\le n}\{dZ_k+g(d)k\}-h(d)n+O(\log(2+n)) &&(r\ge J,\ p>1).
 \end{aligned} \qquad(\text{1})
$$
Indeed expand the prefix and suffix terms of (S2) as in SpatialCritique (4) and use $0\le\log L-S_n<b$. The correction $-h(d)Z_n/\gamma$ matters at fixed positive drift. Bounded $L$ is covered by continuity and nonvanishing of the filtered functions, since the compactly supported law has an entire transform nonzero at the origin.

We also use $g(0)\le0$, equivalently $A\le B_J$, from the torus Hausdorff–Young bound in SpatialCritique §3. For $t>0$ the derivative $\ell'(t)$ is the entropy of weights proportional to $\pi_i^{1/t}$ and $\ell''(t)$ is the variance of $\log\pi_i$ in those weights divided by $t^3$. Thus $\ell$ is Lipschitz and strictly increasing, $\beta$ is strictly increasing and $g$ is convex. On $[0,D)$ the curvature of $g$ is positive for unequal probabilities. Otherwise $g$ is affine. We work on the event where the strong law and
$$
 |Z_n-Z_k|\le C\sqrt{(n-k)\log(2+n)}\qquad(0\le k<n)           \qquad(\text{2})
$$
hold. For (2), exponential tails for the bounded centered increments give probabilities bounded by $2(2+n)^{-cC^2}$ for each pair. Sum first over $k$, then over $n$, and absorb early indices in the random constant.

## 2. Reduction to at most three powers

All errors below are simultaneous $O(\log(2+n))$ and all extrema are over $2\le r\le\infty$.

* If $p\le1$, or if $p>1$ and $g(D)<0$, both extrema equal $\alpha Z_n$ to this precision.
* If $p>1$ and $g(D)=0$, the infimum equals $\alpha Z_n$ and the supremum equals $\alpha Z_n+D M_n$ to this precision.
* If $p>1$ and $g(D)>0$, put $d_*=\max\{d:g(d)\le0\}$ and $\beta=\beta(D)$. Then
$$
 \begin{aligned}
 \inf_r U_r(L)&=\min\{\alpha Z_n,\beta Z_n\}+O(\log(2+n)),\\
 \sup_r U_r(L)&=\max\{\alpha Z_n+d_* M_n,\beta Z_n\}+O(\log(2+n)).
 \end{aligned}                                                   \qquad(\text{3})
$$
The powers are $2$, $r_*=(D-d_*)^{-1}$ and $\infty$. When $d_*=0$ the middle contribution agrees at this precision with power $2$.

**Proof.** The case $p\le1$ is immediate. If $g(D)<0$, convexity gives $g(d)\le-cd$ with $c=-g(D)/D>0$. The excess over the low-power term in (1) before the error lies between zero and $D\sup_{k\ge0}(Z_k-ck)$, which is finite by the strong law. If $g(D)=0$ all drifts are nonpositive. The excess lies between zero and $D M_n$, with both extremes attained. In particular one must keep the running maximum at infinity in this case.

Now suppose $g(D)>0$. By convexity the nonpositive region is $[0,d_*]$, $g(d_*)=0$ and $\beta>\beta(d_*)=\alpha+d_*$. On that region the same argument gives the lower and upper candidates $\alpha Z_n$ and $\alpha Z_n+d_*M_n$. For $d>d_*$ take $k=n$ in (1) to obtain $\beta(d)Z_n$, which is at least the minimum in (3). This choice includes the candidate $\beta Z_n$ at infinity.

For the upper estimate set
$$
 \theta=\frac{\beta(d)-\alpha-d_*}{\beta-\alpha-d_*},\qquad
 u=d-(1-\theta)d_* .
$$
Here $0<\theta\le1$. The contribution of $k$ in (1), before the error, is exactly
$$
 (1-\theta)(\alpha Z_n+d_* Z_k)+\theta\beta Z_n+
                  u(Z_k-Z_n)-g(d)(n-k).                       \qquad(\text{4})
$$
The first two terms are bounded by the maximum in (3). Also $u=O(d-d_*)$ by Lipschitz continuity. We have $g(d)\ge c_1(d-d_*)^2$ on $[d_*,D]$ for some $c_1>0$. At the root the right derivative is nonnegative. A positive derivative suffices by convexity. If the derivative is zero, the function cannot be affine and the curvature is positive at $d_*<D$. Away from the root use compactness and strict positivity. By (2) and completing the square, the last two terms in (4) are at most
$$
 \frac{C^2 u^2}{4g(d)}\log(2+n)=O(\log(2+n))
$$
uniformly, even at a tangency. For the infimum one also needs an upper bound at infinity. There $u=D$, $\theta=1$, so (4) gives
$
 0\le\max_{0\le k\le n}\{D(Z_k-Z_n)-g(D)(n-k)\}
       \le\frac{C^2D^2}{4g(D)}\log(2+n).
$
Consequently the infinity power realizes $\beta Z_n$ to the required error, including when $Z_n<0$. This proves (3). In particular no assumption about independence of the selected power is needed.

## 3. The full transition as a random graph

Assume $p>1$. For a continuous path $f$ starting at zero and $s\in[0,2]$ set
$$
 \Gamma_f(s,d,z)=\max_{0\le v\le s}\{d f(v)+zv\}-z_+s,\qquad
 \Gamma_f(s,d,-\infty)=0,\qquad
 \Gamma_f(s,d,+\infty)=df(s).
$$
Use the compactified real line with metric $|\arctan z-\arctan z'|$. Write $a(d)=\alpha-h(d)/\gamma$, $r(d)=1/(D-d)$ with $r(D)=\infty$, and let $f_T$ interpolate $Z_j/\sqrt T$ at times $j/T$. Take $T$ a positive integer for convenience. Then, almost surely,
$$
 \sup_{s\in[0,1],\,0\le d\le D}
 \left|\frac{U_{r(d)}(e^{\gamma Ts})}{\sqrt T}
       - a(d) f_T(s)-\Gamma_{f_T}(s,d,\sqrt T g(d))\right|
       =O\left(T^{-1/4}\log(2+T)^{3/4}\right).                         \qquad(\text{5})
$$
All low powers have the same approximation $\alpha f_T(s)$ with the same error bound.

**Proof of the uniform replacement.** At time $n/T$ the maximum over the interpolated walk is attained at a vertex. Thus substituting $n=N(e^{\gamma Ts})$ in (1) gives the expression in (5) with both path times replaced by $n/T$, up to $O(T^{-1/2}\log(2+T))$. Since $n\le\gamma T/a$ and $|\gamma(n-Ts)|\le |Z_n|+b$, (2) gives $|n-Ts|=O(\sqrt{T\log(2+T)})$ simultaneously. In particular $n/T\le2$ eventually.

For $s'\ge s$,
$$
 |\Gamma_f(s',d,z)-\Gamma_f(s,d,z)|\le d\,\omega_f(s'-s),
$$
where $\omega_f$ denotes the modulus of continuity. If $z\le0$, the old candidates persist and each new candidate can be compared to $s$. If $z\ge0$, express the penalty as $-z(s-v)$. Move an old candidate right by $s'-s$. For the converse comparison move a candidate left by this amount, stopping at zero. This cannot increase the penalty cost. These arguments also give the endpoint cases. Now (2) and interpolation bound the modulus of $f_T$ over the needed time window by $O(T^{-1/4}\log(2+T)^{3/4})$. This proves (5). A direct bound by $|z||s'-s|$ would lose uniformity.

**The limit.** In the product of $[0,D]$, the compactified line, and $C[0,1]$ with its uniform metric, consider the random compact set
$$
 \mathcal G_T=\left\{\left(d,\sqrt T g(d),
            \left[s\mapsto T^{-1/2}U_{r(d)}(e^{\gamma Ts})\right]\right):0\le d\le D\right\}.
$$
Use Hausdorff distance for compact sets. The graph is compact because the filtered functions vary continuously in Schwartz space on bounded frequency intervals, their norms are positive, and $L^r$ norms of a Schwartz function are continuous up to $r=\infty$. Define a deterministic base $K$ as follows.

* For $g(d)>0$ include $(d,+\infty)$. For $g(d)<0$ include $(d,-\infty)$.
* For a zero include $(d,0)$. Include the whole compactified positive half-line there if $g$ has positive values arbitrarily near $d$ in $[0,D]$. Apply the same rule to the negative half-line.

Then, in distribution,
$$
 \mathcal G_T\ \Longrightarrow\
 \left\{\left(d,z,\big[s\mapsto a(d)\sigma B_s+
              \Gamma_{\sigma B}(s,d,z)\big]\right):(d,z)\in K\right\}             \qquad(\text{6})
$$
for one standard Brownian motion $B$. The low powers converge jointly to $\alpha\sigma B$. This keeps all moving transition profiles, including one-sided transitions at endpoints and intervals of zeros. It does not require convergence to a single continuous path-valued function of the original power.

**Proof.** The graphs of $\sqrt T g$ converge in Hausdorff distance to $K$. Every subsequential limit satisfies the displayed sign rule by continuity. For the reverse inclusion, at a zero with a given nearby sign pick points of that sign tending to the zero. On each intervening segment the intermediate value theorem realizes each fixed finite target of that sign for all sufficiently large $T$ after multiplication by $\sqrt T$. Let the segment shrink in stages. For an infinite target use successive finite targets diverging with the chosen sign. Compactness upgrades these two statements to Hausdorff convergence.

The map $f\mapsto\Gamma_f$ is Lipschitz with constant $D$ in the uniform norm. For fixed $f$, continuity at infinite drift is uniform in time and $d$. Split the interval into points within $\delta$ of the favored endpoint and the rest. In the first part the gain over that endpoint is at most $D\omega_f(\delta)$. In the second it is at most $2D\|f\|_\infty-|z|\delta$. Continuity at finite drift is immediate from the time estimate and bounded domain. Thus if $f_j\to f$ uniformly and the compact bases converge, their path-valued images converge in Hausdorff distance by uniform convergence and uniform continuity on the limiting ambient compact base. Apply Donsker's theorem, Theorem 1.4 to $(X_i-\gamma)/\sigma$ with a deterministic time rescaling to $[0,2]$. Equation (5) and the continuous mapping theorem now give (6).

## 4. Closed distributions at one time

At any fixed tie $g(d)=0$ the limiting variable at time one is $\sigma(\alpha B_1+d M)$, where $M=\sup_{0\le v\le1}B_v$. Write $\varphi$ for the standard normal density. By Brownian reflection, Proposition 4, for $m>0$ and $x<m$ the density at $x$ on the event $M\ge m$ is $\varphi(2m-x)$. Differentiating in $m$ gives the joint density
$$
          2(2m-x)\varphi(2m-x)\,\mathbf1_{\{m\ge\max(x,0)\}} .
$$
Set $R=2M-B_1$ and $V=M/R$. The inverse is $(x,m)=(R(2V-1),RV)$ with absolute Jacobian $R$. Thus $V$ is uniform on $[0,1]$, independent of $R$ with density $2r^2\varphi(r)$ for $r>0$. Conditional on $R$, the tie variable is uniform on $[-\sigma R\alpha,\sigma R(\alpha+d)]$. Its density is
$$
 p_d(y)=\frac{2}{\sigma(2\alpha+d)}
   \begin{cases}
    \varphi(y/(\sigma\alpha))&y<0,\\
    \varphi(y/(\sigma(\alpha+d)))&y\ge0.
   \end{cases}                                                     \qquad(\text{7})
$$
The positive mass is $(\alpha+d)/(2\alpha+d)$ and the mean is $\sigma d\sqrt{2/\pi}$. At $d=0$ this recovers the centered normal law.

For $g(D)>0$ use $d=d_*$ and $\beta=\beta(D)$ from (3). The lower extreme has the limit $\sigma\min(\alpha B_1,\beta B_1)$. The upper extreme divided in the limit by $\sigma R$ is the larger of
$$
        (2\alpha+d)V-\alpha,\qquad \beta(2V-1).
$$
The lines cross at $v_0=(\beta-\alpha)/(2(\beta-\alpha)-d)$, between $1/2$ and $1$. Thus the infinity candidate exceeds the tie candidate with limiting probability $1-v_0$. This statement compares the two candidates and does not localize a maximizing power inside a shrinking neighborhood.

For $d>0$ write $c=\beta d/(2(\beta-\alpha)-d)>0$ for their value at the crossing. The upper density for $y<0$ is $p_d(y)$. For $y>0$ it is
$$
 \frac{2\varphi(y/(\sigma c))}{\sigma(2\alpha+d)}
     +\frac{\varphi(y/(\sigma\beta))-\varphi(y/(\sigma c))}{\sigma\beta}.          \qquad(\text{8})
$$
Indeed integrate the first line over $R\ge y/(\sigma c)$ and the second over $y/(\sigma\beta)\le R\le y/(\sigma c)$. When $d=0$ the two half densities are the centered normal densities with scales $\sigma\alpha$ on the left and $\sigma\beta$ on the right. These limits follow jointly from (3) and (5) by continuous evaluation. They describe the limiting laws without asserting convergence of unbounded moments.

## 5. What was reviewed

I checked the proposed band argument against Bands §§4–6 and the author's critical pass. I saw no blocking step after the following qualifications. This is a written assessment. Equations (1)–(8) remain explicitly conditional on the stated input.

* The auxiliary cutoff for the lower test must be smooth and compactly supported. Normalize only on the good tail event. Keep the deterministic spatial support bounds when estimating its tails.
* Reverse at each fixed start and length with the ambient error parameter. Take a union over these deterministic choices. Each inequality used at a draw must be measurable from the previously exposed coordinates. Selecting a favorable maximizing prefix earlier would change the distribution of the draw.
* In the barrier comparison, for long blocks the available length $N=m+h-L_0$ must dominate $4b'_0$ and be at most $2n$. Choose the survival cost independently of the enlarged length threshold. Short blocks use the direct bounds. In (S13)–(S18) choose the polynomial loss before the buffer length and the final threshold after both. The buffer gives the needed strict separation.
* The earlier fixed-power and finitely many moving-power limits are in SpatialCritique §5. The new arguments here are the uniform reduction, compact graph formulation and explicit laws. They make no claim about general singular contraction laws.

The check exercises deterministic algebra and distribution identities with finite controls. It does not test the analytic band estimate on random measures. Across 504 parameter and path cases it checks 1,248 decomposition terms, 3,675 time comparisons and eight density integrals. Omitting the centering correction fails 120 applicable checks. The shortcut that treats a tie at infinity like positive drift gives nine incorrect minima. In 12 cases the minimum of the pre-error finite formulas differs from the lower candidate. In each the explicit residual bound above holds. This is why (3) is stated with an error. To reproduce from this folder run the commands below.
