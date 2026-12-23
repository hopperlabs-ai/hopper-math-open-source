> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x10).

# Vorticity depletion and shell-model comparisons

A resolved peak, a depletion ratio and an integral in time ask different questions about vorticity. We give a precise interpolation requirement for turning a time grid into an integral bound and compare it with the data retained in two numerical studies.

## 1. The quantity a continuation test needs

For smooth incompressible flow let $\omega=\nabla\times u$, $S=(\nabla u+\nabla u^T)/2$. Along a trajectory for Euler, the derivative of $|\omega|^2/2$ equals $\omega^TS\omega$ because the skew part drops out. In a strain eigenbasis this is a sum of eigenvalues weighted by squared projections. That vorticity in simulated turbulence tends to align with the intermediate eigendirection was observed by Ashurst, Kerstein, Kerr and Gibson (1987). Alignment with the intermediate eigendirection is only one part of the sum. For a viscous flow the term $\nu\omega\cdot\Delta\omega$ also enters. For the viscous equations Constantin and Fefferman (1993) gave a regularity criterion in terms of the direction of vorticity where the vorticity is large.

For the classical three-dimensional Euler problem in the setting of Beale, Kato and Majda, a finite maximal smooth existence time requires divergence of $\int_0^T\|\omega(t)\|_\infty\,dt$. Applying a continuation result to a viscous problem requires its own hypotheses and estimates. A formal implication involving scalar functions must also be connected to the PDE solution.

## 2. What a sample can miss

Take $t_j=1-2^{-j}$ for $j\ge0$. On each interval put a triangular spike with endpoint values zero and height twice the reciprocal interval length. Each has area one. The resulting continuous function on $[0,1)$ vanishes at every sample and has divergent integral. This is a counterexample to inference from samples alone, independent of whether a fluid realizes such spikes.

Conversely, if $f(t_j)\le M_j$ and the Lipschitz constant on interval j is at most $L_j$, integration gives

$$
\int_{t_j}^{t_{j+1}} f(t)\,dt\le M_j h_j+\tfrac12 L_j h_j^2,\qquad h_j=t_{j+1}-t_j.
$$

Summability would suffice with certified spatial and temporal errors included. Bounds on resolved modes alone omit a high-frequency tail.

## 3. Reading the experiments

W13 reports intermediate-axis statistics between 0.695 and 0.732 on a grid of side 64 (viscosity 1/400) and compares dyadic and Sabra shell thresholds. These thresholds are read off a fitted front exponent in truncations of 44 to 76 shells. The report does not compare them with the ranges proved for the dyadic model: Katz and Pavlović (2005) proved blow-up for small dissipation exponents, Cheskidov (2008) proved blow-up for exponents below 1/3 and global regularity for exponents at least 1/2, in his normalisation, and Barbato, Morandin and Romito (2011) proved well-posedness for positive solutions in the range of scaling that corresponds to Navier–Stokes. At shell ratio 2 the dyadic system of W13 is Cheskidov's system, and the value fitted there, 0.3233, lies below 1/3, inside the range where blow-up is proved for large nonnegative data. It is therefore not the threshold between blow-up and regularity for the system with all shells. H09 searches for initial fields with large growth of enstrophy. This problem was studied for the instantaneous rate at fixed enstrophy by Lu and Doering (2008) and by Ayala and Protas (2017), and for the growth over a time interval by Kang, Yun and Protas (2020), who optimise with adjoint gradients and report no evidence of blow-up. H09 reports, for one searched initial field on a grid of side 64 at viscosity 1/200, peak vorticity 74.57 against 31.38 for Taylor–Green (ratio 2.38). The field was chosen as the best of 52 trial runs on a grid of side 32, ranked by peak enstrophy. The runs are not converged in resolution: at viscosity 1/400 the peak enstrophy of the field searched at that viscosity, in units of its initial value, is 9.50 at side 32 and 15.53 at side 64, which is 63 per cent more. Neither the shell index nor the maximum on a grid is a continuum supremum. Repeat with fixed initial data, more modes and smaller time steps at the same viscosity. Evaluate optimized data again on a fresh grid and report the unresolved tail separately. The missing summable bound explains why the results remain diagnostics.

Beale, Kato and Majda, [Remarks on the breakdown of smooth solutions for the 3-D Euler equations](https://doi.org/10.1007/BF01212349), 1984.

Ashurst, Kerstein, Kerr and Gibson, [Alignment of vorticity and scalar gradient with strain rate in simulated Navier–Stokes turbulence](https://doi.org/10.1063/1.866513), Physics of Fluids 30, 1987.

Constantin and Fefferman, [Direction of vorticity and the problem of global regularity for the Navier–Stokes equations](https://doi.org/10.1512/iumj.1993.42.42034), Indiana University Mathematics Journal 42, 1993.

Katz and Pavlović, [Finite time blow-up for a dyadic model of the Euler equations](https://doi.org/10.1090/S0002-9947-04-03532-9), Transactions of the American Mathematical Society 357, 2005.

Cheskidov, [Blow-up in finite time for the dyadic model of the Navier–Stokes equations](https://doi.org/10.1090/S0002-9947-08-04494-2), Transactions of the American Mathematical Society 360, 2008.

Lu and Doering, [Limits on enstrophy growth for solutions of the three-dimensional Navier–Stokes equations](https://doi.org/10.1512/iumj.2008.57.3716), Indiana University Mathematics Journal 57, 2008.

Barbato, Morandin and Romito, [Smooth solutions for the dyadic model](https://doi.org/10.1088/0951-7715/24/11/004), Nonlinearity 24, 2011.

Ayala and Protas, [Extreme vortex states and the growth of enstrophy in three-dimensional incompressible flows](https://doi.org/10.1017/jfm.2017.136), Journal of Fluid Mechanics 818, 2017.

Kang, Yun and Protas, [Maximum amplification of enstrophy in three-dimensional Navier–Stokes flows](https://doi.org/10.1017/jfm.2020.204), Journal of Fluid Mechanics 893, A22, 2020.
