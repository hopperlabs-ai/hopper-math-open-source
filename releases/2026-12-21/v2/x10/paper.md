> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-17.md#x10).

# Vorticity depletion and shell-model comparisons

A resolved peak, a depletion ratio and an integral in time ask different questions about vorticity. We give a precise interpolation requirement for turning a time grid into an integral bound and compare it with the data retained in two numerical studies.

## 1. The quantity a continuation test needs

For smooth incompressible flow let $\omega=\nabla\times u$, $S=(\nabla u+\nabla u^T)/2$. Along a trajectory for Euler, the derivative of $|\omega|^2/2$ equals $\omega^TS\omega$ because the skew part drops out. In a strain eigenbasis this is a sum of eigenvalues weighted by squared projections. Alignment with the intermediate eigendirection is only one part of the sum. For a viscous flow the term $\nu\omega\cdot\Delta\omega$ also enters.

For the classical three-dimensional Euler problem in the setting of Beale, Kato and Majda, a finite maximal smooth existence time requires divergence of $\int_0^T\|\omega(t)\|_\infty\,dt$. Applying a continuation result to a viscous problem requires its own hypotheses and estimates. A formal implication involving scalar functions must also be connected to the PDE solution.

## 2. What a sample can miss

Take $t_j=1-2^{-j}$ for $j\ge0$. On each interval put a triangular spike with endpoint values zero and height twice the reciprocal interval length. Each has area one. The resulting continuous function on $[0,1)$ vanishes at every sample and has divergent integral. This is a counterexample to inference from samples alone, independent of whether a fluid realizes such spikes.

Conversely, if $f(t_j)\le M_j$ and the Lipschitz constant on interval j is at most $L_j$, integration gives

$$
\int_{t_j}^{t_{j+1}} f(t)\,dt\le M_j h_j+\tfrac12 L_j h_j^2,\qquad h_j=t_{j+1}-t_j.
$$

Summability would suffice with certified spatial and temporal errors included. Bounds on resolved modes alone omit a high-frequency tail.

## 3. Reading the experiments

W13 reports intermediate-axis statistics between 0.695 and 0.732 on a grid of side 64 and compares dyadic and Sabra shell thresholds. H09 reports a selected dipole with peak vorticity about 2.38 times its Taylor–Green comparison. Neither the shell index nor the maximum on a grid is a continuum supremum. Repeat with fixed initial data, more modes, smaller time steps and a recorded viscosity. Evaluate optimized data again on a fresh grid and report the unresolved tail separately. The missing summable bound explains why the results remain diagnostics.

Beale, Kato and Majda, [Remarks on the breakdown of smooth solutions for the 3-D Euler equations](https://doi.org/10.1007/BF01212349), 1984.
