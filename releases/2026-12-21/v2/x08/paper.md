> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-16.md#x08).

# Buffered correlation and spatial smearing

Reflection positivity is a sign condition on an entire class of observables. A measured change in correlation concerns a finite list of observables. We give the preservation argument for a time-local map, construct a failure when the map mixes time slices and use the distinction to interpret the buffered lattice experiments.

## 1. Pullback on the positive half

Let θ be time reflection for a probability measure μ. Write $A_+$ for the bounded observables measurable on the positive half, choosing the reflection plane and boundary convention once. Suppose $\int \overline{F\circ\theta} F\,d\mu\ge0$ for every such F. Let B send configurations to coarse configurations, commute with reflection in the sense $B\theta=\theta'B$, and satisfy $F\circ B\in A_+$ for each positive-half coarse observable F. Then for $\nu=B_*\mu$,

$$
\int \overline{F\circ\theta'}F\,d\nu
=\int \overline{(F\circ B)\circ\theta}(F\circ B)\,d\mu\ge0.
$$

This proves preservation for a spatial operation performed independently within each slice by the same reflection-compatible rule. It gives neither a strict gap nor a Markov property. The latter would require conditional independence after information has been discarded.

## 2. A two-slice control

Take independent symmetric signs X and Y on the negative and positive slices. Reflection exchanges them. The original form is the squared modulus of the mean. Define the new pair by $(X-Y,Y-X)$. The map commutes with the exchange. For the positive coordinate observable the form becomes $-E[(X-Y)^2]=-2$. Thus equivariance alone fails. This signed example tests the logic of the hypothesis and makes no prediction for a particular lattice averaging kernel.

## 3. Finite evidence and the next experiment

The W10 record for SU(2) reports a buffered diagnostic descending through 0.716, 0.477 and 0.276 at β = 2.65. V13 describes twelve SU(3) ensembles with spatial lengths 6, 8 and 10 and time extent 12. These numbers are transcribed from the experiment reports. Even exact zeros in sampled leakage tests would leave the support of the transformation to be checked from its definition.

Use the same observable, conditioning rule, binning and estimator for each buffer. Save the unbinned data, account for autocorrelation by independent chains or block estimates, report uncertainty and repeat the signed control and the U(1) comparison. Inspect W11 for the actual algebra and H07 for the selected observable. A bound for each fixed block can lose all force as the block grows, as the comparison in M053-G illustrates. A continuum claim would require estimates uniform in both volume and cutoff together with a construction of the limiting theory.
