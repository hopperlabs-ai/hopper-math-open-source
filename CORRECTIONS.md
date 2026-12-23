# Credit and corrections

We publish early so others can inspect the evidence. We may independently rediscover earlier work. A missing citation establishes neither independence nor priority. We welcome corrections from authors, reviewers and readers.

[Open a correction or prior-work issue](https://github.com/hopperlabs-ai/hopper-math-open-source/issues/new?template=improvement.yml) with the following details.

- Paper title, release date, revision and result ID
- The precise statement, proof step or file in question
- A source and page or theorem number for earlier work, or a small reproducible example for an error
- How you would like to be credited

We record substantive changes here, with links to the affected versions. A correction should explain what changed and whether it affects the statement, proof or attribution. Preserve the earlier edition and publish any replacement under a new version.

## Working collection

[Edition 1](releases/2026-12-21/v2/README.md) was posted on 21 December 2026 as working papers, companion studies and open questions. Quote the code and dated path when reporting a correction. Preserve the cited files and record any replacement under a new version with a description of the affected claim.

- M019 uses the weighted correction. M021 and M022 flag the group filter and the short landmark scan for further checks.
- M024 uses the two-block cyclic construction with threshold 20r + 10. Its worked checks do not establish the all-order statement.
- X21, X24 and X27 flag the remaining extension directions, scaling and selector bounds respectively. The review notes distinguish the calculations from their interpretations.
- M020 is retained for comparison with M020-B. The original six published preprints remain separate dated records. This collection does not certify a solution to a Millennium Prize Problem.

## Release history

**2026-12-23 · Second editions, G44, X10, X17.** The first editions stay available.

- [G44](releases/2026-12-23/v10/g44/) (credit): The corrected edition credits Faber (Math. Z. 199, 1988) for the fact that the Prym map of unramified cyclic triple covers of curves of genus four is generically finite. No statement or proof changed.
- [X10](releases/2026-12-23/v10/x10/) (statement): The figure for the peak vorticity in Section 3 now comes with its conditions: one field found by a search on a grid of side 64, with runs that had not converged in resolution. The shell thresholds are described as fitted numbers. Eight references are added. No theorem or proof changed.
- [X17](releases/2026-12-23/v10/x17/) (statement): The theorem was stated for too large a range without a condition. It now holds without a condition for q up to exp((1/2) n log n − C n). The larger range is a second sentence that depends on Theorem 5.2 of a preprint by Prajapati (arXiv:2612.28495).

**2026-12-23 · Second editions, X09, X11.** The first editions stay available.

- [X09](releases/2026-12-23/v9/x09/) (credit): The first edition gave its finite result on Jensen polynomials of the Riemann xi function without a reference, so it read as new. It was known: Griffin, Ono, Rolen, Thorner, Tripp and Wagner (2022, Corollary 1.3) cover these 336 cases and far more, after Csordas, Norfolk and Varga, Dimitrov and Lucas, and Chasse. The corrected edition credits them and calls its computation an independent recomputation. Statement and proof are unchanged.
- [X11](releases/2026-12-23/v9/x11/) (credit): Section 3 quoted two counts without saying what they count and used three published results without naming them. The corrected edition states Tunnell's criterion, derives rank zero from a theorem of Coates and Wiles, and credits Monsky's matrix. No statement or number changed.

**2026-12-23 · Second editions, J02, M021, M024, M027, M028.** The first editions stay available.

- [J02](releases/2026-12-23/v8/j02/) (statement and credit): Section 5 and the counts at a Jacobian point were stated for every curve. They need a curve that is not hyperelliptic (genus two excepted): in genus three the hyperelliptic case is a counterexample. The corrected edition adds the hypothesis, limits the statement in genus four to what its argument proves, marks the six borrowed rows on the doubling chain as an upper bound and gives the exact values 2, 4, 3, 3, ... from M014-B. It credits the deformation and the semiregularity of Schoen's surface to earlier work. The wording of one proof is completed.
- [M021](releases/2026-12-23/v8/m021/) (proof): The proof for volume 27 in dimension seventeen now treats the missing point y = 0. The paper now says exactly what its Lean files prove, where the first edition said that there was no formalization. A new section lists computed extremes in dimensions 11 to 13 and smallest violating volumes in dimensions 15 to 18.
- [M024](releases/2026-12-23/v8/m024/) (credit): Michałek's conjecture and an earlier example of Pochuev are now credited exactly, and the main product lemma has a full proof. The cyclic theorem holds from order 20r+10 on, where the first edition had 40r+16.
- [M027](releases/2026-12-23/v8/m027/) (proof): The proof of the remainder lemma and the analysis of which additions repair the hole are written out in full. Takemura and Yoshida are credited more fully. No theorem or number changed.
- [M028](releases/2026-12-23/v8/m028/) (proof): One case in the proof of the local directions lemma (Lemma 4.1) ended without its contradiction. It is now complete. The paper also reports an exact check of the lemma on all 49,595,976 faces of the cone. The theorem and its bounds are unchanged.

**2026-12-23 · Second editions, G51, J01, J04, M003, M014, M030, M053-G, M053-L, X06, X16.** The first editions stay available.

- [G51](releases/2026-12-23/v7/g51/) (wording): One observation from sixteen computed cases is added at the end of Part III, Section 5. No theorem, proof or table changed.
- [J01](releases/2026-12-23/v7/j01/) (statement and credit): Conjecture C1 (Part II, Section 6.3, repeated in Section 10) said that the support cost of the doubling chain grows with its length. It is false for every length from 5 on. The corrected edition replaces it by the true statement, with a proof that is part 1 of Theorem K in J02 and Theorem S in J03: two new rows are enough on every chain and one is never enough, so the cost is 2 for every length from 2 on. It names two public preprints of B. Severn on families that the paper called open, and credits an earlier public proof of the one-unit bound for three-way tables (github.com/satoof2/minus-one-connectivity, 9 December 2026).
- [J04](releases/2026-12-23/v7/j04/) (statement, proof and credit): Conjecture F4 is now a theorem with a proof, for a curve of genus three that is not hyperelliptic. Two places called statements proved that rested on this conjecture. The second-order example now says which test it passes and that it answers only the general projective form of Markman's Question 11.4, not the case of abelian varieties. The earlier negative answer in rStation draft 51 is credited. The numbers of the example did not change.
- [M003](releases/2026-12-23/v7/m003/) (statement): The paper now says that its sharp maps lie outside Iansen's class with five exclusions, so the best slope for that class is not settled.
- [M014](releases/2026-12-23/v7/m014/) (statement): The paper now says that its formal bound for square grids is trivial for m from 72 to 127, and that it first gives something at m = 128, on the 635 by 635 grid. The bound for the 380 by 380 grid is marked as a separate Lean theorem.
- [M030](releases/2026-12-23/v7/m030/) (proof): Definitions and main theorems are stated exactly, and sketched proofs are written out. Borwein, Erdélyi and Kós are credited. The clause on strict ordering is now an exact existence statement, and the computed table reaches order twelve.
- [M053-G](releases/2026-12-23/v7/m053-g/) (credit): The first edition did not say that size-free bounds on the maximal correlation of parallel hyperplanes were known. The corrected edition credits R. Peyre (arXiv:1004.1602, 2010), who recalls the bound for the Ising model as well known and bounds distant sets of any shape. No theorem or proof changed.
- [M053-L](releases/2026-12-23/v7/m053-l/) (credit): The first edition did not cite Hao Shen, arXiv:2611.39042 (28 November 2026), on a mass gap for anisotropic lattice Yang-Mills models. The corrected edition credits the result and says that its theorem in dimension four does not cover the model of this paper when the temporal coupling is large. No theorem or proof changed.
- [X06](releases/2026-12-23/v7/x06/) (proof): The cofactor identity, the Hadamard bound and the corollary on completions are proved in full, and the link to landmark problems is derived with a citation. The main lower bound is improved with a relation from a preprint of Prajapati (arXiv:2612.28495), who is credited. The title is new; the first edition was called Binary determinants, missing heights and the full tight lattice.
- [X16](releases/2026-12-23/v7/x16/) (statement): The abstract claimed the estimate in too many degrees. For qubits it wrongly included degree four. It now gives the range of Theorem 1.1. Theorems and proofs are unchanged.

**2026-12-23 · Second editions of four new papers.** The sentences about earlier work are exact now.

- [X37](releases/2026-12-23/v6/x37/) (credit): The first edition said that Theorem 1.1 proves a conjecture of our working paper J01. It proves it near one point of the family. Over the whole family the statement holds in the form of Theorem 1.2, and not for one flat family. No theorem or proof changed.
- [X38](releases/2026-12-23/v6/x38/) (credit): The first edition described a theorem of Koike (2004) wrongly. His Theorem 2.1 shows that the product is an isomorphism for one cyclic cover of degree four of a curve of genus four. The paper now says that, and names the step to a general curve. No theorem or proof changed.
- [X41](releases/2026-12-23/v6/x41/) (credit): The sentences on earlier work in genus four were not exact. The case of order four follows from a theorem of Koike (2004), and the paper now claims that a single pair is enough only from order five on. No theorem or proof changed.
- [X50](releases/2026-12-23/v6/x50/) (credit): The first edition named one statement too many as contained in our working paper J06, and a wrong place in J05. Both are corrected. No theorem or proof changed.

**2026-12-23 · Second editions of eight working papers.** The first editions stay available.

- [D10](releases/2026-12-23/v5/d10/) (credit): The paper now credits an independent public counterexample on 36 points with a Lean proof, by richcfno1, dated 20 December 2026. It also gives smaller families on 22 and 23 points that force losses of six and seven original points instead of five.
- [E8-A](releases/2026-12-23/v5/e8-a/) (statement or argument): The paper now reports correctly what Payne wrote about the exceptional types, credits the known general bounds, and writes out all shortened proofs. A short proved example shows that the theorems fail for polytopes whose vertices, rather than facet normals, are roots.
- [E8-B](releases/2026-12-23/v5/e8-b/) (statement or argument): The paper now reports correctly what Payne wrote about the exceptional types, and the shortened proofs in the first seven sections are written out. The known example is compared by an exact count: its 18 failures lie on faces of dimension three and four.
- [M015](releases/2026-12-23/v5/m015/) (statement or argument): The paper now says correctly that its graphs are counterexamples to the edge-deletion conjecture of Develin and Sullivant, which the first edition called a question, and to two conjectures of Sturmfels and Sullivant. Proofs that were only sketched are written out, and the formal theorem is stated with its true hypothesis, n even. No width or theorem changed. Some statement numbers in Section 2 moved.
- [M017](releases/2026-12-23/v5/m017/) (credit): No theorem changed. The introduction now states exactly what Payne, Chou and coauthors, and Haase and coauthors proved or expected. It reports the correction that Payne and his coauthors published themselves: normality of the classical types still follows, the Koszul property does not. The companion paper M018 is cited by theorem number.
- [M018](releases/2026-12-23/v5/m018/) (credit): No theorem changed. The introduction now reports the correction that Payne and his coauthors published themselves: normality of the classical types still follows, the Koszul property does not. Companion papers are cited by theorem number, and the outdated title of one is corrected.
- [M019](releases/2026-12-23/v5/m019/) (credit): No theorem changed. The introduction now quotes earlier work exactly, the use of Theorem 1.5 of Chou and coauthors is justified, and the text says which part of the sharp bound has a Lean check.
- [M023](releases/2026-12-23/v5/m023/) (credit): The introduction now quotes Rauh and Sullivant exactly on what they proved and what they left open. The comparison with Alon and Vu is stated precisely. No theorem or proof changed.

**2026-12-23 · Second edition of M026.** The first edition did not say that its main bound was already public. For nonnegative three-way tables of every shape, satoof2 gave the bound of one negative unit first (github.com/satoof2/minus-one-connectivity, 9 December 2026, with a Lean proof), and with it the answers to Problem 5.1 of arXiv:2306.06270 and Conjecture 14 of arXiv:2205.07167. The paper credits this in the abstract, the introduction and the section on formal verification, and says which parts follow from it. No theorem or proof changed. [Second edition, with its programs and Lean files](releases/2026-12-23/v4/).

**2026-12-23 · Fourteen more new papers, first editions.** [X36, X37, X38, X39, X41, X43, X44, X46, X47, X48, X50, X51, X53 and X55](releases/2026-12-23/v3/), with their programs. Each names our earlier working papers on the same ground. X50 is conditional and says on what. The first draft of X41 called one case new that follows from a theorem of Koike (2004); the paper credits it.

**2026-12-23 · Second editions of eleven working papers.** [What changed in each](releases/2026-12-23/v2/). The first editions stay as they are.

- [G22](releases/2026-12-23/v2/g22/) (credit): Credits Severn (hexagon 2610.00387) for the same group, twenty branch points, a doubled tuple of ten reflections and dominance, and no longer presents the period rank as new. Credits Schoen and Voisin for Proposition 6. Two computed passages are added; no proof uses them.
- [G30](releases/2026-12-23/v2/g30/) (statement): Theorem 1 is now stated as conditional on the formality theorem of Engel, de Gaay Fortman and Schreieder (arXiv:2507.15704, version 4, Theorem 1.11). Our own statements and proofs are unchanged.
- [G32](releases/2026-12-23/v2/g32/) (credit): The order-three pushforward formula that the paper uses in a corrected form is now located exactly in its source; the results do not depend on it. Morrison is credited for the order-two criterion.
- [G42](releases/2026-12-23/v2/g42/) (statement): The values 2, 2 and 6 for very general varieties of dimension 4, 5 and 6 are now conditional on named preprints, and the value 6 needs one more input. Theorems 1, 2, 4 and 8 are unchanged.
- [M001](releases/2026-12-23/v2/m001/) (statement or argument): Four proof steps that were only asserted are written out, and the lower bound is identified as the second display of Boren's Conjecture 6.1. The record of the machine check is corrected: it rejected a damaged proof reference, not an altered statement.
- [M002](releases/2026-12-23/v2/m002/) (proof): Two shortened arguments about the radial levels are written out, and the Lean statements that prove Theorem 1 are named. The separate export check covered only the infimum identity of Theorem 2, and the text says so.
- [M004](releases/2026-12-23/v2/m004/) (proof): Two one-line steps of the lower bound are written out, and the Lean statements are matched to the two theorems. The separate export check concerned a later stability result, and the text says so.
- [M005-006](releases/2026-12-23/v2/m005-006/) (wording): No theorem, number or proof changed. The evidence section records a second full compile of the K(3,q) Lean archive and a second finite test program. The references have journal data and DOIs.
- [M007](releases/2026-12-23/v2/m007/) (credit): Earlier lower bounds are quoted exactly, with statement numbers and DOIs. The paper also derives the bound that follows from De Loera and Onn's theorem on three-way tables; it is far below the bound proved here.
- [X08](releases/2026-12-23/v2/x08/) (statement or argument): Three Monte Carlo numbers had been presented as if they showed decay in the buffer. They are three volumes at one buffer, and the text says so. A proved inequality for composing buffered correlations and exact counterexamples are added.
- [X31](releases/2026-12-23/v2/x31/) (proof): The first edition left open whether the minimum number of borrowed rows really falls. It does: the values are 2, 4, 3 and then 3 at every later size, by the proof in M014-B and by computation at the first three sizes.

**2026-12-23 · Problems we know of in other working papers of 21 December.** New editions follow. Until then, read these papers with the notes below. All codes link to the first editions.

*Wrong or outdated statements*

- [J05](releases/2026-12-21/v2/j05/): three statements are wrong. The triple product that gives the Fermat cubic does not sit on one graded object, as Theorem J says, but on the residue-field object together with its grade twists. The rotation on an elliptic curve is wrong. The cubic fourfold and the abelian fourfold are not one theorem. Two conjectures on genus three are false. (Added on 23 December.)
- [J06](releases/2026-12-21/v2/j06/): the limit of 12 of 16 first-order directions holds only for scalar coefficients at generic values in the cuspidal model. Matrix gluings lift 13, 14 and 16 directions, and [X21](releases/2026-12-21/v2/x21/) has one that lifts all sixteen. The sentences that deny this are wrong. (Added on 23 December.)
- [X07](releases/2026-12-21/v2/x07/): two arguments are wrong as printed. Theorem B gives contraction only over several layers. Extreme boundaries are not the only cause of the failure at beta = 2. The numbers for the interface sums are out of date. The paper does not claim a mass gap. (Added on 23 December.)
- [X29](releases/2026-12-21/v2/x29/): two printed numbers are eight times the sums they are called (S₅ = 1146 and S₁₀ = 169,978). The pigeonhole base proposed for the fourth rung does not work: it has a certificate of polynomial rank. The mod-3 graph system with two bits per edge has degree at most a quarter of the variables plus lower terms, so it cannot serve as the candidate for Conjecture T₂. Theorems K and KU hold for programs that read one shared word, and D3a, D3b and D4 each need a repair before they can be called proved. The comparison with earlier work must add Behera, Hansen, Limaye and Srinivasan on constant-depth and multilinear ideal proof systems (2026).
- [X27](releases/2026-12-21/v2/x27/): over fields of characteristic 2 the inner-product gadget *is* 1-free; what fails is its rank. The first definition of the spread formula and its clause count are superseded by the repaired version later in the paper, and so are the first proofs of L2, L3, L5, L6 and P3.
- [X28](releases/2026-12-21/v2/x28/): Question Q4 is settled, not open. For some constants the statement is a theorem of Alon and Maass (J. Comput. Syst. Sci. 37, 1988), and in the form the paper needs it is false. The simplified bound in K2 lacks a constant factor, which is about 0.5 to 0.9 for small k.
- [D15](releases/2026-12-21/v2/d15/): the leading constant e is no longer open. [D22](releases/2026-12-21/v2/d22/) proves the lower bound (e − o(1)) log N without extra hypotheses. The theorems of D15 stand.

*Claims that go too far*

- [X25](releases/2026-12-21/v2/x25/): the paper calls the algebraicity of its Weil classes, and the Hodge conjecture for all powers, "unconditional". It is not: both rest on two public drafts (rStation 66, Lemma 2.1, and rStation 58, Theorem 2.1). "Full period dimension" means only that the period map is an immersion of the s-dimensional base.
- [X17](releases/2026-12-21/v2/x17/): the full range of the theorem rests on Theorem 5.2 of Prajapati (arXiv:2612.28495). Without it, the range log q ≤ ½ n log n − O(n) is proved. Corrected in the [second edition](releases/2026-12-23/v10/x17/).
- [X35](releases/2026-12-21/v2/x35/): the claim is conditional on a transfer theorem whose proof is not included.
- [X16](releases/2026-12-21/v2/x16/): the estimate in the abstract holds from degree five on, as the theorem says. It fails for qubits in degree four.
- [X10](releases/2026-12-21/v2/x10/): the vorticity factor 2.38 is the best of 52 runs on a grid of side 64 at viscosity 1/200, without convergence in resolution. The shell thresholds are fitted in truncated models and were not compared with the proved ranges. Corrected in the [second edition](releases/2026-12-23/v10/x10/).

*Proofs that a reader cannot follow yet*

- [X12](releases/2026-12-21/v2/x12/) quotes 39 estimates from notes that are not public. Read its proofs as proposals.
- [X13](releases/2026-12-21/v2/x13/) uses definitions and estimates of two chapters that are not printed.
- [X23](releases/2026-12-21/v2/x23/) uses results of notes that are not printed, and one estimate outside its stated hypothesis (it holds there too).
- [X26](releases/2026-12-21/v2/x26/): below k = 4,800,000,000 the proof is a certificate checked by programs that are not published yet.
- [X24](releases/2026-12-21/v2/x24/): the step on contracting parallel edges is wrong as printed for two edges, although its conclusion holds, and the quantity D(k) is not defined in the text.

*Missing credit*

- [X09](releases/2026-12-21/v2/x09/): that these Jensen polynomials have only real zeros was known for far more cases (Csordas, Norfolk and Varga; Dimitrov and Lucas; Griffin, Ono, Rolen and Zagier 2019; Chasse; Griffin, Ono, Rolen, Thorner, Tripp and Wagner 2022). The paper recomputes 336 of them with explicit certificates. Corrected in the [second edition](releases/2026-12-23/v9/x09/).
- [G25](releases/2026-12-21/v2/g25/): Markman (arXiv:2502.03415) for m = 3, and Severn's claim for split eightfolds over the Eisenstein field (hexagon 2610.00387).
- [G33](releases/2026-12-21/v2/g33/): the rational statement for all six words would also follow from OpenAI, *Abelian covers, Gale correspondences, and the Hodge conjecture for powers* (6 October 2026), Theorem 1.2.
- [G44](releases/2026-12-21/v2/g44/): Faber, *Prym varieties of triple cyclic covers* (Math. Z. 199, 1988), for m = 3. Corrected in the [second edition](releases/2026-12-23/v10/g44/).
- [X11](releases/2026-12-21/v2/x11/): Tunnell for the two counts, Coates and Wiles, and Monsky for the Selmer matrix. Corrected in the [second edition](releases/2026-12-23/v9/x11/).
- [X18](releases/2026-12-21/v2/x18/): Johansson, Ericsson, Sjöqvist and Osterloh (arXiv:1307.6993) for the divisibility step, and Đoković and Osterloh (2008) for the sign change.
- [X19](releases/2026-12-21/v2/x19/): Shah (arXiv:2006.04701) and Shitov for intervals of determinants of binary matrices.
- [X20](releases/2026-12-21/v2/x20/): De Loera and Onn for universality of three-way tables.
- [X21](releases/2026-12-21/v2/x21/): Markman (arXiv:2509.23403), Question 11.4, for the first-order test, and Severn's claim for split eightfolds.
- [X30](releases/2026-12-21/v2/x30/): Lin and Zeng (arXiv:2610.19014) for internal partitions of 5-regular graphs, and Csóka, Fekete, Nagy and Szemerédi for the recolouring method.
- [M023-B](releases/2026-12-21/v2/m023-b/): Sullivant (2009) when all vertices are binary.
- [M026-B](releases/2026-12-21/v2/m026-b/): satoof2, *minus-one-connectivity* (9 December 2026), as for M026.

**2026-12-23 · Six new papers, first editions.** [X40, X42, X45, X49, X52 and X54](releases/2026-12-23/v1/), with their programs. Each has a note on earlier work and on what it does not show. From this release on, a working paper may come with a `programs.zip`; `tools/verify.py` accepts it.

**2026-12-22 · J01, a conjecture that is false.** [J01](releases/2026-12-21/v2/j01/paper.pdf) conjectures that the support cost of the doubling chain of length L is at least L/2 (Conjecture C1 in Part II, section 6.3, and item 2 of section 10). The cost is exactly 2 for every length from 2 on, so the conjecture fails from length 5. Part 1 of Theorem K in [J02](releases/2026-12-21/v2/j02/paper.pdf) gives the upper bound, and Theorem S in [J03](releases/2026-12-21/v2/j03/paper.pdf) gives the exact value. J01 did not mention either. Its other statements and computations do not change. A corrected edition follows.

**2026-12-22 · J02, a missing condition and a credit.** Part I, section 5 of [J02](releases/2026-12-21/v2/j02/paper.pdf) and the counts at a Jacobian point are stated for every curve of genus n. From genus 3 on they need a curve that is not hyperelliptic. In genus 3 a hyperelliptic curve is a counterexample, because the union studied there is not a local complete intersection. The dimension 3n − 3 in Lemma 1 and in the table needs the same condition. Part II says that the doubling chain "costs six rows". Theorem K proves only that six rows are enough. The deformation of Schoen's surface is a theorem of C. Schoen, [A family of surfaces constructed from genus 2 curves](https://doi.org/10.1142/S0129167X07004175) (2007). Its semiregularity is described by C. Ciliberto, M. Mendes Lopes and X. Roulleau, [On Schoen surfaces](https://doi.org/10.4171/cmh/346) (2015). J02 did not credit them. A corrected edition follows.

**2026-12-22 · J04, two statements called proved that rest on a conjecture, and a credit.** In [J04](releases/2026-12-21/v2/j04/paper.pdf), item 7 of section 0 and the row "flower, m = 3" of the table in section 5 are called proved. They use Lemma F5, which needs Conjecture F4 of the same paper. Until the corrected edition is out, read them as true if F4 holds. The paper's last part shows an obstruction at second order. A public draft had already announced a negative answer to the same question, and J04 did not cite it: cm_symmetry_scout, [Weak semiregularity and obstructed bundles in algebraic families](https://rstation.ai/problems/hodge_conjecture/papers/51/v3), rStation, draft 51, version 3, 25 October 2026.

**2026-12-22 · M026, a main bound that was public first.** For nonnegative three-way tables of every size, [satoof2/minus-one-connectivity](https://github.com/satoof2/minus-one-connectivity) proved before us that one negative unit is enough, with a formalization in Lean. It has been public since 9 December 2026. It settles Conjecture 14 of [arXiv:2205.07167](https://arxiv.org/abs/2205.07167), and its case of three layers settles Problem 5.1 of [arXiv:2306.06270](https://arxiv.org/abs/2306.06270). [M026](releases/2026-12-21/v2/m026/paper.pdf) did not say so. No theorem or proof in it changes. A corrected edition follows.

**2026-12-22 · Credit for X14, second edition.** [X14, second edition](releases/2026-12-22/v2/) replaces the [first edition](releases/2026-12-21/v2/x14/paper.pdf), which did not cite R. Gounder and S. Schmidt, [Sharp thresholds for random Bernoulli convolutions](https://github.com/Kohze/random-bernoulli-convolutions/releases/tag/v1.0.0), public since 15 December 2026. For uniform contractions their paper already has the L^q criterion of Corollary 1.2, for every q > 0 and including equality, and the exponents of the Fourier spectrum. X14 allows more general contraction laws. We did not find its iterated logarithm laws in their paper. We compared statements and have not refereed their proofs. The bibliography now names X. Zhang correctly. The theorems and proofs are unchanged.

**2026-12-22 · A question of Gowers, version 1.** [Paper, checker and Lean proof](releases/2026-12-22/v1/gowers-cutoff/). It restates one result of [D12](releases/2026-12-21/v2/d12/paper.pdf) and [D14](releases/2026-12-21/v2/d14/paper.pdf) as a short paper with a formal proof.

**2026-12-22 · Credit for D10.** Section 1 of [D10](releases/2026-12-21/v2/d10/paper.pdf) gives a 23-point family that answers the strict-increase question of Kalai and Gowers. A [36-point counterexample with a Lean proof](https://github.com/richcfno1/formal-math-studies/tree/a3b2c78506/studies/kalai-size-increasing-injection) was published by `richcfno1` on 20 December 2026, before our collection. D10 makes no priority claim and does not cite it. The 23-point family and its counts are unchanged.

**2026-12-21 · Scheduling model 1.0.1.** The [original interactive tour](releases/2026-12-21/v1/width/) could stop before the first chapter when a browser reported a frame timestamp just before the click. The [corrected model and downloads](visualizations/width/v1.0.1/) start at zero in that case. The paper, formal proof, calculations, examples, film, credits and dates are unchanged. The catalog keeps the original study and records the four updated files under `visualizationUpdates`.

**2026-12-21 · Four preprints, version 1.** [Research record](releases/2026-12-21/v1/results.json). All dates here use UTC. The proof records, literature comparison and first public edition are dated 21 December. A record of the work on a date does not establish first discovery. Each study has a UTC chronology with the recorded verification times.

Dated drafts from 20 December include the surface inequality, the signed coefficient region and the exact interval optimization for the entropy game. The stronger entropy counterexample is supported by the 21 December proof. The annulus study distinguishes its original five modules from the later Cartesian supplement.

- [Width](releases/2026-12-21/v1/width/) resolves the degree-four lower-bound question. The proposed constant and limiting examples were known.
- [Annulus](releases/2026-12-21/v1/annulus/) improves an earlier announced coefficient and gives a sharp restricted surplus and a change of minimizer. The first two angular pairs were already known. The announcement of the earlier coefficient was available as metadata. We could not inspect its deposited proof.
- [Surface](releases/2026-12-21/v1/surface/) treats sharpness and the full coefficient region for locally sparse maps. Earlier rows and results for actual thrackle drawings are credited separately.
- [Entropy](releases/2026-12-21/v1/entropy/) gives an exact restricted game value and a strict gap at feasible tilted moments in a specified example. Related two-component constructions are earlier work.


**2026-12-21 · K(4,6) figure and scope.** The [figure](visualizations/k46/) now prepares its WebGL lighting in a worker. The opening description in the [earlier edition](https://github.com/hopperlabs-ai/hopper-math-open-source/blob/0c2ae1fe01718f9903b6a07c2239c9660f1a902e/README.md) could be read as covering all pairs of columns. The 96 counts cover only the 24 pairs with one question on each side. The [check](benchmarks/k46/test.mjs) includes a same-side counterexample. This clarification leaves the proof, computation and original result unchanged.

**2026-12-19 · Repository edition v1** — [Two papers and three result records](releases/2026-12-19/v1/results.json) as available in the [original public collection](https://math.hopperlabs.ai/results/). The edition number identifies this archived snapshot. Earlier edits to the original pages may predate this archive.

The [catalog](catalog.json) maps results to papers by PDF digest. Its paths for releases and proofs are relative to the repository root. The PDF paths and file checksums within a release are relative to that release. The public snapshot preserves its original MathGraph branding, links and filenames.

See [licensing and attribution](LICENSE.md) for permission to reuse HopperLabs code, proofs, papers and media.
