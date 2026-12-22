> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-24.md#factory).

# How to build a mathematical factory in the age of AI

*From a promising example to a claim another person can check*

**Abstract.** We propose a way to organize AI-assisted mathematical discovery around claims small enough to challenge. Each claim travels with a precise question, a witness or argument, a test designed to fail, an account of what changed and an explicit boundary on its use. We work through a binary table example, including an exact reconstruction and two negative controls. We then study three failure modes in the Hopper Math papers and specify a prospective comparison with a simpler research process. The example demonstrates feasibility on one finite problem. The effect on the rate of discovery remains unmeasured.

## 1. Begin with a question that can lose

A researcher interested in large changes in tables might ask an assistant to find a striking example. A better first request specifies what would count as defeat. Give the assistant a fixed graph, a definition of an allowed move and a proposed bound. A table pair is interesting when every legal path between the pair includes a move exceeding the bound. Finding two tables far apart solves only the easiest part. A third table might permit a short detour.

We use *factory* to mean a repeatable organization of work. Its inputs are questions and prior results. Its outputs include counterexamples, repaired lemmas, limitations, reproducible computations and occasionally a new theorem. The person directing the work must decide which of these outcomes is mathematically interesting. Drafting every line of inquiry makes failed ideas inspectable. It also creates a risk that the number of manuscripts will be mistaken for the number of discoveries.

A useful discipline is to finish this sentence before searching. “I will withdraw the proposed claim if I can exhibit …” In a finite problem the blank may be a single row or walk. In an asymptotic problem it may be a sequence that defeats a claimed uniform constant. The assistant can propose candidates on both sides. The researcher chooses a definition, checks the underlying literature and records the original question before seeing the answers.

## 2. A small record that carries an argument

Give each claim a stable identifier below the paper code. Write its exact hypotheses and conclusion in one block. Record the failure condition next to it, then the evidence and the strongest conclusion that evidence supports. Attach the version of every dependency. If a dependency changes, mark its descendants for another reading. Two papers using the same certificate should point to one evidence record.

| Field | T26 example |
|---|---|
| Object | Multisets of ten-bit words of total mass 26 |
| Observations | Four cell counts for each of 24 cross pairs |
| Claim | Exactly two feasible tables for this report, with disjoint supports |
| Defeater | A third feasible table, a shared row or a mismatched count |
| Evidence | A nonnegative loss, rational elimination and a finite enumeration |
| Consequence | A lower bound of 26 for the graph parameter |
| Boundary | No upper bound for all reports and no new priority claim |

For a proposed proof, use one row per logical implication. For an experiment, keep inputs, code, precision, stopping rule, exclusions and the entire denominator of trials. For a literature comparison, save a version, exact theorem number, hypotheses and a short description of the difference. A model-generated citation begins as a search lead. Only a reader who checks the source can use it to assign credit.

## 3. Search cheaply and certify differently

Separate the person or program proposing a witness from the procedure deciding whether it works. A proposer can exploit symmetry, approximate arithmetic, learned rankings or a large search. The checker should take a smaller input and use a simpler argument. If both programs import the same mistaken interpretation of the question, agreement has little value. Derive the report independently from its verbal definition.

A working loop is as follows.

~~~text
freeze the question, domain and defeat condition
collect small examples and one known failure
while the search budget remains
    generate a witness or a narrower lemma
    attempt to break it on the frozen domain
    if it breaks, save a minimal failure and its cause
    otherwise extract the smallest evidence a reader could check
    reconstruct the claim from the evidence alone
    compare the reconstructed statement with the original
    record the difference and the next unresolved implication
~~~

Budget exhaustion means the run ended. It says nothing about the truth of the conjecture. To avoid selecting only attractive outputs, retain rejected candidates or a sufficient summary of the rejection rule and counts. For rare successes, reserve fresh instances before tuning begins.

## 4. Worked example from raw rows to a lower bound

The original graph question is recorded by Develin and Sullivant. The earlier HopperLabs example uses 24 rows. We use the 26-row construction in M031-032, §2, also printed separately as T26. This is a reconstruction of existing work. It provides an unusually small test of the whole procedure.

Write the left bits as X, Y, Z, T and the right bits as $H_1,\ldots,H_6$. Set $v=X+2Y+4Z$ and $h=\sum_j2^{j-1}H_j$. Each triple below stands for $|g|$ copies of the pair $(v,h)$. In table A set T to one when g is negative. In B set it to one when g is positive.

~~~text
v     0    0    1    2    3    4    5    6
h     0    1    6   26   46   29   55   60
g    -6    5    3    1   -2   -3   -2    4
~~~

The absolute weights sum to 26. Counting the four outcomes for every cross pair gives 96 equal entries in the reports of A and B. Flipping tags between the two tables makes their supports disjoint. This observation alone leaves the detour problem unresolved.

For a row define its loss as $5X+9Y+12Z-\sum_j s_jH_j$. The six coefficients in order are

$$
\begin{aligned}
s_1&=-X-8Y+7Z, & s_2&=-1+5X+2Y-3Z,\\
s_3&=-1+2X+2Z, & s_4&=-1-6X+8Y+2Z,\\
s_5&=-1-2X+2Y+4Z, & s_6&=-8+7X+7Y+7Z.
\end{aligned}
$$

For fixed v the minimum subtracts every positive coefficient. In order from zero through seven the minima are seven zeros followed by one. A tie at v = 0 leaves two minimizing right words. The other six zero minima each leave one. The free tag doubles eight pairs to sixteen row types. Every term in the loss is a single bit or a cross product, so the report fixes its total. A has total zero. Nonnegativity forces every feasible table to use only these sixteen types.

Form the matrix with one column per surviving type and one row per reported cell. The entry is one if the row type contributes to the cell. Rational elimination gives rank fifteen. Choose the remaining free multiplicity and try all integers from zero to 26. For each, solve for the pivot entries, reject negative or fractional values and recompute the original report. The accepted list consists exactly of A and B. A path must change all 26 rows at one step. This last inference uses both the two-table conclusion and disjointness.

### Controls that could have failed

We reran the exact checker and compared its output with the saved report. We then incremented one cell. The edge totals became 26 and 27, which cannot describe a common table. This is an easy test for a broken parser. A harder test exchanges opposite tags between two distinct support groups of A. It preserves the population and every individual bit total. There are four negative and four positive groups. All sixteen exchanges changed the pair report. A checker using only single-bit totals would have missed every one.

The tests are deliberately narrow. They do not test every error in the loss or establish novelty. The proof of nonnegativity and a second reading of the report definition matter as much as the saved output. The local companion contains **verify.py**, **result.json** and **controls.py**. Both scripts use only standard Python. Run them in the T26 source folder and compare the first output with the saved JSON.

## 5. Assign different questions to different readers

**The proposer** explains why a result might be true and exposes the most fragile step. **The adversarial reader** receives the statement and looks for a small failure, preferably before seeing the proposed proof. **The verifier** checks a reduced certificate and states exactly what was verified. **The editor** compares the claim to prior work and the prose to the verified statement. One person can perform these jobs in separate passes. Correlated model runs should be disclosed as such. Their number does not establish independence.

Three records show why the separation matters.

1. **Numerical estimates.** In M002-B the reported quantity was the proposed lower floor minus the approximate eigenvalue. A negative value therefore satisfies the comparison. Nearby positive residuals at three small radii disappear in the direct Bessel check at 58 and 85 digits. At contact, changing the final digits of the proposed coefficient changes the sign. State the residual definition and the parameter interval before reporting any failure.
2. **Finite evidence.** X31 gives intervals compatible with both a drop and a plateau. The next target is the equality case at three. Repeating successful walks for many larger ladders would leave that distinction untouched.
3. **Formal replay.** X33 counts 4,214 selected names and 3,777 in the matched released files. The difference of 437 belongs to later entropy work in the review record. Even a perfect replay of the selected declarations cannot choose the right headline. Supply a separate statement comparison and identify the informal bridge.

### A second example of certificate design

The first X09 draft had exact rational tests on rounded coefficients and an unresolved transfer to the analytic polynomials. The revised paper computes coefficient balls directly and uses the old idea of interlacing only to propose test points. The saved witness for a degree d polynomial is d+1 dyadic arguments. A separate evaluator checks signs by direct powers at a different precision. It accepts 336 lists and rejects 336 deliberately displaced endpoints. A reader can replace the search entirely and still check the witness. Both evaluators rely on FLINT, so a shared library error remains possible.

### A correction that changes the research question

The four-copy study X21 appeared to conflict with an earlier exclusion. Matching coefficients and character conventions exposed spaces of dimensions nine and 36 in different experiments. The next test asked which parameters can vary simultaneously. An exact calculation on eight parameters now gives a positive answer in a restricted algebra. This is why a useful correction log retains the hypotheses of an abandoned claim.

## 6. Publish a correction history before claiming a discovery

At the first writing pass, finish the argument as far as the evidence permits. If an implication is missing, name it and state the strongest conditional conclusion with that implication as a hypothesis. If an assertion is already known to be false, replace it in the current account and preserve the earlier version with a counterexample. A disclaimer alone cannot repair a false theorem.

Keep writing, verification, novelty and release as separate decisions. A private manuscript can be readable while a proof remains open. A verified proposition may be an earlier result. A new proposition may still lack permission for release. For each revision identify the changed claims, rerun their checks and revisit dependent papers. A human author should be able to explain the argument, assign credit and describe the actual use of AI before signing a public version.

The companion survey records connections among papers. A useful update to the survey is a sentence stating how a new result changes an old one. A title alone rarely reveals that an apparent advance changes the class of admissible moves or weakens a quantifier.

## 7. A prospective test of the method

The case study cannot tell us whether the procedure produces more correct mathematics per hour. Here is a study that could. Before running it, sample questions from several subjects, record familiarity and expected difficulty, and define a fixed budget of human review time and machine use. Group related questions together to prevent a solution in one arm from leaking into another. Randomize matched groups between ordinary AI-assisted drafting and the separated search and checking procedure. Give both arms the same source access and model budget. Preserve all attempts.

Use a blinded mathematical panel to judge exact statements, correctness, prior art and the usefulness of counterexamples. Resolve disagreements by recording both readings and a third assessment. Count one distinct surviving contribution per equivalent claim across the whole collection. Report ordinary expositions, corrections and new results separately. A primary outcome could be the number of independently accepted distinct results per hundred human hours. Report total hours too. Small denominators can make rates unstable.

Prespecify a second reading after a delay to count withdrawals and narrowed statements. Secondary outcomes include time to first counterexample, proportion of checks reproducible on a clean setup, cost per surviving result and proportion of failed attempts with an actionable explanation. Analyze paired differences at the level of randomized groups, with uncertainty intervals accounting for that grouping. Publish the raw counts and inconclusive comparisons. A follow-up can remove the adversarial pass alone to estimate its marginal value. None of these comparisons has yet been run here.

## 8. The smallest useful output

For a reader outside the project the most useful first page may contain just a question, one witness, one reason it works and one reason a stronger statement remains open. T26 can be read in that form. The larger archive earns its place if a second reader can locate the exact dependence that fails, repair it once and find every argument that needs another look.

**Sources.** Develin and Sullivant, [Markov bases of binary graph models](https://arxiv.org/pdf/math/0308280v1), Conjecture 3.8. HopperLabs, [When pair counts force a large move](https://math.hopperlabs.ai/results/k46/). Internal working papers M002, M031-032, T26, X31 and X33. For wider context see Terence Tao’s [views on AI and mathematics](https://teorth.github.io/tao-web/ai-views.html). This protocol is a proposal from Project Hopper Math. The writing and the checks described here used AI assistance.
