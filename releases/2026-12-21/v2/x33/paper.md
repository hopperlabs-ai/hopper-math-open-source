> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-23.md#x33).

# Formal replay and theorem selection across four studies

An exported declaration can be verified, belong to a later revision and fail to express the paper’s headline all at once. We reconstruct a four-study count by joining target names to released module contents, then give two controls for testing the interpretation.

## 1. What was counted

Fix a source revision and an environment. For each selected declaration record its qualified name, module, normalized type, dependency set and checker outcome. Use exact source bytes for the comparison to the release. A name match alone permits a changed type. An identical file in a different imported environment can still mean something different, so archive imports and the toolchain too.

| Study | Selected names | In matched files | Outside |
|---|---:|---:|---:|
| Annulus | 1467 | 1467 | 0 |
| Entropy | 699 | 262 | 437 |
| Surface | 919 | 919 | 0 |
| Width | 1129 | 1129 | 0 |
| Total | 4214 | 3777 | 437 |

The private four-study review, revision 4, records 44 modules, 14 byte-matched files and 4214 Nanoda targets. It assigns the 437 unmatched names to later entropy work. The arithmetic checks independently by subtraction within each row. The comparison says nothing adverse about the mathematical truth of the later work. It limits what a reader of the earlier edition can recover.

## 2. Dependence and selection

Suppose targets A and B both invoke C and C invokes D. The union of their reflexive dependency closures has four members. Summing the two closure sizes gives six. To reproduce a count, walk backwards once from all roots and add each revision-qualified declaration to a visited set at first encounter. Record axioms separately. The review reports 55 selected names without axioms and the remaining uses within propositional extensionality, quotient soundness and classical choice. This is a statement about the selected list.

## 3. Controls for meaning

First replace one file by a later revision retaining a target name. The digest join should fail. Next replace a headline by the same conclusion with an extra hypothesis that implies it. A kernel may accept the easier statement. A separate comparison of quantified variables, domains, assumptions and conclusion must reject its use for the original headline. Both tests should be run on disposable copies.

In the annulus example a theorem about a trial space still needs its interpretation for the spectral problem. In entropy the mean and correlation restrictions are part of the claim. Record each such bridge as an explicit obligation with a reviewer. An export count is useful for reproducibility and unsuitable as a count of discoveries.

## 4. Limitations

The figures are transcribed from the research review and its proof index. No new kernel execution is claimed in this edition. Repeat the source join, pin imports, inspect the chosen roots, exercise both controls and retain a statement comparison before describing a printed result as formally verified.
