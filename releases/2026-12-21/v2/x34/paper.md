> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-23.md#x34).

# Exact search, theorem retrieval and GPU benchmarks

We compare exact exclusion, retrieval of a useful statement and accelerated scoring of a fixed batch. These operations have different outputs. A retrieved candidate must still be checked, while an exact pruning rule must preserve every feasible answer. We separate measured latency from throughput and keep the held-out failures in the comparison. The measurements are specific to the recorded hardware and workloads.

## Mathematical reasoning, GPU execution and RSI

Owner review · 21 December 2026 · Working, local study

**Use exact search when its rule applies. Keep lexical retrieval and CPU execution as defaults.** The useful results were a checked decision procedure, smaller search spaces and a narrow GPU advantage for large repeated retrieval batches. No learned model or self-edit earned automatic promotion.

| Decision | Evidence |
| --- | --- |
| Use the positive-formula comparator for its stated language | Lean proved the algorithm, including recursive pruning and witness selection. Independent evaluation agreed on 480 pairs, with 144 equivalences and 336 counterexamples. |
| Keep all eligible proposals available to the typed planner | The planner matched independent reference results on 60 long paths and 60 abstentions. Limiting search to the highest score can discard the only useful step. |
| Keep the lexical control for theorem retrieval | On 27 scorable historical targets, lexical and visible structure each recovered 28 of 56 eligible references by rank three. |
| Leave the editor unchanged | All 20 round winners on a fresh rewrite curriculum improved training and worsened selection. Inheritance never activated. |
| Reserve Metal for measured warm workloads | A checked top-one adapter gained 1.49–2.33× on two synthetic batch sizes with a resident library. It paid a substantial cold cost. |
| Simplify the mathematics before dispatch | Landmark relabeling sped up dimension 10 by 9.04× and slowed dimension 3 by about 34%. CPU won all 48 paired device comparisons. |
| Use the symbol graph for structural reuse | All 175 source documents round-tripped. Ordinary compression remained smaller and faster. |

## When a learned ranking helps mathematical search

Private experiment report · 21 December 2026

**Keep the exact method for typed chains and positive set identities. Keep lexical retrieval as the real-corpus control.** A learned ranker sometimes saved forward attempts, but it lost previously solved examples and often used more wall time. The largest gains came from recognizing the applicable rule and reusing verified work.

The measurement record includes per-method counts, test attempts, gate outcomes, history cutoffs and independent checks. All newly fitted models used original synthetic examples. No proofs, historical theorem statements, research archives, blind expedition tasks or held-out solutions entered training.

## 1. Finding premises in actual Lean history

We compared five frozen rankings on eligible earlier statements in the same module. This retrospective check used the Apache-2.0 compact project at `72fead102f663d5c7a407964a13dc0cf9d977207` represented by MathGraph at `09c051f`. We excluded the historical 200-task sample, private declarations, instances, incomplete signatures and overlapping source ranges. The controls saw anonymized, proof-free statements. The labels came from earlier references used in the proof beyond those already present in the statement, after expanding locally generated helpers.

Across 23 modules, 132 targets had an eligible pool. Of 81 targets with five or more candidates, only 27 had any eligible proof reference in that pool. These 27 targets account for 56 references from eight modules. Geometry contributes 21 of the 27 targets.

| Ranking | Useful first | Mean reciprocal rank | Mean recall at 3 | References found at 3 |
| --- | ---: | ---: | ---: | ---: |
| Visible structure v1 | 13/27 | 0.6914 | 69.81% | 28/56 |
| Lexical Jaccard | 11/27 | 0.6457 | 70.00% | 28/56 |
| Restricted native hints | 13/27 | 0.6471 | 52.96% | 24/56 |
| Most recent | 11/27 | 0.5518 | 48.89% | 20/56 |
| Seeded shuffle | 6/27 | 0.3775 | 29.07% | 13/56 |

The two leading methods tied on 25 goals at rank three and won one goal each. On pools of at least ten, each recovered 18 of 42 references. Restricting the label to direct references reverses the small macro ordering. This is a reason to retain the chosen label definition. The native baseline received signature proxies for visible constants and empty proof dependencies. This comparison cannot rank the complete native service. Independent replay matched 240 metric checks.

Retrieving a recorded premise does not show that it will complete a new proof. In particular, the large fraction of unscorable targets calls for a larger, chronologically valid pool before fitting a ranker on real problems.

## 2. Typed chains under a fixed search budget

A generated problem contains six candidate first steps and a directed context. Only the selected first step and context may be used. A successful path reaches the target within eight edges, with at least one strict edge for a strict Nat goal. The other relation families are weak Nat order, directed equality, implication and inclusion of predicates on Nat.

There were 48 training problems, 20 for selection, 20 for validation and 48 longer blind tests. The 22 relation-by-depth groups are split exclusively. Input digests and eight-round structural fingerprints identified 136 distinct rows. Local motifs recur. A fingerprint is a guard against duplication and cannot establish statistical independence. The training gate reconstructed its expected input, checked provenance, scope and rights, and refused 11 invalid variants. Each attempt records a verified directed witness or no witness within this grammar and budget.

The training problems used depths 2–4. The last panel used depths 5–6 and a fresh seed after freezing models. The small neural models each scored the six available alternatives. They used 22 visible features, a hidden width of eight, 32 epochs and 390 or 566 parameters. The graph and attention models operate across the candidate list. The input features include bounded one-, two- and three-step reverse reachability. Those are partial solver results. The early protocol wording about excluding proof features was too broad. The models were solver-assisted, with no future proof, target label or stored solution as input.

| Strategy | First choice | Within two | Total forward attempts | Median µs per problem |
| --- | ---: | ---: | ---: | ---: |
| Supplied order | 9/48 | 14/48 | 173 | 4.21 |
| Lexical overlap | 9/48 | 16/48 | 157 | 4.47 |
| Visible structure v1 | 10/48 | 19/48 | 155 | 124.27 |
| Ridge | 13/48 | 27/48 | 121 | 136.44 |
| CART | 9/48 | 14/48 | 173 | 125.56 |
| Small graph model | 17/48 | 30/48 | 111 | 148.77 |
| Attention | 16/48 | 30/48 | 113 | 152.99 |
| Averaged neural scores | 16/48 | 30/48 | 113 | 173.61 |
| Exact reverse search | 48/48 | 48/48 | 48 | 11.19 |
| Exact search plus mixture | 48/48 | 48/48 | 48 | 177.97 |

These are per-panel means followed by a median over eleven rotated trials with two warmups. Each timed run includes proposal construction and checked forward search to acceptance. The attempt count excludes reverse work inside the proposal. None of these timings includes Lean. Plain forward search could cheaply try all six alternatives and had the lowest measured wall time. Exact reverse ordering mattered when a single proposal was allowed. Its perfect first choice follows from applying a complete method within this grammar.

The frozen selection chose ridge. Its validation score was 20/20, but it lost one previously solved first choice on test while gaining four. It failed the no-loss gate. The graph model lost two and gained nine. Choosing it after seeing the panel would contaminate the comparison. The general-purpose blind reference received the first problem in each of the eight test families. It returned valid first steps and paths on all eight, tying exact search. There was no matched resource budget, tool comparison or evidence about broader language models.

**Independent ablation.** A second generator used cyclic, branching graphs with pairs of locally identical components. Fit used 320 groups, selection used 128 and test used 576 groups from 24 fresh structural families. Integrating all 720 tie orders gave 50% expected first-choice success for local features alone, then 58.33%, 66.67% and 75% with one-, two- and three-hop assistance. A fixed rule with the same certificate matched the learned result. At distances 4–6 the three-hop model fell back to 50% and Brier loss rose from 0.21250 to 0.27227. Exact reverse reachability achieved 100%. The bounded solver accounts for the observed advantage. See [the original experiment](reach/experiment.mjs) and [independent reconstruction](reach/verify.mjs).

**Independent search checks.** The landed chain planner was frozen before generating 120 additional cases. Five relations crossed six positive and six negative structures with two variants, at depths 7–14. The negative families included dependency cycles, a second required proposal, an absent edge, hidden support, dependence on the goal, and an insufficient step budget. Separate fixed-point and layered forward calculations agreed on all 60 shortest witnesses and 60 abstentions. All 1,704 tampered results or requests were refused. One plan and four checks on the 24-case timing subset took 453.70 µs with repeated validation and 103.32 µs with a prepared snapshot, including preparation. The latter won 11 of 11 pairs.

The [48 ranking theorems](proofs/ranking/Replay.lean) use the supplied hypotheses. The [60 longer-path theorems](proofs/stress/Replay.lean) use only traversed premises. All are conditional. A rejected path is never evidence that the mathematical claim is false. The coordinator also reported a separately frozen eight-family trial with 65 reachable and 31 unreachable cases. A top-one filter found 17 shortest witnesses while the full proposal set found 65. Both abstained on the other 31. This external-to-the-study result remains under the coordinator’s custody and is excluded from the totals and training here.

## 3. A graph transformer with a known limit

For a formula E containing a single x, constants 2 and 3, addition and multiplication, ask whether E(x+1) equals E(x)+1 on natural numbers. Every expression is affine in x. An addition on the path from x leaves the slope unchanged. Multiplication by a constant subtree increases it by a factor of at least two. Thus the exact answer is determined by the ancestors of x.

The six transformer fits used two blocks, three heads, width 12, and 2,689 parameters each. Three initializations were shared by global and graph-masked attention. Each ran 40 full-batch AdamW updates with five selection checkpoints. The 48 training, 16 selection and 64 blind-test unordered shapes are disjoint. Each test shape supplies two expressions with the same bag, immediate neighborhood and different labels.

| Method | Correct out of 128 | Median ms per warm batch |
| --- | ---: | ---: |
| Bag and immediate neighbors | 64 | 0.31 |
| Global ensemble | 89 | 23.27 |
| Graph-masked ensemble | 96 | 25.87 |
| Two-ancestor rule | 96 | 0.28 |
| Exact path rule | 128 | 0.26 |

The masked model reads the x node after two rounds of neighbor communication. When the distinguishing operation lies three edges away, both members of each matched pair have indistinguishable local evidence at the readout. Every model scored 32/64 at that distance. The full path rule scored 64/64.

A clean replay reproduced the six fitted parameter arrays, all selection curves, the test cases and predictions. Independent NumPy evaluation matched 768 probabilities within 2.23 × 10⁻¹⁶. The original training phase took 4.06 s with about 325 MB peak resident memory on one Studio CPU thread. Warm timing excludes graph construction and interpreter startup. Source and replay and receipt are included without weights.

## 4. Counterexample selection

Each problem offers six formulas with equal variable bags. One is pointwise equivalent to a target, the others admit a separating membership assignment. The curriculum greedily chose eight probes on 40 original five-variable problems. Selection, validation and test used 24 six-variable, 24 seven-variable and 48 eight-variable groups, respectively. All 136 groups had distinct input and target truth signatures. The test generator was seeded only after the program was frozen.

| Method | First choice | Refutations found out of 240 | Subsequent full candidate checks | Median screening µs |
| --- | ---: | ---: | ---: | ---: |
| Bag tie order | 5/48 | 0 | 167 | — |
| First eight masks | 13/48 | 83 | 126 | 5.05 |
| Uniform eight | 33/48 | 188 | 74 | 15.42 |
| Fixed stripes | 29/48 | 184 | 79 | 4.93 |
| Learned probes | 36/48 | 210 | 66 | 3.90 |
| Exact minimal supports | 48/48 | 240 | 48 | 18.21 |

Uniform sampling includes shuffle time. Screening clocks exclude the subsequent independent checks. The learned policy had fewer first choices than stripes on selection, 19 versus 20. It also lost some prior successes. It failed the fixed gate despite its higher test total. A failed probe can refute equality, but eight successful probes can never certify it in this setting.

The [288 case-specific proofs](proofs/laws/Replay.lean) cover 48 universal Boolean identities and 240 explicit refutations. A separate general proof and executable comparator now cover the whole positive formula grammar.

## 5. Controlled recursive improvement

The first replay-editor study formed all internal lessons from the 48 training problems. Initial training and selection errors were already zero, so the gate had no room to improve. Initial, reset and inherited variants each selected 9/48 correctly on the longer panel.

A second study made the gate consequential. Four starts, five rounds and four proposals per round targeted the choice of a nested integer simplification with maximal weighted savings. A correct top choice maximizes a fixed count of operations with weights 1 for addition or subtraction and 3 for multiplication. Size groups and feature menus were isolated. Ties were excluded. Every round winner cut training errors from 33/96 to 24–25/96 and raised selection errors from 27/96 to 37–39/96. Zero of the 20 round winners passed both conditions.

Initial, reset and inherited variants tied at 36.44% validation loss and 36.32% test loss. There were 122 validation and 247 test cases, each evaluated by 24 correlated fits. The latter yielded 2,153 misses over 5,928 decisions. The fixed largest-expression heuristic missed 112/247, and first-choice missed 177/247. All 13,824 finite arithmetic checks matched. Model traces and held-out outcomes replayed. This demonstrates a useful rejection gate. Because no edit survived, it leaves inheritance unresolved.

Keep the initial editor and baseline model versions available. The immutable gate, exact checker, split authority, rollback and resource budget must stay outside any proposed editor. Do not fit on this report, the supplied generated proofs, the exposed panels or the coordinator’s independent cases.

## When the GPU earns its setup cost

Private execution study · 21 December 2026

**Start on CPU.** The repeatable GPU win was warm top-one retrieval over a resident matrix of 4,096 candidates and 1,024 features. For the finite mathematical problem, the largest improvement came from symmetry. Its optimized CPU solver won all 48 follow-up timing pairs against the GPU-assisted pipeline.

## 1. Compute policy by operation

| Workload | Evidence | Suggested choice |
| --- | --- | --- |
| Small exact signed scores | No changing-input WebGPU win in 90 timed pairs | Direct CPU or an immutable prepared matrix |
| Repeated sparse rows | Posting lists won 109/120 pairs at 8 active features of 128 | Profile a sparse index for repeated queries |
| Fully dense rows | Posting lists won 2/120 pairs at 128 active features of 128 | Dense matrix |
| Full materialized score matrix | MLX Metal missed the gate on all six shapes in both runs | NumPy for the measured shapes |
| Top-one with a large resident library | Both qualifying batch sizes won every repeated warm comparison | Opt-in MLX Metal only after admission, profiling and exact checks |
| Small Boolean programs | Sharing, selective recomputation and packed evaluation all helped | Prepare a CPU plan when it will be reused |
| Four landmarks on a binary cube | Additional symmetry improved d = 10 by 9.04× and slowed d = 3 | Use direct enumeration for tiny cases and test symmetry for larger ones |

These recommendations are experimental. They do not alter automatic routing, the Graph Computer engine or any existing model release. Read timing and hardware data with the Boolean and finite records.

## 2. Three distinct score workloads

**Graph Computer.** Two Studio runs used the final committed integer adapter. The WebGPU binding was a local, untracked release whose manifest SHA-256 was `429094e30e24a6e5271bc90622558cf5b865b2d5ab37ac8d408837dd3bc29017`. Six constituent digests were checked before and after execution. The adapter reported Apple M2 Ultra without fallback. Across 144 calls, 332,208 signed result words agreed. Every changing-input GPU call includes the engine's CPU verification. An additional independent comparison and receipt replay ran outside the clock. This measures the existing service path, including its safety costs.

At 32 queries, 64 features and 127 candidates, direct CPU medians were 0.911 and 0.815 ms. WebGPU took 17.451 and 17.113 ms. With an identical immutable packet, copying cached CPU results took 0.005 ms versus 14.564 and 13.617 ms for the resident GPU route. A cached answer is eligible only while the content, order, authority and provenance remain unchanged. Receipt replay confirms consistency with an independent CPU result and does not attest hardware execution.

**Prepared CPU.** Validate candidates once and compare dense columns with postings of nonzero feature indices. Each call validates fresh queries and materializes its answer. The sparse choice passed seven of eight run-and-shape gates at 8/128 active features and none of eight with dense inputs. The repeated runs compared 544 matrices containing 1,139,952 words with no mismatch. This favors explicit layout selection and invalidation over a universal heuristic.

**Native MLX.** The complete host-score experiment used synthetic signed integers from −3 to 3 stored as float32. Each run checked 25,051,464 scores against an integer reference. At shapes from 1 × 32 × 63 to 256 × 256 × 1,024, downloading all scores failed the speed criterion on every shape. Reported dimensions always mean queries × features × candidates.

A different request retained the candidate matrix and returned just the first maximal ID for each query. Both NumPy and MLX received changing inputs. The clock includes conversion, dot product, argmax, synchronization and materialization on the host. A separate full float64 reference selected the correct ID, including ties. All 38,052 query results agreed, including 624 tied rows. A bounded dot product has absolute partial sums at most 9 × 1,024 = 9,216 here. These results do not transfer to arbitrary embeddings, unbounded integers or an approximate nearest-neighbor index.

The frozen gate required at least 12 of 15 paired wins and at least 10% lower median and empirical 95th percentile than both CPU routes, repeated across two seeds. With 15 samples the empirical 95th percentile is the observed maximum. These are screening measurements with no production tail guarantee. Only the batches of 128 and 512 queries against 4,096 candidates and 1,024 features passed consistently. At 256 × 512 × 2,048, one median improved but the other regressed. The lower-level kernel alone showed 1.94–4.16× at the two qualifying sizes.

## The cost of a usable response

A second implementation checks the scope token, dimensions, type and bounds, returns stable IDs, and recomputes the selected scores as integers. Scoring the chosen ID alone cannot establish that it was maximal. Qualification therefore compares the full result against an independent reference.

| Queries | Warm NumPy median across runs | Warm MLX Metal median across runs | Range of paired median ratios |
| ---: | ---: | ---: | ---: |
| 128 | 1.744–2.052 ms | 1.124–1.179 ms | 1.49–1.81× |
| 512 | 4.190–4.406 ms | 1.862–1.978 ms | 2.16–2.33× |

Two seeds crossed with two sizes and two executions yielded 120 timed pairs. MLX Metal won each pair. The replay used the same inputs. Count 23,040 generated query rows once, including 321 tied rows. Each execution also ran 16 negative controls. The performance observation is limited to the tested device, package versions, shapes and input distributions.

For the first library in each fresh process, setup took 49.62–52.54 ms for Metal and 8.57–8.94 ms for NumPy. The first 128-query call took 24.46–24.56 ms for Metal and 3.17–3.47 ms for NumPy. A one-off batch pays that difference. A warm throughput advantage alone is insufficient for an interactive cold request. During reuse, bind the matrix, row order, feature version and authorization. Invalidate the index at any change. Retain CPU as the rollback path.

## 3. Exact Boolean batches

The 48 retired eight-variable tasks were compiled into 48 RuleBundles with six outputs. All 256 complete assignments were evaluated per bundle. The pinned native release agreed on 73,728 output cells with the separate evaluator. Three altered receipt sets, with changed order, missing data or duplication, were rejected. Native execution took 26.97 ms per bundle at the median. The full run took 1.575 seconds, including setup, verification and additional replay.

The next experiment compiled the same complete Boolean facts into a narrow evaluation plan. It accepts only the eight input atoms, conjunction, disjunction and equality with the prescribed arities. Commutative subexpressions are keyed by their operation and unordered pair of child identifiers. The transitive support of a node is the union of the input sets of its children.

| Prepared CPU evaluation of all 48 plans | Operations in one pass | Median after two warmups |
| --- | ---: | ---: |
| Scalar, repeated expressions | 1,377,792 scalar | 2.680 ms |
| Shared scalar evaluation | 790,528 scalar | 1.603 ms |
| Incremental evaluation in Gray order | 426,549 scalar | 1.076 ms |
| Shared 32-way packed masks | 24,704 word operations | 0.527 ms |
| Generic Graph Computer CPU packet | 790,528 logical cells | 20.828 ms |

Sharing reduced the compiled count from 5,382 operations to 3,088. Gray traversal changes one input at a time. If a node's transitive support excludes that input, its value is unchanged. Packed evaluation computes 32 assignments per word and expands the results back to individual cells. The word-operation count and scalar count have different units.

Plan setup across variants took 9.61 ms once. Eleven rotated timing passes followed two warmups. Every cell was compared against the native ledger outside each clock. The packed pass was 5.08× faster than the scalar reference. The native service performs additional compilation, input checks and receipt work. Its times are reported separately. The first eight preselected GPU packets also agreed on 12,288 bits and passed independent CPU receipt replay. These results give no license to substitute the specialized plan for general FactGraph semantics involving missing, unknown, scoped or non-Boolean facts.

## 4. Four ordered landmarks

For four distinct landmarks in the binary cube of dimension d, each query point returns its ordered tuple of four Hamming distances. Maximize the number of different tuples. This came from an existing Hopper research question and was isolated from model fitting. No source manuscript is included.

Translate every landmark and query by the first landmark. All distances remain unchanged, and the first landmark becomes zero. Each coordinate is now one of eight column types. Sorting the columns only permutes query coordinates. The control enumerates every valid multiset of columns after these transformations.

A further reduction uses the 24 permutations of the landmark labels. After each relabeling, translate by the new first landmark and sort the coordinates again. This permutes components of the answer and preserves their number. Count the distinct resulting multisets in the orbit, r. For column counts c₀,…,c₇, the number of original ordered choices represented is

**2ᵈ × r × d! / (c₀! ··· c₇!).**

Translation supplies 2ᵈ choices, and every relabeling permutes the eight types so the multinomial factor stays constant. Stabilizers can make r smaller than 24. The sum of all weights equals n(n−1)(n−2)(n−3) for n = 2ᵈ. This guards against dropping orders or counting a representative twice.

| d | Maximum | Valid multisets | Orbits | Control µs | With relabeling µs | Faster pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 8 | 38 | 6 | 42.8 | 57.3 | 3/11 |
| 4 | 16 | 169 | 19 | 47.7 | 36.7 | 11/11 |
| 5 | 32 | 516 | 47 | 218.1 | 125.9 | 10/11 |
| 6 | 56 | 1,283 | 103 | 432.9 | 286.3 | 11/11 |
| 7 | 94 | 2,794 | 203 | 1,658.1 | 646.0 | 11/11 |
| 8 | 153 | 5,538 | 373 | 5,911.2 | 1,512.2 | 11/11 |
| 9 | 212 | 10,224 | 649 | 20,322.5 | 3,171.7 | 11/11 |
| 10 | 292 | 17,847 | 1,079 | 66,865.4 | 7,399.0 | 11/11 |

The [orbit solver](orbits/solve.mjs) and independent [column recurrence](orbits/landmark-reference.mjs) matched all 227 histogram cells. The latter extends each partial distance tuple by either the next column or its complement. Sixteen maximizing witnesses were separately verified. The 9.04× speedup at d = 10 includes the cost of building the quotient. At d = 3 the same method took about 34% longer. This result is finite, with no claim of a new general theorem.

The GPU version computed the distance table using signed dot products. CPU code still enumerated configurations and counted distinct answers. The first trial ran the GPU before the CPU. A second, pre-pinned comparison balanced order, with one warmup and six pairs per dimension. It checked 4,462,192 distance words including warmups and agreed on all histogram digests. At d = 10 the Deno CPU median was 9.217 ms. The GPU-assisted median was 95.521 ms before extra replay and 200.916 ms including replay and independent checks. The CPU won every pair. These Deno clocks and the earlier Node CPU table measure distinct runs.

The findings support mathematical reduction, prepared state and operation-specific measurement. No discovery-per-GPU-hour or monetary savings estimate is justified by these finite checks.
