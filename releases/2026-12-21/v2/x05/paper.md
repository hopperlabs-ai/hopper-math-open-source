> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-07.md#x05).

# Sparse counting identities and linear decoding

For a design matrix A and response b, removing column j is impossible exactly when adjoining b increases the rank of the remaining design. A linear functional vanishing on the reduced span and nonzero on b is a short witness. Applying this to several identities separates the cost of a fixed dictionary from the harder question of choosing the dictionary itself.

## Which terms can we remove?

**Private reproducibility study · 21 December 2026**

The same ten terms are necessary for each of three four-bit counting identities in the dictionary tested here. The discovery program recovered all thirty coefficients from the integer arrays, with no coefficients included in its input. Removing any one column made the corresponding linear system inconsistent. Each of the thirty failed fits comes with a signed combination of eight, nine or ten observations whose feature values cancel but whose target does not.

This was a retrospective test. I had the identities before running the program on this case. The graph recovered them and checked their uniqueness. The Lean proofs of the universal counting theorem are separate. These results concern linear combinations of the specified arrays. They do not establish a shortest possible formula among different mathematical models.

## What the program saw

The data are 13 sparse signed integer arrays on a union of 748 keys. A key is a packed 11-coordinate shift in the moment vector. The population comes first, followed by the four one-bit and six pair coordinates. Coordinate zero occupies the low hexadecimal digit. An absent key has coefficient zero. Arrays give coefficients of translated counts before convolution with the original counting function. Each row of the fit compares one shift. The input contains no proposed relation or answer key.

The columns are the cone indicator mask C, five dilation masks A1 through A5, the exceptional edge and doubled length masks E and H, and the two masks V1 and V2 for denominator-three vertices. A multiplicative factor on a mask applies to all its keys. The first six columns match the values used in polynomial interpolation. The last four encode the periodic correction.

| Target | C | A1 | A2 | A3 | A4 | A5 | E | H | V1 | V2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A6 | −1 | 6 | −15 | 20 | −15 | 6 | 2 | 3 | 1 | 1 |
| A8 | −21 | 120 | −280 | 336 | −210 | 56 | 32 | 44 | 15 | 20 |
| A10 | −126 | 700 | −1575 | 1800 | −1050 | 252 | 172 | 230 | 75 | 111 |

The raw report records the input digests, inverse matrices for all three fits, every obstruction and both graph node receipts. Each fit has rank ten, denominator one and all ten coefficients fixed. In particular, exchanging the two vertex masks is invisible to A6 but changes A8 and A10. A single success on A6 could not have detected this labeling error.

## Recheck

In an isolated copy on the enrolled Graph Computer runtime, run `node study.mjs --verify` under a light Fleet allocation. [The driver](study.mjs) constructs all 33 inputs, runs graph search, checks each witness by multiplication, reruns the graph and compares the entire result with the archived report. The separate [reader](span-check.mjs) does not require the graph runtime to test a witness.

Use the proof packet for the mathematical reduction and the independent integer enumeration. The packaged graph code comes from private main commit `06902521579e41270874d1435a212216a698ae28`. The [test record](git/test-11.txt), GitHub publication and Mac Studio receipt bind this version. No installed application or production rule changed.

## Recover an identity from integer observations

Suppose an experiment records several integer features and a target. Can one
fixed rational combination of those features reproduce the target on every
recorded row? Which coefficients must every solution share? If the proposed
features leave something out, which observations expose the gap?

Use a separately reviewed digest for the inputs. Keep the source and its
description of what each observation measures. The adapter checks a finite
system of linear equations. It has no way to infer that an experiment covered
all possible observations. A universal conclusion needs a separate proof of
coverage or a reduction to those rows.

## An example

Suppose a counter reads one unit for two triangles and one unit for three
squares. Supply the columns and the counter readings as integers.

```js
import {digest} from './owners.mjs'
import {investigateSpan, verifySpan} from './span.mjs'
import {checkSpan} from './span-check.mjs'

const bytes = Buffer.from(JSON.stringify({
  schema: 'linear-span.v1',
  origin: digest('two triangle and three square calibration experiment'),
  terms: ['triangles', 'squares'],
  rows: [
    {id: 'pair', values: [2, 0], target: 1},
    {id: 'triple', values: [0, 3], target: 1},
    {id: 'together', values: [2, 3], target: 2}
  ]
}))
const pin = digest(bytes)
const report = await investigateSpan(pin, bytes)
await verifySpan(pin, bytes, report)
const witness = Buffer.from(JSON.stringify(report.witness))
console.log(checkSpan(pin, bytes, witness))
```

The identity has coefficients 3 and 2 over denominator 6. Both coefficients
are fixed. Adding a second copy of the square column lets the two square
coefficients share their sum arbitrarily, while the triangle coefficient
stays fixed. Changing the combined reading to 3 would instead give a short
obstruction. Subtract the two calibration rows from the combined row. Both
inputs disappear and one unit of target remains. No rational coefficients
can explain that difference.

## Reading the result

An `identity` gives one reduced vector of coefficients over a positive
common denominator, in the input term order. The search sets any free
coefficients to zero. The length of `basis.terms` gives the rank. The list
`fixed` gives exactly the coefficients with the same value in every
solution, including any forced zeros. A fixed nonzero value means the
corresponding term is necessary in this dictionary. Interchangeable columns
can still be necessary as a group. Adding further candidate terms can change
which coefficients are fixed.

An `obstruction` lists at most one more row than the number of terms and
a signed primitive vector of weights. The weights annihilate every feature
and leave a strictly positive target. The search stops at the first
inconsistent prefix. There is no assertion of globally shortest support.

For a candidate identity the search maintains a scaled reduced matrix by
exact integer division. Each pivot certifies another independent row and
column. The separate reader checks the claimed identity by substitution,
then multiplies the recorded inverse by the selected rows. In the pivot
columns the product must equal a positive multiple of the identity matrix.
The same product expresses every free column in the pivot columns. The
reader checks those expressions against every original row, proving the
rank upper bound. A pivot coefficient is fixed precisely when its reduced
equation contains no free column. Obstructions require only a weighted sum.
The reader never runs elimination or calls the graph runtime.

## Limits and replay

Use the enrolled environment. Supply compact UTF-8 JSON as a
Node Buffer with the exact JSON.stringify representation. Bind the raw
input and the source identified by `origin` separately with lowercase
SHA-256 digests prefixed by `sha256:`. Supply 1 to 16 distinct terms and
1 to 8,192 uniquely named rows of signed safe integers, at most 2 MiB in
total. Names start with an ASCII letter or digit and may include periods,
underscores and hyphens, up to 64 characters. Include a column of ones if
a constant term is allowed. Encode output integers as canonical decimal
strings, at most 304 digits. This covers every signed minor needed by the
search, even at the largest allowed entries. Witnesses are at most 128 KiB.

`solveSpan(pin, bytes)` produces a directly checked witness without loading
the graph runtime. The Graph Computer runs search and substitution as two
fresh nodes. `verifySpan` recomputes both and compares the exact receipt.
The independent checker can accept a different valid witness, including a
different choice of free coefficients. Keep the source, bytes, pins and
receipt together. Every witness carries `proofCredit: false`. An error
requires review. This read-only experiment has no publication or write
port.

Run `node --test span.integration.mjs` for examples, all 729 two-row
ternary cases, large determinants, tamper tests and graph replay.
