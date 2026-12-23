> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x28).

# Repeated reads in oblivious branching programs

An oblivious program fixes its reading schedule before the input. A restriction that leaves large sets on two sides and few alternations turns each crossing into a width bottleneck. We combine the corrected separation and determinant arguments with the uniform construction. The read budget counts repeated appearances, even when adjacent reads are collapsed in the communication argument.

## Repeated reads in an oblivious branching program

**What survives repetition?** In a fixed sequence of at most $kP$ reads of $P$ named variables, one can retain at least $P/(8\cdot 2^k)$ variables on each of two sides while switching sides at most $4k^2$ times, for $P\ge 8\cdot 2^k$. The omitted variables can be fixed. The rank across the two sides is then at most $w^{4k^2}$ for a width-$w$ matrix product. The program may choose its sequence after seeing the instance.

The paper has four parts, and each part numbers its own sections. The first part proves the separation lemma and its rank consequence. The second builds a sparse determinant that needs wide programs. The third gives one family of formulas for many read budgets. The fourth part goes through the first three again step by step, sharpens their constants and adds two theorems on formulas of linear size, Theorem K and Theorem KU. It calls the first three parts Separation, Determinant and Uniform.

Two unpublished notes of this project are used and are not reproduced. The first, called Certificates below, extends a guarded selector argument for proof certificates to repeated reads; its model and its results are stated in §4 of the fourth part. The second, called the restriction review below, is a review of the every-order bound of X27 by a separate AI reader. It supplies the guarded base formulas, the explicit selector lists and the case of a fixed number of orders. X27 calls it the independent review and summarizes its explicit construction under L6′.

## Earlier work and distinctions

Alon and Maass, Lemma 2.1 obtain a common order type for every cross pair in subsets of two preassigned groups when every variable occurs exactly $k$ times. The fraction guaranteed in each group is $2^{-(2k-1)}$. Our side-switch condition is weaker and allows more switches. [Anderson, Forbes, Saptharishi, Shpilka and Volk, Theorem 4.3](https://arxiv.org/pdf/1511.07136#page=19) control evaluation dimension by $w^{2k}$ while omitting at most one tenth of the variables and retaining at least $P/k^{O(k)}$ on the smaller side. Our application allows a large omitted set. [Hakoniemi, Limaye and Tzameret](https://arxiv.org/abs/2605.04544) provide the read-once IPS context. The graphs use Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2.

## Checks

* The program `controls.py` runs the deterministic choice of the two sets on 28 words and confirms the sizes and the switch bound. For the determinant with four data variables it evaluates 1,440 Boolean determinants and makes 144 rank checks over the fields with 2, 3 and 5 elements, half of them with one return connector deleted, which halves the rank. It also checks 512 selector assignments, including repeated neighbors and surplus codes. Its output is `controls.json`.
* The program `budgets.py` checks the parameter inequalities of the third part at 256 levels and 1,024 square pools, all 2,047 guard chains through length eleven with forced endpoints and 5,460 chunk mismatch tests. It also computes, for $2\le P\le9$ and every word of length at most $P$ in $P$ variables, the largest size that both of two disjoint sets can have with at most one switch; the least value over all words is $\lfloor(P+1)/3\rfloor$. Finally it checks 1,070 finite occupancy inequalities that belong to the unpublished bounds on switches quoted under Question Q4 in the fourth part. It does not instantiate the enormous asymptotic CNFs. Its output is `budgets.json`.
* The program `shallow.py` belongs to a related construction that is not in this paper, a product of sums of quartic terms with a width bound of the same order. It compares two rank algorithms on 3,318 cut–field pairs and tests every invertible two-by-two matrix over four small prime fields. Some invertible bases lose Boolean rank. The unpublished proof for that construction accounts for this. Its output is `shallow.json`.

The three programs and their saved outputs are in the folder `files`. Each uses only the Python standard library, takes no input and prints exactly its saved output.

## Separating two sets in a short sequence of variable reads

Consider a sequence of at most $kP$ occurrences from a named pool of $P$ variables, where $k\ge1$ is an integer. A variable may occur arbitrarily often. Some may be absent. Keep only two disjoint sets $L,R$ of variables and delete all other occurrences. A switch is a change of side between consecutive remaining occurrences.

**Lemma.** If $P\ge 8\cdot 2^k$, one can choose
$$
       |L|,|R|\ \ge\ \frac{P}{8\cdot 2^k},\qquad
       \text{switches}\ \le\ 4k^2 .
$$
Any subsets of the selected sets preserve the switch bound. So does deletion of further occurrences.

The starting point is [Anderson, Forbes, Saptharishi, Shpilka and Volk, Theorem 4.3](https://arxiv.org/pdf/1511.07136#page=19). Their common-block argument keeps the omitted set small. Here the application can fix all unselected variables, even a very large fraction. That permits two different families of block patterns. The change is to average a product of counts and to charge it against their sum. The following proof also handles an average bound on the number of reads.

## 1. Reduce to a bounded number of reads without losing a factor of k

Let $d_i$ be the number of occurrences of variable $i$, and $M_j$ the number with $d_i\le j$. Then
$$
 \sum_{j=0}^k M_j=\sum_{i=1}^P(k+1-d_i)_+ \ \ge\ P .
$$
Some $j\le k$ therefore has $M_j2^{-j}\ge P/(2^{k+1}-1)$, by comparison with the sum of $2^j$. Keep those $M=M_j$ variables. If $j=0$, split the absent variables into two sets of sizes differing by at most one. The hypothesis guarantees at least four such variables in this case. Otherwise continue with $j\ge1$.

## 2. Two colors suffice

Partition the remaining word into consecutive blocks of length $\max(1,\lfloor M/(2j)\rfloor)$, except possibly for a shorter last block. There are at most $4j^2$ blocks. For $M\ge 2j$ use $\lfloor M/(2j)\rfloor\ge M/(4j)$. For smaller $M$ use singletons.

For each variable take the set of blocks it meets. Pad that set to size $j$ using **private** dummy indices, different for every variable and position. At least $M^2/2$ ordered pairs of these sets are disjoint. Indeed if $M\ge 2j$, a nonempty original incidence set meets the sets of at most $j\lfloor M/(2j)\rfloor$ variables, including itself. An absent variable only intersects itself after padding. With singleton blocks only self-intersections are possible.

Color the real and dummy indices independently red or blue with equal probability. Let $X$ count variables whose whole set is red and $Y$ count those whose whole set is blue. Put $\mu=M2^{-j}$. Then
$$
 \mathbb E X=\mathbb E Y=\mu,\qquad
 \mathbb E XY\ge \tfrac12 M^2 4^{-j}=\tfrac12\mu^2 .
$$
These inequalities do not require independence among different red events. Only disjoint red-blue pairs contribute. Some coloring with $X+Y>0$ satisfies
$$
 \frac{XY}{X+Y}\ \ge\ \frac{\mathbb E XY}{\mathbb E(X+Y)}
                 \ \ge\ \mu/4 .
$$
This follows by averaging the quotient with weights $X+Y$. Its value is bounded above by $\min(X,Y)$. Use the two monochromatic sets as $L,R$. Because $j>0$ they are disjoint. Each original block contributes at most one side after deletion, proving the switch bound. Finally $\mu/4\ge P/(4(2^{k+1}-1))>P/(8\cdot 2^k)$.

For a deterministic choice take any rational $a$ strictly between $P/(8\cdot2^k)$ and $\mu/4$. The initial expectation of $XY-a(X+Y)$ is strictly positive. Fix colors successively so this expectation does not decrease. The final value forces $X+Y>0$ and both counts exceed the required size. Each conditional expectation is a sum over variables and ordered pairs of explicit dyadic probabilities. This gives a deterministic polynomial-time choice in the word and pool sizes.

## 3. A limit of this separation argument

For $T=4k^2$ and $P2^{-k}\gg T\log(kP)$, some word consisting of $k$ successive permutations admits no such split with both sizes at least $2P2^{-k}$ and at most $T$ switches. Here $\gg$ means a sufficiently large absolute constant times the right side. This establishes the scale of attainable **set sizes**. It does not give an algorithm for computing polynomials.

Draw the permutations independently and uniformly. Consider a fixed two-coloring of the $kP$ positions with at most $T$ switches. Write $a_i$ for the fraction of red positions in permutation $i$. At least one color has product of fractions at most $2^{-k}$ because $\prod_i a_i(1-a_i)\le4^{-k}$. For that color write $Z$ for the number of variables having all occurrences in that color. A given $s$-set of variables is counted with probability at most $(2^{-k})^s$, by sampling without replacement in each permutation. Hence, with $\lambda=P2^{-k}$,
$$
   \mathbb E 2^Z=\sum_{s\ge0}\mathbb E\binom Zs
   \le(1+2^{-k})^P\le e^\lambda,\qquad
   \Pr(Z\ge2\lambda)\le e^{-(2\log2-1)\lambda}.
$$
There are at most $2\sum_{i=0}^T\binom{kP-1}{i}$ colorings. The union bound is below one under the stated condition. Any split after deletions extends to such a position coloring by continuing a color across deleted positions without adding switches. This proves the assertion.

## 4. A rank consequence

An oblivious algebraic branching program is a product of compatible matrices with one input variable per layer, giving a scalar output. Let $w$ be its maximum internal dimension, at least one. After fixing all variables outside $L,R$ to constants, combine consecutive matrices from the same side, absorbing constant matrices. Expanding each of at most $4k^2$ connecting indices gives at most $w^{4k^2}$ products of a function of $L$ and a function of $R$. This bounds the rank of the Boolean evaluation matrix over any field. Repetitions within a side do not affect the proof. The same bound holds for every subsequence of the original word, with constant insertions.

This statement concerns a fixed sequence of layers. It does not give a uniform cut for arbitrarily many unrelated sequences. A shared sequence containing the words as subsequences, or their concatenation if the total number of occurrences fits, suffices.

## A sparse determinant with high rank on any two chosen sets

This revision corrects the logarithmic subtraction in the polynomial-width corollary. The bound (1), construction and proof are unchanged.

This consequence of the two-color lemma is independent of the ideal-proof argument. There is an explicit family of multilinear polynomials with $P$ data variables and $O(P)$ control variables, given by determinants of sparse matrices of order $O(P)$. Over **every field**, an oblivious algebraic branching program agreeing with the polynomial on all Boolean inputs, using at most $kP$ reads of the data variables in total, has
$$
        \log_2 w\ \ge\ \frac{P}{32\cdot 2^k k^2}
        \qquad (k\ge1,\ P\ge 8\cdot 2^k).                         \qquad(\text{1})
$$
The program may read the controls arbitrarily often. At $k\le(1-\eta)\log_2 P$ for fixed $0<\eta<1$ this gives $\log_2 w=\Omega(P^\eta/\log^2 P)$. The same family works for all these $k$. Thus polynomial width requires at least $\log_2 P-3\log_2\log_2 P-O(1)$ reads per data variable **on average**. Take the ceiling of the actual average for (1), using at least one. Since $\log_2 w=O(\log P)$, (1) requires $2^k k^2=\Omega(P/\log P)$. For $k\le\log_2P$ this gives $2^k=\Omega(P/(\log P)^3)$. If the ceiling exceeds $\log_2 P-3$, the last assertion already holds. This is a statement about oblivious programs with a single sequence of layer variables.

## 1. Build the matrix

Take a directed acyclic superconcentrator with $P$ distinct inputs $a_i$ and $P$ distinct outputs $b_i$. This means that for any two same-sized subsets of inputs and outputs it contains vertex-disjoint directed paths joining them in some bijection. Use one copy and a second, disjoint copy with all edges reversed and vertices primed. Give each $i$ a pair of fresh vertices $u_i,v_i$ and an arc $u_i\to v_i$ labeled $x_i$. Include the following four arcs for every $i$:
$$
       v_i\to a_i,\qquad b_i\to u_i,\qquad
       v_i\to b'_i,\qquad a'_i\to u_i .
$$
Give every edge other than the data arcs its own distinct indeterminate $z_e$, including internal edges of both copies. With $A$ the weighted adjacency matrix (parallel entries summed), set
$$
                           F_P(x,z)=\det(I-A).
$$
Each variable occurs in a single entry, linearly. Hence the polynomial is multilinear, and linear graph size gives the asserted bounds. This is an ordinary sparse determinant. One can use the division-free determinant construction of Mahajan and Vinay for efficient general computation.

## 2. A restriction with full Boolean rank

For disjoint data sets $L,R$ of equal size $m$, take the disjoint paths from the inputs indexed by $L$ to the outputs indexed by $R$. Write $\pi:L\to R$ for the resulting bijection. Use those paths in the first copy and their exact reversals in the second. Set the controls of those paths and only the connecting arcs they need to one. All other controls are zero. Set unused data variables to zero.

For each $i\in L$, follow its data arc into $a_i$, the first path to $b_{\pi(i)}$, the data arc of $\pi(i)$, the reversed path from $b'_{\pi(i)}$ to $a'_i$ and the connector back to $u_i$. These cycles are vertex-disjoint because the copies are separate, the paths were disjoint, and $L,R$ are disjoint. No other nonzero arcs remain outside this description. Each cycle contributes one minus the product of its labels in the determinant expansion, irrespective of its length. Therefore
$$
                   F_P|_\rho=\prod_{i\in L}(1-x_i x_{\pi(i)}).
$$
Its Boolean value matrix in the two sets is, up to ordering, the $m$-fold tensor power of
$$
                   \begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$
The rank is $2^m$ in every characteristic, also when the field has two elements. This uses only Boolean inputs.

Apply the separation lemma to the read sequence on the data variables, dropping the other layers temporarily. Trim the two sets to equal size $m\ge P/(8\cdot2^k)$ and choose the control values as above. The control and unused layers now contribute constant matrices. The lemma's rank bound gives $w^{4k^2}\ge 2^m$, proving (1). No union bound over possible programs or choice of a common matching for different cuts is needed.

## 3. One explicit linear network

Linear superconcentrators are classical. See [Better expanders and superconcentrators](https://doi.org/10.1016/0196-6774(87)90014-9). Here is a direct construction for clarity, using the expander of Hoory, Linial and Wigderson named under Earlier work.

Start at $P=4^s$, so all recursive sizes are squares. On the index set take the lazy walk on the eight-regular graph of Construction 8.1 and Theorem 8.2. Put $T=(I+A_0/8)/2$ for its adjacency matrix $A_0$. The norm off constants is bounded by $(8+5\sqrt2)/16<1$. Choose a fixed power $B=T^l$ with nonconstant norm below $1/16$. Its support as a bipartite graph has constant degree at most $16^l$. Work over the reals to prove its combinatorial properties.

* Any two sets of size at least $P/8$ are joined. Indeed the walk mass between $S,U$ is at least $|S||U|/P-\sqrt{|S||U|}/16>0$.
* If $0<|S|\le P/8$, its neighborhood has size at least $4|S|$. Cauchy–Schwarz on the support of $B1_S$ gives
$$
     |N(S)|\ge\frac{|S|^2}{\|B1_S\|_2^2}
        \ge\frac{|S|}{|S|/P+1/256}\ge4|S|.
$$
The same holds on the other side by symmetry. Group the output indices in fours. The graph to groups then meets Hall's condition on every input subset of size at most $P/8$.

Use a direct copy of the bipartite support from external inputs to external outputs. In parallel, use the grouped graph to link external inputs to a recursive network on $P/4$ ports, and use its transpose to link that network's outputs to the external outputs. All internal vertices are fresh. For two equally sized requested sets, first take any maximal matching by the direct edges. Equal numbers remain on both sides and that number is less than $P/8$, since no edge goes between the leftovers. Inject each leftover set into the relevant ports by Hall, then use the recursive routing between the two port sets. The direct paths and recursive paths use disjoint ends and interiors. The base at $P=1$ is a single edge. The recurrence for edges and vertices is $S(P)\le S(P/4)+O(P)$. For any other $P$, construct at the next power of four and retain the first $P$ ports at each end. Extra ports may stay unused. The implicit constant is large and the support can always be computed by polynomial-time matrix operations.

## 4. A separate depth-three comparison

For the **original** polynomial of [Anderson et al., equation (4.1)](https://arxiv.org/pdf/1511.07136#page=18),
$$
 Q_n(x,y,z)=\sum_{i=0}^{n-1}z_i\prod_{a=0}^{n-1}(x_a+y_{a+i\bmod n}),
$$
the two-color calculation also gives a direct bound
$$
           \log_2 w\ \ge\ \frac{n}{16\cdot4^k k^2}
$$
for a program reading **each** data variable at most $k$ times, assuming $n\ge2k$. Ignore control reads and divide the at most $2kn$ remaining occurrences into blocks of length $\lfloor n/(2k)\rfloor$, at most $8k^2$ blocks. Pad every incidence set to size $k$ with private dummy indices. For each $x_a$ at most $n/2$ of the $y_b$ meet one of its blocks. Thus the expected number of ordered pairs $(x_a,y_b)$ with all-red first set and all-blue second set is at least $n^2/(2\cdot4^k)$. Some coloring achieves this. The $n$ cyclic matchings partition the pairs, so some matching contains at least $n/(2\cdot4^k)$ selected pairs. Fix the $z$'s to choose that matching. For all other pairs of the matching set the two variables to zero and one respectively. The remaining product has Boolean rank two per pair, using the matrix with rows $(0,1),(1,2)$ of determinant $-1$. The switch bound gives the result. This proof uses only the chosen pairs and allows a large deleted set.

The determinant construction avoids the extra matching loss by selecting the matching after the cut using auxiliary control variables. It has a different circuit description from $Q_n$. No claim of priority, formal status or an unrestricted branching-program lower bound is made.

## One family for many read budgets

We keep the model, the field-independent guarded base and the rank proof of the unpublished note Certificates. Two further constructions remove the dependence of the input family on a preselected read bound. All conclusions here are restricted to the stated oblivious models and rely on the marked inputs. The letter $N$ counts Boolean variables.

* **A shared pool.** One explicit constant-width CNF family with polynomially many clauses, $P$ distinguished pool variables and $N=\Theta(P)$ variables in total works simultaneously for all integer $1\le k\le \log_2 P-C_0$. If the coefficient sequences on the pool are subsequences of a word of length at most $kP$, then over every field
$$
                 \log_2 w \ \ge\ c_0 P/(2^k k^2).                     \qquad(\text{1})
$$
Here $C_0,c_0>0$ are absolute constants. A single polynomial-width oblivious IPS certificate linear in the placeholders must read pool variables at least $P(\log_2P-3\log_2\log_2P-O(1))$ times altogether. In particular its length is $\Omega(N\log N)$.
* **Separate pools.** A second explicit family has constant-width clauses and only $O(N)$ clauses. For some constant $B>0$ it has $\log_2 w\ge c_1 N/(2^{Bk}k^2)$ for all $1\le k\le c_2\log_2 N$ in the **individual read-$k$** model with one shared word. Thus this one family requires exponential width for every fixed read bound, and a polynomial-width program must read some data variable $\Omega(\log N)$ times. The separate-pool argument does not give the total-length conclusion of the shared pool.

## 1. A branch with a prescribed fraction of usable variables

Use $P$ a power of four. At level $j\ge1$ put
$$
 \rho=2^{-j-3},\qquad t=12,\qquad
 m=\left\lfloor\sqrt{\rho P/(64t)}\right\rfloor,\qquad v=m^2 .
$$
Use the degree-eight graph and the guarded binary and ternary base of the restriction review (§7 there). Its loopless edge count gives $n=3|E|+1$. Once $\rho P$ exceeds an absolute threshold, connectivity, the degree bound and $\lfloor x\rfloor\ge x/2$ for $x\ge2$ give
$$
              \frac{\rho P}{256t}\ \le v\le n\le16v\le\frac{\rho P}{4t}.
$$
Take $\epsilon=\delta=1/1024$. A pool of $P$ bits should supply two sets of size $\rho P$, with matchings of all but $\epsilon n/2$ positions per side. Those sets may be selected after seeing the proof.

Use the lazy mixing construction of the restriction review on the $P$ vertices, with $\ell=16(j+16)$ steps. The nonconstant norm per step is at most $\tau=(8+5\sqrt2)/16<19/20$, and $(19/20)^{16}<1/2$. Give each of the $2tn$ positions a distinct start, with all $16^\ell$ labeled walks in its list. Failure of a required matching gives a set $S$ of positions with $|S|>\epsilon n/2$ and fewer than $|S|$ neighbors in the target. If $U$ consists of the target vertices missed, then
$$
       |S|/P>\epsilon\rho/(512t),\qquad |U|/P\ge3\rho/4 .
$$
But $\tau^\ell<2^{-j-16}<\rho\sqrt{3\epsilon/(2048t)}$, contradicting the absence of a walk from $S$ to $U$ by the mixing bound of the restriction review (§8 there). Both sides can be matched independently because the targets are disjoint.

After discarding every incomplete gadget, at most $\epsilon n$ are lost. Pin the discarded inputs to a realization of the robust assignment chosen over the proof field. For a shared word of length at most $jP$ the separation lemma supplies disjoint target sets of size at least $\rho P$, with at most $4j^2$ switches. Trim the sets and match. With raw selector strings the restriction has at most $C n$ surviving clauses, each corresponding to a base clause and an input word on at most $2t\cdot17$ positions. The exact pinned inactive input bits give unique completions. Thus the rank argument yields
$$
            C n\,w^{4j^2}\ \ge\ \exp(cn)
$$
with the same constants for every $j$. Increase the fixed threshold on $\rho P$ so that $\log(C n)\le cn/2$ throughout. In particular $\log_2w\ge c' P/(2^j j^2)$.

## 2. Keeping the clause width and variable budget under control

There are $b=64(j+16)+1$ bits in a raw selector, enough for all labeled slots and two constant codes. Decode surplus strings as zero. Split the bits of each selector into chunks of length at most $h=\lceil(j+16)/2\rceil$, using at most 129 chunks. For every chunk and every possible string on it, define a flag equal to the conjunction of the appropriate signed bit literals. Use chains of fan-in two AND gates with the ordinary equivalence clauses of width at most three. A one-bit flag can use a literal. The work per position is $O((j+1)2^{j/2})$ variables and clauses.

In each raw pattern clause replace the mismatch against a full raw selector by the disjunction of the negations of its required chunk flags. There are at most $2t\cdot17$ positions and at most one additional pool literal per position. Thus even after adding two branch literals the width is bounded by $2+2t\cdot17\cdot130$. This large constant is only an existence bound. A gate definition sees selector bits or other selector flags only. **No gate in the encoding sees a pool bit.** Consequently every definition is satisfied by a constant assignment once the selectors have been chosen. No auxiliary copy of a live pool variable remains. This is why the switch count still applies after this conversion to constant width.

## 3. One pool across all levels

Take $J=\log_2P-C_0$ for a sufficiently large fixed integer $C_0$, so every $1\le j\le J$ meets the preceding threshold. Use the same pool in every level and disjoint selector variables and flags. Introduce bits $d_0,\ldots,d_J$, require $d_0=1$ and $d_J=0$ by unit clauses, and append $\neg d_{j-1}\vee d_j$ to every clause at level $j$. Every assignment has a descent, so an unsatisfiable branch is active. Conversely a single chosen level can be isolated by putting ones before it and zeros from it onward. Pin all selectors and gates in all other levels to constants. This is a restriction of the input and the proof.

The auxiliary cost is
$$
    O\left(\log P+\sum_{j=1}^J P\,2^{-j}(j+1)2^{j/2}\right)=O(P).
$$
In particular $N=\Theta(P)$, with all $P$ bits designated as inputs. Each level uses at most $O(n\,2^{(b+1)2t\cdot17})$ pattern clauses, polynomial in $P$ since $b=O(\log P)$. The lists, raw patterns and clauses are deterministically enumerable in polynomial time. A candidate word of length $\le kP$ is handled by selecting branch $j=k$. This proves (1) simultaneously, since the formula was chosen first.

For a program of polynomial width take $k$ to be the ceiling of the pool length divided by $P$, or one if smaller. If $k>J$ we already have the claimed lower bound on length. Otherwise (1) implies $2^k k^2=\Omega(P/\log P)$, and $k\le\log_2P$ yields the claimed total-read lower bound
$$
                P(\log_2 P-3\log_2\log_2 P-O(1)).
$$

## 4. A second family with a linear number of clauses

Now take $Q=4^s$ as the global size parameter and give each level a separate pool of size $P_j=4^{s-Aj}$, where $A$ is a sufficiently large fixed positive integer. Use $1\le j\le\lfloor s/(2A)\rfloor$. Each pool is at least $\sqrt Q$, and $\rho P_j$ tends uniformly to infinity. Connect the branches with the same descent guards. The first pool has $Q/4^A$ bits, so $N=\Theta(Q)$. The number of pattern clauses on a level is bounded above by
$$
          C' P_j\,2^{64(2t\cdot17)j}
$$
using the preceding value of $b$, with $C'$ independent of $s,j$. Choose $2A>64(2t\cdot17)$. The sum is $O(Q)$, and so are the gates, definitions and guards. The bound is asymptotic with very large constants.

If the shared program word reads each input at most $k$ times, it reads the pool at level $k$ at most $kP_k$ times. Fix all other levels, including their pools. Section 1 gives $\log_2 w\ge c' Q/(2^{(2A+1)k}k^2)$. The available levels include all $k\le c_2\log_2N$ for a sufficiently small fixed $c_2>0$. Choosing $c_2<1/(2(2A+1))$ as well makes the lower bound superlogarithmic throughout this range.

## 5. Scope

We count the width of the computing program separately from the width and number of CNF clauses. A common containing word for the multipliers on the selected pool suffices. An IPS polynomial linear in the placeholders computed by one oblivious program meets the common-word requirement. There is no assertion about an arbitrary list of unrelated programs or general IPS. The common graph construction, the robust base and the selector encoding are not new here. The graph is that of Hoory, Linial and Wigderson, the base is that of the restriction review, and the selector encoding is the spread lift of X27. The new parts here are the guarded range of scales, the shared pool, the treatment of pure-selector flags and the distinction between a total and an individual read budget.

## Repeated reads: a proof-complexity reading of the two-set argument, sharper constants, and the k-read rung

**What is read.** This part goes through the three parts above, called Separation, Determinant and Uniform, and through the unpublished note Certificates. Section numbers after these names are those of the part or note named. The first draft of Determinant, which is not printed here, was read as well.

**Names from other papers.** L1, L2, L3, L4, L6′ and P3 are results of X27. Rung three is the every-order bound L6′ of X27, in the ladder of restricted proof systems that X27 and X29 describe. R1, R2, R3 and R5 are results of an unpublished note on multilinear formulas, quoted here without proof. R1 says that selector bits can be treated as field constants, so that only pool bits count in the rank argument. R2 says that when the selectors can realise every injective routing of the gadget positions into the pool, the largest rank measure over the selector settings depends only on the sizes of the two sides, so the partition itself does not matter. R3 is a density barrier for the rank measure of a restricted CNF; its bound is stated in §6. R5 is a lower bound for multilinear depth-three certificates that needs a family of base CNFs of fixed width with polynomially many clauses, on n variables, with Nullstellensatz degree at least (1/2 + γ)n for a fixed γ > 0; the existence of such a family over some field is Conjecture T. X29 discusses R3, R5 and Conjecture T.

**Credit and scope.** The argument of the first three parts is not changed here. It rests on the restriction review (§§7–9 there) and on the common-block idea of Anderson–Forbes–Saptharishi–Shpilka–Volk (AFSSV, arXiv 1511.07136, Theorem 4.3). What is new below is labelled. Everything concerns oblivious programs and IPS_LIN certificates with a common read word. Nothing here is a claim about P versus NP, and nothing is a claim of priority.

## 0. Verdict and summary

**No step breaks.** This part was written as a separate AI reading of the first three parts and of Certificates. Every step of Separation §§1–4, Certificates §§1–4, Determinant §§1–4 and Uniform §§1–4 was checked, and each is found correct in its stated model. Below, "proved (agree)" marks a step confirmed in this reading. The only error found was in the first draft of Determinant and is corrected in the text above: the corollary of that draft said "log₂P − 2 log₂log₂P". Since log₂w = O(log P), the bound (1) of Determinant gives 2^k k² = Ω(P/log P), and with k ≤ log₂P this yields k ≥ log₂P − 3 log₂log₂P − O(1). So 3 is right.

| # | Statement | Tag |
|---|---|---|
| Q1 | **Two-colour lemma, sharper.** Use blocks of length ⌈M/(2j)⌉ instead of max(1, ⌊M/(2j)⌋). Then there are at most 2j² blocks, the sizes stay at least ⌊M/2⌋/2^{j+1} ≈ μ/4, and the switch count drops from 4k² to **2j² − 1 ≤ 2k² − 1**. | proved |
| Q2 | **Determinant bound, sharper.** Choose j by weight. Then log₂ w ≥ (P − 1)/(8 S_k) − 1/16, with S_k = Σ_{i=1}^k i² 2^i = 2^{k+1}(k² − 2k + 3) − 6. This is about P/(16·2^k k²) for large k, against the stated P/(32·2^k k²). At k = 2 it is P/144 against P/512. | proved |
| Q3 | **Small k.** For variables read once, a middle cut gives sizes ⌊M₁/2⌋ with one switch. For j = 2, an AFSSV-type choice of j blocks among j² + 1 gives sizes ≥ M₂/C(5, 2) − 1 with 4 switches. For j ≤ 2 both beat the averaging lemma. From j = 3 on the two-colour lemma wins. | proved |
| Q4 | **Against AFSSV.** AFSSV Theorem 4.3 has 2k alternations but sizes n/k^{O(k)}, with the deleted set W required to be small. The two-colour lemma has O(k²) switches and sizes P/2^{O(k)}, with W unrestricted. The product size/switches decides the width bound, and it favours the two-colour lemma for k ≥ 3. **Settled question:** sizes P/C^k with O(k) switches for every word. This holds for some C > 2 and is essentially Alon and Maass (1988), but it fails for C = 2. So it gives neither log₂ w = Ω(P/(k 2^k)) nor the read threshold log₂P − 2 log₂log₂P. | proved (comparison); question settled (§2) |
| Q5 | **Rank step is tight.** rank ≤ w^{#switches} cannot be improved in general: with segments L R L, rank w² is attained. Any gain must come from fewer switches. | proved |
| Q6 | **Certificates.** Correct as stated. Two constants improve: the pool P = 16tn2^k can be 8tn2^k, since only tn bits per side are routed; and with Q1 the exponent 4k² becomes 2k² − 1. | proved |
| Q7 | **Relation to R1, R2, R3 and rung three.** Free selector reads are R1's principle for oblivious programs. Full selectors (R2) let the program choose the cut: routing needs no expander. R3 does not obstruct, since only exponential rank is needed, but it caps the method at log w ≤ (1 − c)tn/(2k² − 1). Rung three (L6′, any common order) is the case k = 1, and the "b₀ orders" of the restriction review is the case k = b₀ (concatenate the orders). | proved |
| K1 | **Lemma L4_k (random lists for every pair of dense sets).** Lists of size Δ_Γ ≥ (4/(ρε))(2t ln(e/ρ) + 3t ln 2 + 1) match all but εn/2 positions of each side into **every** set of ≥ ρP pool bits, w.h.p. For ρ = 2^{−k−3} this means b = k + log₂(k + 6) + log₂(t/ε) + O(1) selector bits. The explicit lazy walks need about 46k bits. | proved |
| K2 | **Theorem K (k-read L6′).** For each fixed k there are linear-size, constant-width CNFs, one family for all fields at once (random 3-CNF base, field-free ρ_J). Every IPS_LIN certificate over every field whose coefficient programs are oblivious with pool reads inside one word of length ≤ kP has log₂ w ≥ θ_k·c₀ N/(t 2^k k²)·(1 − o(1)), with c₀ = (δ log₂ r − (1−ε)H₂(a))/32 and θ_k = [8·2\^k/(8·2\^k + b)]·[2k²/(2k² − 1)], b the number of selector bits of K1; θ_k tends to 1 only as k grows. | proved |
| K3 | **Theorem KU (one linear-size family for all k ≤ log₂N/(6t+2) − O(1)).** Separate pools with descent guards, random lists, and chunk flags for constant width. It gives log₂ w ≥ c N/(2^{(6t+2)k} k²) in the individual read-k model. The lowest level must have at least n₀ variables for a sufficiently large constant n₀; the family then exists, and a random choice is shown to succeed w.h.p. only when n₀ grows with the size. Uniform §4 has the exponent B = 2A + 1 > 26113. Here B = 6t + 2 (random base and lists), or 4t·k_b + 2 + o(1) for an explicit version with Ramanujan-walk lists. | proved |
| K4 | **Up to which k (answer).** For linear size and constant width: every fixed k (K2), and uniformly every k up to log₂N/(6t+2) − O(1) (K3). With polynomial size (Uniform §§1–3, shared pool) every k up to log₂N − C₀. No restriction-to-two-sets method can pass k ≈ log₂N (Separation §3). | proved |
| K5 | **Design ceiling for linear size.** Suppose each gadget position selects its pool bit independently and no live copy of a pool bit exists. Then lists must have size ≳ t2^k/ε, and the pattern clauses per base clause number ≳ 2^{2tk_b k}. So linear size at read budget k forces the levels to shrink like 2^{−(2tk_b+O(1))k}. This is why K3 stops at k ≈ log N/(2tk_b). | idea |
| K6 | **Built on it: random two-set restrictions for depth three.** The same "fix all but two small sets" principle, with random small sets, lowers the depth-three threshold of R5 from 1/2 to g* = max_u (1 − e^{−u})²/u ≈ 0.40726. Tseitin on high-degree expanders crosses it. This is in X29 and is not proved here. | proved (in X29) |

## 1. The two-colour lemma (Separation §§1–2)

**Check.** proved (agree).

- **Reduction to j.** Σ_{j=0}^k M_j = Σ_i (k + 1 − d_i)_+ ≥ P, so some j has M_j 2^{−j} ≥ P/(2^{k+1} − 1).
- **Disjoint pairs.** With blocks of length ℓ, a variable's real blocks hold at most jℓ occurrences, so it meets fewer than jℓ other variables.
- **Averaging.** E[XY] counts disjoint ordered pairs times 4^{−j}. Then XY/(X+Y) ≥ E[XY]/E[X+Y] for some colouring with X + Y > 0, and XY/(X+Y) ≤ min(X, Y).
- **Switches.** Every block is monochromatic after deletion.
- **j = 0.** At least four absent variables exist when P ≥ 8·2^k.

**Q1 (sharper block count).** proved.

- Take ℓ = ⌈M/(2j)⌉. The restricted word has at most jM occurrences, so there are at most ⌈jM/ℓ⌉ ≤ 2j² blocks, and at most 2j² − 1 switches.
- A variable meets at most j(ℓ − 1) < M/2 other variables, so at least M − ⌈M/2⌉ = ⌊M/2⌋ variables are disjoint from it.
- E[XY] ≥ M⌊M/2⌋4^{−j} and E[X+Y] = 2M2^{−j}, so min(X, Y) ≥ ⌊M/2⌋/2^{j+1}.
- The original ℓ = ⌊M/(2j)⌋ ≥ M/(4j) costs a factor 2 in the block count, and nothing else.

**Q2 (weighted choice of j, for the determinant).** proved.

- If two data variables are both absent, put one in each set. Then F|ρ = 1 − x_i x_j has Boolean rank 2, while the program's rank is 1. So every valid program has M₀ ≤ 1, and Σ_{j=1}^k M_j ≥ P − 1.
- Choose j maximising M_j/(2^j j²). Then M_j ≥ (P − 1)2^j j²/S_k.
- With Q1: (2j² − 1) log₂ w ≥ ⌊M_j/2⌋/2^{j+1} ≥ (M_j − 1)/2^{j+2}. Hence

  log₂ w ≥ (M_j − 1)/(8·2^j j²) ≥ (P − 1)/(8 S_k) − 1/16.

- S_k < 2^{k+1}k², so this is at least (P − 1)/(16·2^k k²) − 1/16. That is twice the bound (1) of Determinant asymptotically, and better by a growing factor at small k.

| k | stated (1): P/… | Q2: (P−1)/… |
|---|---|---|
| 1 | 64 | 16 |
| 2 | 512 | 144 |
| 3 | 2304 | 720 |
| 5 | 25 600 | 9 168 |
| 10 | 3.3·10⁶ | 1.36·10⁶ |

**Q3 (small j).** proved.

- **j = 1.** Cut the restricted word at its middle position, and put absent variables on the smaller side. This gives one switch and sizes ≥ ⌊M₁/2⌋, so log₂ w ≥ ⌊M₁/2⌋, against M₁/16 from averaging.
- **j = 2, AFSSV-type.**
  - Cut the restricted word into r = 5 blocks of at most ⌈2M₂/5⌉ occurrences.
  - Every kept variable lies in some 2-subset K of blocks, so some K has |U_K| ≥ M₂/C(5, 2) = M₂/10.
  - The variables avoiding K number at least M₂ − 2⌈2M₂/5⌉ ≥ M₂/5 − 2.
  - An absent variable lies on both lists. Give it to one side only; there is at most one in the determinant setting.
  - Taking it out of U_K leaves at least M₂/10 − 1 variables there, and the avoiding side has at least M₂/5 − 2 ≥ M₂/10 − 1 once M₂ ≥ 10.
  - There are at most 4 switches, so log₂ w ≥ (M₂/10 − 1)/4, against (M₂ − 1)/128 from Q2's averaging. Below M₂ = 10 the bound is empty.
- **General j.** The same scheme with r = j² + 1 gives switches ≤ 2j and sizes ≥ M_j/C(j² + 1, j). Its cost C(j² + 1, j)·2j exceeds 8·2^j j² from j = 3 on.

## 2. The limit (Separation §3) and AFSSV (Q4)

**Check.** proved (agree). For a word of k independent random permutations and a colouring with at most T switches, the colour whose product of fractions is ≤ 2^{−k} has P(Z ≥ 2λ) ≤ e^{−(2 ln 2 − 1)λ}, with λ = P2^{−k}. A union over at most 2Σ_{i≤T} C(kP−1, i) colourings closes when λ ≫ T log(kP).

**What it does not show.** It bounds set sizes at a fixed switch budget. It says nothing about how many switches are needed. On this same word, colouring the first half of each permutation red and the second half blue gives 2k − 1 switches with both sides ≈ P2^{−k}. So the random-permutation word is not a lower-bound example for switches.

**AFSSV Theorem 4.3** (read from the public text):

- the kn layers are cut into r = 10k² blocks;
- some k blocks hold all reads of a set U with |U| ≥ n/C(r, k) = n/k^{O(k)};
- the rest W of those blocks has |W| ≤ n/10, and V is everything else;
- after fixing W there are at most 2k alternations, so evalDim ≤ w^{2k}.

AFSSV need W small, because their polynomial Q_n must keep a large matching between U and V. The determinant and the spread lifts route after the cut, through controls or selectors, so W may be almost everything. That is exactly what lets the two-colour lemma trade alternations (k² instead of k) for density (2^{−k} instead of k^{−O(k)}).

**Question Q4 (settled).** Are there constants c, C such that every word of length ≤ kP over P variables has disjoint L, R with |L|, |R| ≥ P/C^k and at most ck switches? With Q5 this would give log₂ w = Ω(P/(k C^k)) for the determinant, and with C = 2 the total-read threshold log₂P − 2 log₂log₂P − O(1).

- **Some C > 2: yes, and known.** For suitable constants c and C > 2 the statement holds, and it is essentially Alon and Maass, *Meanders and their applications in lower bounds arguments*, J. Comput. Syst. Sci. 37 (1988) 118–129, Lemma 1.2. This is Lemma 2.1 of the conference version quoted under Earlier work: a common order type has at most 2k − 1 switches.
- **C = 2: no.** An unpublished review of the separation argument by a separate AI reader (§§6–8 there; its proof is not reproduced here) constructs, for k ≥ 2 and every budget T ≥ 2k − 1, words with exactly k occurrences of every variable on which every pair of sets with at most T switches has smaller side at most (1 + o(1))·P2\^{−k}·e\^{−k(k−1)/(32T)}, in the large-pool regime P2\^{−k}e\^{−k(k−1)/(32T)}/(T log(eT/k)) → ∞. With the matching lower bound of the same review, the worst-case size at T switches is P·2^{−k}·exp(−Θ(k²/T)) for 2k − 1 ≤ T ≤ k². At T = ck the loss against P2^{−k} is a factor e^{−(k−1)/(32c)}, so O(k) switches keep no fixed positive fraction of P2^{−k}; that takes order k² switches.
- **Consequence.** A constant C that works with O(k) switches is larger than 2. Then Ω(P/(k C^k)) yields only the read threshold (log₂P)/log₂C − O(log log P), which for large P is below log₂P − 3 log₂log₂P − O(1). So this route does not improve the threshold of §5.

## 3. The rank consequence (Separation §4) is tight (Q5)

proved.

- **Upper bound.** For s switches, f(x_L, x_R) = u·M₁(·)M₂(·)⋯M_{s+1}(·)·v with the segments on alternating sides. Expanding the s connecting indices gives at most w^s products of an L-function and an R-function.
- **Tightness at s = 2.** Take segments L R L with f = Σ_{p,q} a_p(x_L) a′_q(x_L) B_{pq}(x_R). The w² functions B_{pq} can be independent and the a_p a′_q independent, so the rank is w².
- Hence improvements must come from fewer switches (Q1), not from the rank step.

## 4. The certificate model (Certificates §§1–4) (Q6)

**Check.** proved (agree). The section numbers in the bullets below are those of Certificates.

- **Model.** The cube identity 1 = Σ_c a_c G_c. Every coefficient's pool sequence is a subsequence of one word of length ≤ kP, and selector and other reads are free. A single oblivious program linear in the placeholders is covered: set y_c = 1 and the other placeholders to 0.
- **Guarded base (§2).**
  - The spectral boundary (8 − 5√2)|S|/2 > |S|/4 holds for |S| ≤ v/2.
  - n = 3|E| + 1 ≤ 16v.
  - n/1024 prescribed bits touch ≤ v/64 edges, which is less than hv/2 = v/8, so a giant of size ≥ v/2 remains.
  - The degree is ≥ v/24 − v/64 = 5v/192 > n/1024.
  - With δ = 1/1024: H(δ)/δ ≈ 7.931 < ln 4095 ≈ 8.318, so c = δ ln r − H(δ) ≈ 3.8·10⁻⁴.
- **Full selectors (§3).** The separation sets have size ≥ 2tn. A-positions go into L and B-positions into R. One raw tuple survives per base clause, with at most 2^{2t·17} words each, so there are at most Cn live terms. Then Cn·w^{4k²} ≥ e^{cn}.
  - Counting variables: N = P + 2tn⌈log₂(P + 2)⌉. The choice k = ⌊α log₂n/(1−α)⌋ gives N = Θ(P) and log w = Ω(N^{1−α}/log²N). ✓
- **Sparse selectors (§4).** b₀ = k + 3 and ρ = 2^{−k−3} = 1/(8·2^k) match the separation size. The matching of the restriction review (§8 there) needs |S|/P > ερ/(16t) and |L ∖ Γ(S)|/P ≥ 3ρ/4. Both hold for 4nt/ρ ≤ P ≤ 8nt/ρ. ✓

**Constants.**

- Only tn bits per side are routed, so P = 8tn2^k suffices for §3; the note used 16tn2^k.
- With Q1 the exponent 4k² becomes 2k² − 1, so log w = Ω(n/k²) improves by a factor 2.

**Scope.** The common-word requirement is the k-read analogue of the common-order hypothesis of the restriction review, which is the hypothesis of L6′ in X27. A list of coefficient programs with unrelated words is outside the model, as the note says.

## 5. The determinant (Determinant §§1–3)

**Check.** proved (agree).

- **Multilinear.** Each indeterminate sits linearly in one entry of A, so det(I − A) is multilinear.
- **Restriction.**
  - With the chosen path and connector arcs set to 1 and every other control and unused data variable set to 0, every vertex of the nonzero digraph has in-degree and out-degree ≤ 1.
  - The only cycles are the m cycles u_i → v_i → a_i ⇝ b_{π(i)} → u_{π(i)} → v_{π(i)} → b′_{π(i)} ⇝ a′_i → u_i.
  - det(I − A) over a disjoint union of cycles is Π(1 − cycle weight).
- **Rank.** The Boolean rank of 1 − xy is 2 in every field (determinant −1), so the tensor power has rank 2^m.
- **Superconcentrator recursion (§3).** The direct edges match two leftover sets of size ≥ P/8 by the mixing estimate. The grouped Hall condition holds below P/8. The recursion is S(P) ≤ S(P/4) + O(P). ✓

**The AFSSV comparison (§4).** proved (agree). The 4^k there comes from needing both members of a pair of the fixed cyclic matching on the right sides. The determinant avoids it by choosing the matching after the cut. This is the same mechanism as the full selectors of R2.

**Sharpened statement.** proved. With Q1 and Q2: log₂ w ≥ (P − 1)/(8 S_k) − 1/16 ≥ (P − 1)/(16·2^k k²) − 1/16, for k ≥ 1 and P ≥ 8·2^k. The polynomial-width read threshold stays log₂P − 3 log₂log₂P − O(1), with a better O(1).

## 6. Against R1, R2, R3 and rung three (Q7)

- **R1 (selectors are constants).** In R1 the selector bits are field constants for a multilinear formula, so Raz counts only pool bits. Here selector and control reads are free and only pool reads are budgeted. It is the same principle: everything outside the routed pool is fixed before the rank argument, so it never enters the measure.
- **R2 (full selectors make the cut irrelevant).** With full selectors any two disjoint sets are reachable, and the separation lemma's output is used directly (Certificates §3, the determinant). With sparse selectors one needs every pair of disjoint ρP-sets to be matchable. That is the adversarial, small-set version of L4 of X27: L4 handled only half-pool prefixes, which suffices for one order. K1 below gives it with random lists, and the restriction review (§8 there) gives it explicitly.
- **R3 (density barrier).** R3 bounds the rank measure of a restricted CNF with m′ live clauses by 2^{a − min(a/2, a²/(4m′w²)) + O(log)}.
  - Here m′ = O(n) and a = tn, so near-full rank is impossible. The k-read argument does not need it: exponential rank e^{cn} against w^{2k²−1} suffices.
  - R3 therefore does not obstruct this rung. It only caps what the method can give: log₂ w ≤ (log₂ μ)/(2k² − 1) ≤ ((1 − c′)tn + O(log n))/(2k² − 1).
- **Rung three (L6′).** A common read-once order is a word of length ≤ P. So L6′ is the k = 1 instance, up to the pool fraction: ρ = 1/16 instead of 1/2. The "b₀ orders" of the restriction review (§8 there) is also an instance: concatenating b₀ orders gives one word of length b₀P containing each order as a subsequence. So k = b₀ covers it, at constant 2^{b₀}b₀² against its 2^{b₀}.

## 7. Building on it: the k-read rung for linear-size CNFs

## 7.1 Random lists for every pair of dense sets (K1)

**Lemma L4_k.** proved. Let ρ ≤ 1/4, P = ⌈2nt/ρ⌉, and let each of the 2nt positions choose Δ_Γ pool bits independently and uniformly. If

  Δ_Γ ≥ (4/(ρε))·(2t ln(e/ρ) + 3t ln 2 + 1),

then with probability 1 − O(e^{−n}/ρ): for every set 𝐋 of at least ρP pool bits, all but εn/2 A-positions match into 𝐋, and all but εn/2 B-positions match into any such 𝐑.

*Proof.*

- It suffices to take |𝐋| = ℓ = ⌈ρP⌉ ≥ 2nt.
- If the deficiency exceeds εn/2, König–Ore gives a set S of positions with |S| > εn/2 and T = N(S) ∩ 𝐋 with |T| < |S| ≤ nt.
- All Δ_Γ|S| choices of S then land in ([P] ∖ 𝐋) ∪ T, a set of size ≤ P − ℓ/2 ≤ P(1 − ρ/2). Probability ≤ e^{−ρΔ_Γεn/4}.
- **Union.** At most (e/ρ)^{ℓ} sets 𝐋, 2^{nt} sets S and 2^{ℓ} sets T, times 2 for the two sides, with ℓ ≤ 2nt + 1. The hypothesis makes the total exponent ≤ −n + O(ln(1/ρ)). ∎

For ρ = 2^{−k−3}: Δ_Γ ≈ 44.4·t·2^k(k + 6)/ε, and b = ⌈log₂(Δ_Γ + 2)⌉ = k + log₂(k + 6) + log₂(t/ε) + O(1). The explicit lazy-walk lists (Uniform §1) use b = 64(j + 16) + 1. With non-bipartite Ramanujan graphs of large degree D, walks of length ℓ = ⌈log(1/(ρc))/log(√D/2)⌉ give b = ℓ log₂D = (2 + O(1/log D))·log₂(1/ρ) + O(log(t/ε)). This uses the mixing bound ⟨1_S, (A/D)^ℓ 1_B⟩ ≥ |S||B|/P − (2√(D−1)/D)^ℓ √(|S||B|).

## 7.2 Theorem K (fixed k, every field, linear size) (K2)

**Theorem K.** proved. Fix k ≥ 1. Take:

- C: a random 3-CNF with ⌈Δ_B n⌉ clauses and the constants ε, δ of P3 (X27, in its repaired form); a = δ/(1−ε);
- t with r = 2^t − 1 > e^{H(a)/a};
- ρ = 2^{−k−3}, P = 16nt2^k, Γ from L4_k, and b as there.

W.h.p. F_n = Spread(C, h_r, Γ) has:

- N = P + 2ntb = Θ(nt2^k) variables;
- at most ⌈Δ_B n⌉·2\^{6tb}·4\^{3t} = O_k(N) clauses, of width at most 6t(b+1) = O(k + log(t/ε));
- for **every** field F and every IPS_LIN certificate over F whose coefficient programs are oblivious of width ≤ w, with pool read sequences inside one word of length ≤ kP:

  log₂ w ≥ [n(δ log₂ r − (1−ε)H₂(a)) − O(log n) − log₂(⌈Δ_B n⌉4^{3t})] / (2k² − 1),

  hence, as n → ∞ with k fixed,

  log₂ w ≥ θ_k·c₀ N/(t 2^k k²)·(1 − o(1)), with c₀ = (δ log₂ r − (1−ε)H₂(a))/32 and θ_k = [8·2\^k/(8·2\^k + b)]·[2k²/(2k² − 1)].

  The first factor of θ_k comes from N = 2nt(8·2^k + b): the selector bits are not negligible against the pool for small k. The second is the ratio of 2k² to 2k² − 1. So θ_k tends to 1 only as k grows. At the illustrative constants of P3 in X27 (t = 25, ε ≈ 1.2·10⁻⁷) one has b = 37, 39, 40, 42 and θ_k ≈ 0.60, 0.52, 0.65, 0.88 for k = 1, 2, 3, 5.

*Proof.*

- **The two sets.** Apply Q1 to the pool word with the unweighted j. This gives disjoint 𝐋, 𝐑 with at most 2k² − 1 switches and sizes ≥ ⌊M_j/2⌋/2^{j+1} ≥ P/(4(2^{k+1} − 1)) − 1/8 ≥ ρP for large n.
- **Routing.** L4_k matches all but εn/2 positions of each side. Enlarge the set of incomplete gadgets to J with |J| = ⌊εn⌋, as in L3 of X27 (repaired form).
- **Restriction.** P3 gives a field-free ρ_J. Pin the inputs. L2 (X27, repaired form) gives F|ρ = (C|ρ_J)⋄h_r across (𝐋, 𝐑), with at most ⌈Δ_B n⌉4^{3t} live indices.
- **Ranks.** Each restricted coefficient has rank ≤ w^{2k²−1} (Separation §4, every subsequence, constants absorbed). L1 bounds the rank sum below by B(n − ⌊εn⌋, ⌈δn⌉, r). Combine with the entropy estimate of L3 in X27 (repaired form). ∎

## 7.3 One linear-size family for every k up to log N/(6t+2) (K3)

**Theorem KU.** proved. Let Q be the size parameter and J = ⌊log₂(Q/n₀)/(6t + 2)⌋, where n₀ is a sufficiently large constant, depending on t and on the constants of the base. Each level j = 1, …, J consists of:

- its own random 3-CNF base C_j on n_j = ⌊Q2^{−(6t+2)j}⌋ variables;
- its own pool P_j = 16n_j t2^j;
- L4_j lists of b_j = j + O(log(jt/ε)) bits.

Join the levels by the descent guards of Uniform §3: d₀ = 1, d_J = 0, and ¬d_{j−1} ∨ d_j appended to every level-j clause. Make the width constant with the chunk flags of Uniform §2: c₀ chunks per selector, flags on selector bits only, so that no gate sees a pool bit. For such n₀ the bases and lists can be chosen so that the following holds. A random choice succeeds with high probability if n₀ grows with Q, for example n₀ = ⌈log₂ Q⌉, which shortens the range of k by O(log log Q). The formula has:

- N = Θ(Q) variables, with constants depending on t and ε (they are absorbed in c below);
- O(Q) clauses: level j contributes ≈ Q2\^{−(6t+2)j}·2\^{6t(j + O(log j))}, and Σ_j 2\^{−2j}poly(j) < ∞;
- width 6t(c₀ + 1) + 2 = O(1).

For every k ≤ J, every field, and every IPS_LIN certificate whose oblivious coefficient programs share one word that reads each variable at most k times:

  log₂ w ≥ c N/(2^{(6t+2)k} k²).

*Proof.* The word reads the level-k pool at most kP_k times. Isolate level k with the guards (d_i = 1 for i < k, d_i = 0 for i ≥ k), and fix every other level's variables and every flag. This is a restriction of the certificate; the flags see selector bits only, so they become constants. Then apply Theorem K at level k.

Theorem K is used here for every k ≤ J at once, with n_k ≥ n₀ in place of n → ∞. For n₀ large this is legitimate:

- the terms −O(log n) − log₂(⌈Δ_B n⌉4^{3t}) of its bound and the conditions on the base do not involve k, so they are dominated once n_k ≥ n₀, and n_k = Θ(N2^{−(6t+2)k}) gives the stated bound;
- the two sets in its proof have at least ρP elements for every n, because their sizes are integers larger than ρP − 1/8 and ρP = 2nt is an integer;
- for the same reason the union bound of L4_k runs with ℓ = 2nt exactly and gives failure probability at most 2e^{−n_k} for the lists, whatever k is.

So each level fails with probability less than one, and good bases and lists exist. The failure probability of level j is polynomially small in n_j (P3 of X27 for the base), and the n_j grow geometrically from n₀. The sum over the levels therefore tends to zero when n₀ → ∞. For fixed n₀ the bound for the lowest level stays a constant, so the argument gives existence only. ∎

**The exponent.**

- Uniform §4 has B = 2A + 1 > 26113 = 64·2t·17 + 1, from its walk lists (b ≈ 64j) and its width-17 base.
- With random lists and the width-3 base, B = 6t + 2. With P3's illustrative t = 25 that is 152.
- In general B = 2t·k_b·(b/k) + 2. An explicit version with the guarded base and Ramanujan-walk lists has b/k → 2, so B → 4·12·17 + 2 = 818.

The bound is superpolynomial throughout k ≤ (1 − η)log₂N/B.

## 7.4 Up to which k (K4) and why linear size stops there (K5)

- **Linear size, constant width.** Every fixed k (Theorem K). Uniformly, every k ≤ log₂N/(6t+2) − O(1) (Theorem KU).
- **Polynomial size.** All k ≤ log₂N − C₀ (Uniform §§1–3, one shared pool with full selectors). Polynomial width then needs total pool reads ≥ P(log₂P − 3 log₂log₂P − O(1)).
- **No two-set method passes k ≈ log₂N.** Separation §3: on k random permutations no split has both sides above 2P2^{−k}.
- **Design ceiling (K5).** idea.
  - A position must reach a ρ = 2^{−k−3} fraction of the pool for every adversarial 𝐋. Otherwise some 𝐋 avoids the lists of εn/2 positions, because |∪_{p∈S} Γ(p)| ≤ |S|Δ_Γ.
  - So Δ_Γ ≳ 4(1 − ρ)t/(ερ): the lists of εn/2 positions cover at most (εn/2)Δ_Γ of the P = 2nt/ρ pool bits, and they must leave fewer than ρP.
  - Without live copies, every clause names its pool bits, so each base clause needs ≈ Δ_Γ^{2tk_b} pattern clauses.
  - Linear size then forces n_k ≲ N·2^{−(2tk_b+1)k}.
  - Live copies (extension variables equal to pool bits) would escape the read budget, since the program could read the copy. This is why Uniform keeps its flags pool-free.
  - Beating log N/(2tk_b) at linear size needs a different routing, not a better expander.

## 8. Status

- The argument is correct in its stated models (Separation, Certificates, Determinant, Uniform). The constants sharpen as in Q1–Q3 and Q6.
- New: L4_k, Theorem K, Theorem KU with B = 6t + 2.
- The most useful thing the argument taught: one may fix all but two small sets. X29 uses random small sets to reach the depth-three rung without Conjecture T.
