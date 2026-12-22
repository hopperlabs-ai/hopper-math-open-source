> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-07.md#x03).

# Translation reports and defects for four bits

Adding a positive table always gives an injection. The issue is whether every positive target admits subtraction. Coordinatewise minima over the target fibre detect the obstruction. We combine the one-step test, classification and defect calculation so that omitted inequalities can be checked at the scale where they first matter. When a cell is forced to zero, strict positivity must be reconsidered on the surviving face.

## One further count detects every missing translation


## 1. The test

An integral report $m$ specifies the total population, the four one-counts and the six joint 11-counts. These determine all six two-by-two pair tables. Write $A$ for this linear map on the sixteen labelled cells. Let $C(n)$ count nonnegative integer tables $x$ with $Ax=nm$ and let $S(n)$ require all sixteen coordinates strictly positive. In particular $C(0)=1$. Counts refer to cell multiplicities, with no ordering of the individuals.

**Theorem.** Suppose $k$ is a positive integer and $S(k)=1$. Let $u$ be this unique table. The following statements are equivalent.

1. $S(k+1)=C(1)$.
2. Addition of $u$ bijects the nonnegative tables of scale $n$ with the strictly positive tables of scale $k+n$ for every integer $n\ge0$.
3. At every cell defining a facet of the real polytope $\{x\ge0:Ax=m\}$, the value of $u$ is one.

These conditions force $S(n)=0$ for $0\le n<k$. In particular they test the translation property even if the proposed $k$ was not known to be the first positive scale. The statement allows $C(1)=0$.

There is a quantitative variant. Each facet whose height $u_c$ exceeds one contributes a distinct positive table missed at scale $k+1$. Section 4 gives an explicit lower bound at every later scale in terms of the counts on those facets.

## 2. Coordinates on one fibre

Identify the cells with the sixteen sign vectors $s$ of length five having product one. A word $x$ of length four has label
$$
 s(x)=(-1)^{\sum x_i}\big((-1)^{x_1},\ldots,(-1)^{x_4},1\big).
$$
Write $V$ for the matrix with these rows. The five columns span $\ker A$ over the reals. They are the four characters of degree three and the character of degree four, orthogonal to the eleven characters of degree at most two. The latter form another basis for the rows of $A$. Also $A$ has an integral right inverse. Set all cells of weight above two to zero, fill weight two from the pair counts, then solve for the singletons and the empty word by subtraction. This constructs a signed integral table, possibly with negative entries.

Choose any center $c$. Use $i$ for the cell obtained by reversing all signs of $c$ except the one at $i$, and $ij$ for the cell obtained by reversing just $i,j$. For a signed table $x$ define
$$
 P=3x_c+\sum_i x_i,\qquad Q_{ij}=x_c+x_i+x_j+x_{ij}\quad(i<j).
$$
The corresponding combinations of rows of $V$ vanish. Hence $P$ and all $Q_{ij}$ are fixed integral functions of an integral report. They determine the report, since fixing them leaves exactly five real degrees of freedom. To make a signed table of scale $n$ with center $b$, choose five entries $z_i$ and set
$$
        \sum_i z_i=nP-3b,\qquad x_{ij}=nQ_{ij}-b-z_i-z_j.       \qquad(\text{1})
$$
There are no further lattice conditions on these entries.

The strictly positive point $u/k$ makes the real section five dimensional and bounded. A cell $c$ is a facet exactly when there is a real table at scale one with $x_c=0$ and every other coordinate positive. Indeed the normal vectors are all nonzero, no two proportional. A relative interior point of a facet avoids all the other supporting hyperplanes. Conversely a single tight inequality cuts out a facet. Retaining just the facets defines the same polytope. For instance, a segment from a strictly interior point to a violating point, perturbed to meet only one wall first, must cross a facet.

## 3. The rounding step

Fix a facet $c$ with $u_c\ge2$. From the preceding test and (1), there are real $y_i>0$ with
$$
        \sum_i y_i=P,\qquad y_i+y_j<Q_{ij}.
$$
Here $P>0$ and each $Q_{ij}>0$. Maximize $\sum z_i$ for real $z_i\ge0$ under
$$
                         z_i+z_j\le Q_{ij}+1.
$$
The maximum exceeds $P+5/2$, since $y+\tfrac12\mathbf{1}$ is feasible with strict slack. Choose a maximizing vertex. It is half-integral. To see this, join a pair at equality. A component with a zero entry is determined integrally by following edges. A component with an odd cycle is determined in half-integers. A bipartite component with all entries positive would permit a small perturbation in both directions by opposite signs on its parts. This contradicts extremality.

At a maximum each coordinate lies on a tight edge, as otherwise it could increase. Integer and strictly half-integer entries have no tight edge between them. There cannot be exactly two strictly half-integer entries either, since they would form a bipartite component with no zero. Thus the number is $0,3$ or $5$. When three occur, round one up and the rest down. When five occur and some edge is loose, round the two endpoints of that edge up and the other three down. Loose edges have enough slack for these moves. The loss is at most one half. Since the maximum is half-integral and exceeds $P+5/2$, the resulting integral sum is at least $P+3$. Decrease nonnegative entries until it is exactly $P+3$. By (1) we have constructed a signed table $v$ with $Av=m$, $v_c=-1$ and all other entries nonnegative.

The remaining case has five strictly half-integer entries and every edge tight. Write them as $t_i+\tfrac12$ for nonnegative integers $t_i$. Then
$$
                    Q_{ij}=t_i+t_j,\qquad \sum_i t_i\ge P+1 .
$$
The latter follows from the strict improvement in the maximization.

* If $u_c\ge3$, take $v_c=-2$. Start the leaves at $t_i+1$. Their sum is at least $P+6$, and all pair sums satisfy the new bounds $Q_{ij}+2$. Reduce them to sum $P+6$ and use (1). This again gives a signed report $m$ with all coordinates off $c$ nonnegative.
* If $u_c=2$, write $a_i=kt_i-u_i$. Strict positivity of $u_{ij}=a_i+a_j-2$ implies $a_i+a_j\ge3$. At least four of the $a_i$ are at least two. Lower $u_c$ by one and increase three of these leaves by one each. Equation (1) changes $u_{ij}$ by $1$ minus the number of chosen endpoints. A pair losing one unit had $u_{ij}\ge2$. This would produce another strictly positive table of scale $k$, contrary to uniqueness.

In all possible cases $u+v$ is strictly positive of scale $k+1$ and has entry below $u_c$ at $c$ alone. These witnesses are distinct for different $c$. None is in the image of adding $u$ to a nonnegative table. This proves $1\Rightarrow3$.

## 4. Translation, uniqueness and excess

Assume the facet heights are one. Let $F$ be the set of facet labels. The rows $V_F$ positively span $\mathbb R^5$, meaning their nonnegative linear combinations fill that space. Otherwise a nonzero vector with $V_F z\ge0$ gives an unbounded ray in the section. Conversely such a vector is incompatible with positive spanning.

A positive integral table at scale $k+n$ minus $u$ is nonnegative on every facet. For $n>0$ scaling the real section proves nonnegativity everywhere. For $n=0$ positive spanning forces the difference to vanish. Addition of $u$ is injective, so this proves statement 2, which immediately gives statement 1. A strictly positive integral table at a scale $j<k$, minus $(j/k)u$, would be a kernel vector strictly positive at all the facets, also impossible. This argument proves uniqueness at $k$ from the unit facet condition alone.

For the quantitative bound let $C_c^0(l)$ count nonnegative scale-$l$ tables with a zero at $c$. For each excessive facet use its signed witness from §3 and add any such table at scale $n-1$. The result still has a deficit precisely at $c$ relative to $u$. The disjoint injections give
$$
        S(k+n)-C(n)\ \ge\ \sum_{c\in F:\ u_c>1} C_c^0(n-1)
                       \qquad(n\ge1).                           \qquad(\text{2})
$$
At $n=1$ every summand is one. For $u_c\ge3$ and a witness with $v_c=-2$ one may also use tables of height one at $c$.

## 5. Why the two-unit witness matters

Take $k=1$ and a table $u$ equal to three at the center and one everywhere else. Then $P=14$ and all $Q_{ij}=6$. The center is a genuine facet by $y_i=14/5$. Strict positivity at scale one leaves only the original table. With the center fixed at $b=1,2$ the needed leaf sums are $11,8$, whereas the pair bounds $4,3$ allow totals at most $10,6$ respectively. At $b=3$ each leaf is one, and a larger $b$ leaves too little.

With $v_c=-1$, the pair bounds $7$ allow total at most $16$, short of $17$. With $v_c=-2$ use five fours and ten zeros. This is the only missing table after translation. Direct counts are $C(1)=61$, $S(2)=62$. The example also shows why $S(k)=1$ alone cannot replace the test.

**Review record.** An abbreviated first argument used the unit exchange also when $u_c\ge3$. The publications and coordination readers independently flagged the missing restriction. Their repair and the explicit height-three test are included above. The proof is mathematical prose. No new Lean verification or priority claim accompanies it.

## All reports with the translation property


Use the notation of the one-step test. Call a report a translation report of index $k$ if there is a strictly positive integral table $u$ of scale $k$ whose addition maps the nonnegative tables bijectively to the positive tables $k$ scales later, including at scale zero. This is the Gorenstein translation condition for the graded cone of tables. The argument below uses just integer tables and elementary linear geometry.

## 1. Classification

Take the sixteen sign vectors of length five with product one. Choose a set $J$ of these labels. At each omitted label $s$ draw a graph on the five axes. Join $i$ and $j$ if reversing those two signs of $s$ produces a member of $J$. Require each such graph to contain a five-cycle or a triangle and an edge on the two remaining vertices.

Choose $k=1,2$ or $4$. Also allow $k=8$ when $J$ consists of one center and its five four-sign flips. Set
$$
 u_s=\begin{cases}1 &s\in J,\\
                   5+k z_s&s\notin J,\quad z_s\in\mathbb Z_{\ge0}.
      \end{cases}
 \qquad  m=Au/k.                                                \qquad(\text{3})
$$
Then $m$ is integral and has the translation property of index $k$. These are **all** such reports. The table $u$, the index, the labelled facet set $J$ and the nonnegative extras $z_s$ are unique for a given report. All choices of extras for fixed $J,k$ give the same counts at every dilation. In particular there are infinitely many reports but only finitely many count sequences. Each allowed index occurs.

## 2. Testing the omitted labels

The graph test is equivalent to positive spanning by the rows of $V_J$. We supply the details, including the constants in (3).

A fractional perfect matching assigns nonnegative weights to edges so that each vertex receives incident weight one. On five vertices it exists exactly when one of the two patterns in §1 occurs. Indeed take an extreme assignment. Any leaf of its positive support is part of an isolated unit edge. Each remaining component has minimum degree two. The unsigned edge columns on the support are independent, since a dependence would permit opposite small changes. Thus each remaining component has as many edges as vertices, and is a cycle. Alternating signs rule out an even cycle. Every odd cycle has weights one half. The converse follows by using the displayed assignments.

Suppose the graph at $s$ has such a matching. Choose the half-integral extreme assignment just constructed and double its weights, obtaining nonnegative integers $h_{ij}$ with sum five and incident sum two at every axis. Write $s^{ij}$ for a two-flip. Then
$$
                        s=\sum_{ij}h_{ij}s^{ij}.                 \qquad(\text{4})
$$
In each coordinate the coefficient is $5-2\cdot2=1$. Consequently if every omitted label passes, the cone generated by $J$ contains all sixteen rows. They span linearly and sum to zero, so this is positive spanning.

Conversely, if the graph at $s$ has no fractional perfect matching, choose
$$
  0\le y_i\le1,\quad y_i+y_j\le1\ \text{on edges},\qquad\sum_i y_i=3.
$$
To justify existence, if there is an isolated vertex set it to one and all others to one half. Otherwise, the constraints $y_i\le1$ are redundant. Maximizing the sum is dual to minimizing the total nonnegative edge weight covering every vertex to weight at least one. A cover of total $5/2$ would be a fractional perfect matching, so the maximum is strictly greater than $5/2$. The tight-edge argument in §3 gives a half-integral maximizing vertex. Its sum is at least three. Scale down if necessary.

Now take $b_i=s_i(y_i-1)$. Then $s\cdot b=-2$, and $s^{ij}\cdot b=2(1-y_i-y_j)\ge0$ on every active pair. A four-flip retaining $i$ has product $2y_i\ge0$. This nonzero vector prevents positive spanning by $J$. This proves the test.

An equivalent test on five axes is absence of isolated vertices and independent triples. Necessity follows by summing the matching weights. For sufficiency, if the graph has no triangle then it and its complement have degree at most two everywhere, giving a five-cycle. If it has a triangle and the other two vertices are adjacent we are done. Otherwise their neighbor sets in the triangle are nonempty and cover it, by absence of an independent triple. One of the two can be matched to a triangle vertex so that the other sees both remaining triangle vertices. To see this, if one sees all three, choose any neighbor of the other. Failing that, one sees exactly two and the other sees the third. This also gives a disjoint edge and triangle.

## 3. The exact height of a redundant wall

For a translation report, let $J$ be its actual facet set. By the one-step theorem $u_j=1$ there and those normals positively span. In the real scale-$k$ section every table is $u+Vb$. For $s$ omitted, take $b=-s$. The dot product of distinct labels is one or minus three. All facet inequalities are therefore satisfied, while the coordinate at $s$ is $u_s-5$. Nonnegativity forces $u_s\ge5$. Conversely, by (4) the facet inequalities alone imply $s\cdot b\ge-5$. Thus the required threshold is exactly five.

Take a signed integral representative $X$ of the scale-one report. The difference $u-kX$ belongs to $\ker A$. Applying (4) to its entries gives
$$
             u_s-5=k\left(X_s-\sum h_{ij}X_{s^{ij}}\right).
$$
This proves the congruence in (3), including for index eight.

Conversely assume the graph condition and (3), with $m$ integral. Every omitted constraint follows from those in $J$. Each label $j\in J$ genuinely gives a facet. At $b=-j/5$ its entry vanishes and all other entries are strictly positive. The facet condition now gives uniqueness and the full translation assertion by §4. The first positive scale is $k$. Removing $n z_s$ copies at each omitted label identifies the scale-$n$ fibre with the zero-extra version, because for either version nonnegativity is tested just at $J$. This is an integral translation between the two affine fibres. At scale zero both fibres consist of zero.

## 4. Why exactly four indices occur

Join the sixteen signs when the dot product is minus three. This is the Clebsch graph. Each sign has five neighbors, and no adjacent pair has a common neighbor. Indeed the neighbors of a center are the five four-flips, any two of which differ in just two signs. A four-cycle has sign sum zero by taking the squared norm. The other relation we need is three times a center plus the sum of its five neighbors equal to zero.

Any positively spanning set contains a square or a center with all its neighbors. To see this choose a minimal positive dependence. Its support contains at most six signs by affine independence in dimension five. Normalize its weights $w_s$ to sum four and put zero elsewhere. Dotting the dependence with each of the sixteen signs gives
$$
                   \sum_{t\sim s} w_t=1+w_s.                   \qquad(\text{5})
$$
There are no isolated vertices in the support graph. A leaf forces its neighbor to have weight greater than one. Every neighbor of that heavier vertex must itself be in the support by (5), so we have the full star.

If the minimum degree is at least two, suppose there is no square. A vertex of degree at least three would require at least seven vertices, by taking the vertex, three of its neighbors and one further neighbor of each. Triangles and squares are excluded, hence all are distinct. Every degree must therefore be two. Summing (5) over the support now gives size four, another contradiction. This proves the assertion.

Evaluate the square or star relation on $u-kX$ as in §3. All the involved heights are one, so a square forces $k\mid4$ and a star forces $k\mid8$. Any further vertex added to a star completes a square with the center and two of its neighbors. Thus index eight requires exactly a star. A star positively spans. Its relation is strictly positive, and its five leaf labels are independent since, after orienting the center to all plus, their row matrix is twice the identity minus the all-ones matrix.

For $k\mid4$ the table (3) has integral report after division by $k$. The all-ones table has moments $16,8,4$ according to degree, and every omitted coordinate differs from one by $4+k z_s$, a multiple of $k$. For $k=8$ and the star centered at the all-plus sign, the unit positions are precisely the empty word, four singletons and the full word. For zero extras the total is $6+10\cdot5=56$, each one-count is $2+6\cdot5=32$ and each joint 11-count is $1+3\cdot5=16$. All are divisible by eight, and adding $8z_s$ at an omitted coordinate preserves divisibility. Centers are interchanged by bit complements, which act integrally on reports. This proves existence at index eight. Taking all sixteen facets gives all three smaller indices directly.

## 5. The last index

In the star case with index eight the scale-one value of $P$ is one. At scale $n$ the six active entries need only satisfy
$$
            3x_c+x_1+x_2+x_3+x_4+x_5=n,\qquad x_i,x_c\ge0 .
$$
Every choice of integers extends uniquely by (1), with omitted entries automatically nonnegative. Thus
$$
 C(n)=\sum_{a=0}^{\lfloor n/3\rfloor}\binom{n-3a+4}{4},
 \qquad \sum_{n\ge0}C(n)z^n=\frac1{(1-z)^5(1-z^3)}.
$$
This proves the count without interpolation. The center has height zero at scales one and two in every nonnegative integer table. It occurs at scale three.

More generally, if a report with a positive lift first has positive tables at eight, its center value $P$ is one somewhere. Indeed if every $P\ge2$, the positive-table criterion at scale four in ShiftStrict gives a lift there, using $Q\ge1$. With $P=1$, every square $Q_{ij}\ge1$. The formula (1) makes all omitted entries nonnegative for any solution of the six-variable equation, since $x_c+x_i+x_j\le n$. The only positive choice at eight has all six of those entries equal to one and all omitted entries at least five. Hence every onset-eight report is a translation report.

## 6. What has been used

For completeness the last use of the positive-table criterion has a short direct alternative, supplied by the proof-synthesis group. A signed integral report $b$ with all star and square values nonnegative has a real nonnegative lift. By the alternative theorem for linear inequalities, otherwise a positive dependence of the rows would evaluate negatively on a signed representative. Normalize its entries to sum one and minimize this evaluation at an extreme point. The support then gives one of the minimal dependences of §4, contradicting nonnegativity of the corresponding star or square. Move a lift to a zero cell, which is possible by boundedness and a nonzero kernel direction when all entries are positive. At that center the five leaves have sum $P$ under pair bounds $Q_{ij}$. Maximize their sum subject to those bounds and nonnegativity. The tight-edge argument in the one-step test gives a half-integral vertex of sum at least $P$. Reduce to $P$ by half steps and use (1). Thus $2b$ has an integral nonnegative lift. If every star of $m$ has value at least two, apply this to $b=m-A\mathbf{1}/4$. Its stars are reduced by two and squares by one. Doubling the lift of $2b$ once more and adding the all-ones table gives a positive lift of $4m$.

The main classification uses the elementary table coordinates and the translation test. It needs neither a series computation nor a search over reports. The last observation about arbitrary onsets follows by either of the two routes above. The separate finite inventory identifies which templates agree in their counts.

Three internal readers independently corrected an early separating direction to $s_i(y_i-1)$. The earlier expression with $1-2y_i$ could have the wrong sign on a four-flip. The degree count in §4 also incorporates the short argument from the proof-synthesis review. These are paper results.

## Counting by the independent sets of the missing cells


## 1. Formula

Take the labelled set $J$ from the template classification. Put $I=J^c$. Join two labels when four of their five signs differ. Thus an independent set has every pair differing in two signs. Write $N,p,t,q$ for the numbers of independent sets of sizes $1,2,3,4$ contained in $I$. An independent set is a set of vertices, counted once without order. The translation reports with the same $J$ and shift four have a common ordinary count $C_J(n)$.

Define
$$
    a=N+q-3,\qquad b=11-2N+p+2q,\qquad c=-10+4N-p+t+2q.
$$
Then
$$
  \sum_{n\ge0} C_J(n)x^n =
  \frac{1+a x+b x^2+c x^3+b x^4+a x^5+x^6}
       {(1-x)^3(1-x^2)^2(1-x^3)}.                              \qquad(\text{6})
$$
In particular the first three positive readings are
$$
       N+q,\qquad 10+N+p+5q,\qquad 16+6N+2p+t+16q.               \qquad(\text{7})
$$
The corresponding reports with index two and one give $C_J(2n)$ and $C_J(4n)$. The only possibility with index eight gives the simplex count of §5.

Here is an elementary derivation for all $n$. It uses no interpolation, vertex catalogue, reciprocity theorem or asymptotic estimate.

## 2. The forbidden sets

Every maximal independent set of the sixteen-vertex graph has one of two forms.

* There are sixteen neighborhoods of a single vertex, of size five.
* There are forty slices obtained by fixing the values of two sign coordinates, of size four.

To prove it, orient one member to the all-plus sign by componentwise multiplication, preserving all distances. The other members correspond to pairs of negative positions on the five axes. Any two of these pairs meet in one position. A maximal pairwise intersecting collection consists of all four pairs at one position, or the three edges of a triangle. Indeed two intersecting pairs fix a common position. A pair missing that position must join their two remaining ends, ruling out every further pair. The first type gives the neighborhood of the four-flip retaining the common position. The second fixes the two axes outside the triangle. The listed sets are distinct, as one can also check from the coordinate signs.

Thus $I$ contains no maximal independent set of the ambient graph. At an omitted vertex, a neighborhood of the first type would give an isolated axis in its flip graph. A slice of the second type would give an independent triple of axes. Conversely either obstruction gives exactly such a set, so this is another characterization of the template condition. Every nonempty independent subset of $I$ is contained in the neighborhood of some vertex, since after orienting one member we cannot have the full triangle of flipped pairs. For each fixed size from one through four all such subsets are mutually equivalent by sign translations and coordinate permutations.

## 3. A signed table can be negative only on an independent set

Let $U=A\mathbf{1}/4$, the integral report with total four, one-counts two and joint counts one. Let $e_I$ denote the indicator table of $I$. By removing the extras in (3) we have $m=U+Ae_I$. Subtract $n e_I$ from a nonnegative table at scale $n$. The result is a signed integral table $X$ with $AX=nU$ and nonnegative entries on $J$. Conversely these conditions suffice. For each omitted label the matching identity (4) expresses its kernel row as a combination of rows in $J$ of total weight five. Applying this to $X-(n/4)\mathbf{1}$ gives $X_s\ge -n$. Thus adding $ne_I$ restores nonnegativity.

Let $D$ be the set of strictly negative cells of $X$, so $D\subseteq I$. Suppose two of them are adjacent. They agree in just one coordinate and differ in the other four. Fix their common coordinate and sign. The resulting eight labels fall into four opposite pairs, each pair agreeing in the fixed coordinate and differing elsewhere. The sum of the two entries of $X$ is the same for all four pairs, since the two rows of $V$ in each pair have the same sum. This sum is negative. Choose a negative entry from each of the other three pairs.

These three chosen labels agree on a second coordinate. To see this, orient the first of them to all plus. The other two differ from it in two of the four free positions, and these two pairs of positions meet, since the two labels are from different opposite pairs. At least one free position is unused. The four labels with both fixed signs have one member from each opposite pair. The fourth label is therefore one of the original two negative entries. This puts a full four-element slice inside $I$, which is impossible.

Consequently $D$ is independent. The converse count does not require any further restriction from $I$. A table with exact negative set $D\subseteq I$ already satisfies all active inequalities. For a fixed independent $D$ of size $l$ let $c_l(n)$ count the signed tables with *exactly* that defect set. The count is the same for any allowed $D$ of that size. Indeed the stated symmetries preserve $n\mathbf{1}/4+\ker A$ and the cell lattice. We have proved
$$
       C_J(n)=c_0(n)+N c_1(n)+p c_2(n)+t c_3(n)+q c_4(n).       \qquad(\text{8})
$$

## 4. Computing the five terms

For $l>0$ orient $D$ into the five leaves of a star. Let $h_0$ be the signed center entry. Denote the labelled leaf entries in decreasing order by $z_1,\ldots,z_5$ and put $S=\sum_i z_i$. Use this order only to take the two largest values. All assignments to the labelled leaves remain distinct. Formula (1) at $nU$ reads
$$
         3h_0+S=2n,\qquad X_{ij}=n-h_0-z_i-z_j.
$$
Nonnegativity of the ten pair cells and the required parity are exactly
$$
 \begin{split}
 h_0&=B+2j,\qquad B=2(z_1+z_2)-S,\quad j\in\mathbb Z_{\ge0},\\
 n&=3(z_1+z_2)-S+3j .                                         \qquad(\text{9})
 \end{split}
$$
When some leaf is negative, $B=(z_1-z_3)+(z_2-z_4)-z_5>0$. Thus the center is automatically positive.

For $0\le r\le5$, let $F_r(x)$ sum over $r$ labelled nonnegative integers with exponent three times the sum of the two largest, padding by zeros if necessary, minus the total of the $r$ entries. These exponents are nonnegative, tending to infinity with the largest entry. Then $F_0=1$, $F_1=1/(1-x^2)$ and for $2\le r\le5$,
$$
      (1-x^{6-r})F_r=\sum_{i=0}^{r-1}(-1)^{r-1-i}
                                      \binom ri F_i .            \qquad(\text{10})
$$
For a tuple with no zero entries, subtracting one from each entry lowers the exponent by $6-r$. The remaining tuples have at least one zero, counted by inclusion-exclusion.

Put $G_l=\sum_{n\ge0}c_l(n)x^n$. When $1\le l\le3$ the two largest leaves are nonnegative. Each negative magnitude adds its full value to $n$ in (9). Hence
$$
               G_l=\frac{1}{1-x^3}
                  \left(\frac{x}{1-x}\right)^l F_{5-l}.
$$
When $l=4$ there is one nonnegative leaf $z_1$ and four positive magnitudes $m+v_i$ with $m\ge1$ and $\min_i v_i=0$. The exponent in (9) is $2z_1+m+\sum_i v_i+3j$. Thus
$$
 G_4=\frac{1}{(1-x^3)(1-x^2)}\frac{x}{1-x}
                            \frac{1-x^4}{(1-x)^4}.
$$
Finally, with all five leaves nonnegative, (9) allows a negative center. These extra tables have exactly the one fixed defect at the center, so
$$
                        G_0=\frac{F_5}{1-x^3}-G_1 .
$$

For ease of calculation, if $D(x)=(1-x)^3(1-x^2)^2(1-x^3)$, substituting (10) gives the following coefficient rows for $D(x)G_l$ in ascending powers through six.

| $l$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | −3 | 11 | −10 | 11 | −3 | 1 |
| 1 | 0 | 1 | −2 | 4 | −2 | 1 | 0 |
| 2 | 0 | 0 | 1 | −1 | 1 | 0 | 0 |
| 3 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| 4 | 0 | 1 | 2 | 2 | 2 | 1 | 0 |

Combining these rows according to (8) proves (6). In particular the numerator may have negative coefficients, although every $G_l$ counts a genuine set of signed tables.

## 5. When can two different shapes give the same counts?

At index four two templates agree at every scale precisely when the difference of their independent-set vectors $(N,p,t,q)$ is an integer multiple of
$$
                            (1,4,2,-1).                         \qquad(\text{11})
$$
Indeed this is the whole kernel of the three displayed numerator forms. The first three readings suffice. The same criterion holds at fixed index two or one. With the coefficients $(a,b,c)$ unknown, the matrices taking them to the first three readings after subtraction of the fixed term are
$$
\begin{pmatrix}1&0&0\\3&1&0\\8&3&1\end{pmatrix},
\quad
\begin{pmatrix}3&1&0\\17&9&3\\61&41&17\end{pmatrix},
\quad
\begin{pmatrix}17&9&3\\170&130&58\\834&722&342\end{pmatrix}
$$
at indices four, two and one respectively, by (6). Their determinants are $1,-16,-1024$.

The index itself is also determined by the ordinary sequence. For instance the rational function for a translated fibre satisfies $F(1/x)=x^k F(x)$. At index four this follows from (6). Extracting every second term divides the index by two when the starting index is even, since the even projection is $(F(y)+F(-y))/2$ with $y^2=x$. Apply twice for index one. For index eight the identity follows from the simplex formula. A nonzero rational function cannot satisfy this identity with two different indices.

The one-count identity in (7) was first found in the internal proof-synthesis review. That review also supplied the short forbidden-graph test. The exact defect argument above extends this count to every scale.
