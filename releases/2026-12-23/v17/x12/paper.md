> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x12).

# Cutoff equality, palettes and overlapping windows

Equality in a chain of averaged bounds controls typical choices before it controls every choice. If the mean of a nonnegative defect is at most ε, the fraction with defect above δ is at most ε/δ. Applying this for many windows costs a factor for the number of windows unless an overlap argument saves it. We inspect the proposed rigidity argument at precisely this transition from local palettes to whole words.

## What equality forces at the sharp distance

The argument refines link classes by their neighbors, recovers the exact invisible sets and uses the product test for whole words.

**Status and sources.** The argument in this part is a proposed proof. Equations are numbered across a series of unpublished notes, and this part displays only (140) to (146). Carriers is the third part of this paper, The sharp distance at a common cutoff, which displays (112) to (123). Every other number is quoted from one of six notes, in the notation of that note. These are (27) and (28) from Complexes, (50) from Generators, (85) to (102) from Tuple, (105) from Thin, (124) to (127) from Slots, and (129) and (135) from Coverage. These estimates are not reproduced here, and the chain of notes has not been read independently as a whole. The steps that rest on them cannot be checked from this paper alone.

## 1. The structural assertion

Let a sequence of union-closed families satisfy the strict common-cutoff inequalities of Carriers, with $d=e\ln n+\kappa+o(1)$. Pass to complements of size at most $d$. The common intersection must be empty eventually, since removing even one point contradicts (112) on the reduced system. Use the same $h,\gamma=h/d,a=d-h,F,\lambda,x$ as in Tuple. Then
\[
 h=d/e+o(\sqrt d),\quad x\to1,\quad h\lambda\to2/(e+1).
\]
There are disjoint $a$-element sets $I$ covering $n-o(n)$ labels. Each has a set $T_I$ of labels outside $I$ with
\[
                   |T_I|/n=\gamma\exp((1+o(1))/h).                 \qquad(\text{140})
\]
After omitting a fraction $o(1)$ of **all** size-$d$ rows, we can arrange the following with uniform errors. Let $\mathcal S_I$ be the generators in one class of the remaining tops.

* Each remaining top has the form $I\cup S$ with $S\in\mathcal S_I$, $|S|=h$. Its unique minimum generator is $S$, its invisible set is exactly $I$ and every row of $[I,I\cup S]$ is present.
* $|\mathcal S_I|\sim aF/n$. The family $\mathcal S_I$ lies inside $\binom{T_I}h$ and contains a fraction $1-o(1)$ of it. Its immediate shadow contains a fraction $1-o(1)$ of $\binom{T_I}{h-1}$.

The control of the shadow is in relative size. A sparse deletion can prevent an exactly complete shadow on any large palette.

## 2. Near equality and a colored link

By (126) in Slots we have the three scalar limits and (127). By (129) and (135) in Coverage, $F\sim H_{\mathrm{all}}$ and $A\sim dF$. We describe what else must be tight in (118). Take a slow diagonal of the choices of Carriers §§4–8. For each fixed $M$ the sum of normalized nonnegative losses in the sharp estimate is at most $O(1/M)+o_M(1)$. Let $M$ increase sufficiently slowly that these losses and the specified errors tend to zero. This works simultaneously for finitely many orders on the alphabet. The tuple length $k$ stays between $\lceil(\ln d)^7\rceil$ and twice this number. Factors depending only on $M$ in polynomial error bounds may be kept below $\ln d$ by the same choice. All final structural assertions are intrinsic.

Repeat the retained projection in (118) with a refinement. In cell $W$ let $N_W(P)$ denote the union of the neighborhoods of the entries of $P$ in the pair graph of Carriers §2. At fixed $W,P$ and remaining rank $j$ also record the color
\[
                         C=Y\cap N_W(P).
\]
Here $Y$ is the projected top. Every letter in $C$ is redundant for generation of $Y$ once $P$ is present. This follows separately for each letter by admissibility and remains true after adjoining any others. Thus a canonical completion $Q$ stays canonical at $P\cup C$.

For each deletion $R=Q-z$ use the row
\[
                     D=\operatorname{cl}_W(P\cup C\cup R).
\]
It is proper, reaches $Y$ on adjoining $z$ and has rank at least $j-1$ at $P$. Indeed any shorter completion to $D$ could be used with $z$ to improve $Q$. The row recovers $C=D\cap N_W(P)$ and then its canonical completion $R$ at $P\cup C$, by heredity. Hence the charges are disjoint over colors and ranks at fixed $P$. They have no carrier in common with the selected list, and short-row overlap is still bounded by (124). This proves the same (125) with the refined projection cost.

Here are the details for reusing (118).

1. The coarse estimate (89) is monotone as a class is subdivided. Each genuine occurrence still has the same completion $S_Y\setminus B$. The logarithmic replacement of class counts by genuine counts still costs at most the nongenuine probability by the same inequality in each subclass.
2. In the suffix experiment replace $(W,J)$ by $(W,J,C)$ as the mark. For each word and fixed $W,J$, the completion already determines its top by closure. Thus it determines its color and the ambiguity estimate (99) is unchanged. The weights in (97) are unchanged.
3. For a given split and prefix through the penultimate letter, all regular genuine witnesses in a cell have the same immediate deletion and the same invisible set. For any allowed $J$ from that set the last letter $z$ cannot neighbor a letter of $P$. Such adjacency would make it redundant in its chosen completion. Thus the color for each $J$ is fixed by the immediate deletion. The witnesses for all those marks still have identical witness-letter sets, and there is exactly one corresponding color per $J$. The grouping, trimming and insertion estimates of Tuple §7–8 apply as written with this interpretation. In particular the missing-word boundary still costs at least $(1-o(1))\lambda/2$ in normalized shadow excess.
4. Initially the excess estimate required in this experiment is $O(1/d)$. This follows from (123), (125) and the base price in (94)–(95), now with a further nonnegative gain from subdivision. The estimates discarding rare logarithmic or test failures in (96)–(98) use only this bound, the base comparison and the unchanged candidate law.

Thus the original and the refined argument can both be used. They saturate the same endpoint. We use the refinement for one entropy and the original for the remaining estimates.

## 3. The equality losses and the sampling law

Retain the terms discarded in (94)–(95). First, replacing $g$ by $d$ in the price costs at least $c(d-g)/d$ on genuine occurrences since $j\sim h$ and $\pi\le1$. Second, the argument of Coverage §1 gives a fixed positive gain on the extra ranks, including the strict exponential remainder on genuine occurrences. Consequently
\[
 \mathbb E_{\mathcal F}(d-g)=o(1),\qquad
 \Pr(\text{retained high},\ j\ge h-s(P)+2)=o(1/d).                 \qquad(\text{141})
\]
For the first assertion we detail why one may use all $\mathcal F$ tops even in the tails. The replacement of $g$ costs at least $c(d-g)/d$ on **every high occurrence** if one first uses the price $j/((d-k)\pi)$. Indeed $j\ge h-k$ and $\pi\le1$, and the coarse lower bound (89) already holds with $d$ in the denominator. The subsequent treatment of nongenuine occurrences and extra ranks is unchanged. Almost every tuple on $\mathcal F$ is retained high up to the negligible errors of Carriers §§4–5, uniformly in aggregate even after multiplication by $d$. Top weights $g/A$ are comparable to $1/F$ there.

For the logarithmic terms use the following exact law to avoid a size bias. Write $S$ for a uniform ordering of the global canonical generator of a uniform top in $\mathcal F$. First sample an invisible incidence $(Y,y)$ uniformly instead, and then order its generator. This weights each top by $|I_Y|/\sum|I_Y|$. Independently draw a pattern $b$ of Tuple §6 with $l$ displayed generator letters and $u$ invisible slots. Put $B=S_{1:l}$ and $Q=S_{l+1:h}$.

For $u\ge2$ set the first invisible label of $J$ to $y$ and sample the rest without replacement from $a-1$ slots, of which $|I_Y|-1$ are the other invisible labels and the rest are blank. Require no blank, an admissible top and a clique $J$. Otherwise, including when $u<2$, record just failure. Write $Z'$ for $(W,J)$ on success or the failure symbol. We condition throughout on the pattern. The failure probability is $O_M(k^3T/d)$ by (85), (92) and the pair test, with $T=(\ln d)^2$.

Here is the measure comparison. At each fixed successful $W,J,b$ the posterior on tops is uniform on the $M_{W,J}$ admissible tops with $J$ invisible in that cell, and every generator order is allowed. For a fixed ordered prefix after merging $J,B$, summing over the remaining $j!$ orders gives weight
\[
 \frac{(h)_l(a)_u}{(d)_k}
 \frac{1}{(\sum |I_Y|)(a-1)_{u-1}(h)_l}
       =\frac{a}{(\sum |I_Y|)(d)_k}
       \le (1+O(1/d))\,\frac1{q_F}\frac{g}{A(g)_k}.
\]
The sum here is over $\mathcal F$. The comparison also holds before the clique and admissibility tests on nonblank samples. Blanks alone cost $O(k/d)$ by (85). For successful samples, failure of the high or reading tests costs $O(d^{-50})$ in aggregate, since the clique is already required. Indeed a generator letter drops after every other chosen singleton. Invisible letters can be moved first. Thus exactly as in (95) we can extend the sums to all ordered $B$ at fixed $W,J$, with negligible cost even against $O(d^2)$ logarithms. The multiplier for the original price law may depend on $W$, but is constant on this fiber. These facts allow upper bounds on nonnegative losses to pass from the original law to this one.

Use $\mathbb E_s$ for expectation restricted to success, without renormalizing. For random conditioning data we write $\mathsf H_{W,J}$ for the entropy under that particular conditional distribution. Then
\[
 \begin{split}
 &\mathbb E_s\ln(M_y/M_{W,J})=o(1),\\
 &\mathbb E_s\big[\mathsf H_{W,J}(B)-(l/h)\ln(h!M_{W,J})\big]=o(1),\\
 &\mathbb E_s\,\mathsf H_{W,J,B}(C)=o(1).                          \qquad(\text{142})
 \end{split}
\]
Here $M_y$ counts all $\mathcal F$ tops at which $y$ is invisible. The first loss occurs in (95) with factor $j/h=1-o(1)$, and the second is the exchangeable prefix entropy loss in that equation. The third is the exact drop in average log-count from refining the genuine count $M_{JB}$ by color, after the same replacement of full counts by genuine counts. The error of the replacement is bounded by (92). All three losses are nonnegative. Their price multiplier after multiplication by $d$ stays bounded below. The only positive mark error is bounded by (91). Thus (126) forces (142).

## 4. One mark predicts the exact invisible set

In an admissible rich top a visible label has a preimage through any invisible first label. Take a maximal proper subrow missing the visible label. Thus the visible label must be light after that first letter and cannot be adjacent to it. A pair of invisible labels with one light ordering gives an extra rank, as in Coverage §1. The same holds for an invisible label followed by a visible label which belongs to no minimum generator, since the latter would then be a light nondrop. Using (141) and $|I_Y|\ge .001g$ yields
\[
 \begin{split}
 &\mathbb E_{Y,y}|(I_Y-\{y\})\setminus N_W(y)|=o(1),\\
 &\mathbb E_{\mathcal F}\#\{\text{visible letters in no minimum generator}\}=o(1).
                                                                    \qquad(\text{143})
 \end{split}
\]
For instance each ordered offending pair has probability $1/(A(g-1))$ in the first two slots. Its extra rank persists except for the negligible heavy drops. Rich tops are never set aside for a large active component. Multiplying the $o(1/d)$ probability by $O(dA)$ and then dividing by $\sum|I_Y|\asymp dF$ proves the first assertion. The discarded inadmissible rich tops cost less than this error.

Consequently $I_Y=\{y\}\cup(C\cap N_W(y))$ with probability $1-o(1)$ in the successful experiment. The last entropy in (142) lets us predict $C$ from $W,J,B$ with error $o(1)$, by choosing its most likely value. Indeed $1-\max p_i\le-\ln(\max p_i)\le \mathsf H(p)$. Hence the exact $I_Y$ is predictable there as well.

To remove $B$, take any binary function $f$ of $I_Y$, allowed to depend on $W,J,b$. Conditional exchangeability given $f$ gives
\[
 \mathsf I_{W,J}(B;f)\le \mathsf H_{W,J}(B)
              -(l/h)\ln(h!M_{W,J})+(l/h)\ln2 .
\]
The right side has vanishing mean by (142). Yet a predictor for $I_Y$ predicts $f$ with error $o(1)$, so its remaining binary conditional entropy also has vanishing mean. If a positive fraction of posteriors of $I_Y$ given $W,J,b$ had largest atom at most $1-\eta$, one could split each such posterior into two sets of mass at least $\eta/2$ by taking successive atoms. The resulting $f$ contradicts these two entropy bounds. Thus the mean error in predicting $I_Y$ from $W,J,b$ alone tends to zero.

The successful posterior is a uniform restriction of that given $y$ alone, with variation distance $1-M_{W,J}/M_y$. Its mean tends to zero by (142), and failure has probability $o(1)$. It follows in particular that
\[
  \text{one invisible mark }y\text{ predicts }(W,I_Y)
                       \text{ with mean error }o(1).                \qquad(\text{144})
\]
Indeed the largest posterior atom changes by at most the variation distance. Also $M_y\sim aF/n$ in probability under the marked law by (91). For a random marked top the exact class with its pair $(W,I_Y)$ therefore has size $(1+o_{\mathbb P}(1))aF/n$, and its uniform law has distance $o_{\mathbb P}(1)$ from the law given $y$. Every member of that exact class has this same mark.

## 5. Entropy across every division of the word

Return to the **uncolored** classes in the retained proof. On each readable class with remaining length $j$, give the ordered canonical completions $Q$ their uniform law. Let $c_1\ge\cdots\ge c_j$ be the successive conditional entropies, $r=(j!M_{\mathrm{cl}})^{1/j}$ where $M_{\mathrm{cl}}$ counts tops in the class, and $e=\ln r-c_j$. Write $\Delta$ for its shadow excess, so $0\le e\le\Delta$ by the entropy calculation in (27). Write $m'=j-t+1$ with $t$ the suffix length in Tuple. The exact upper value of the middle expression of (28) before its final inequality is
\[
 \Delta-e+c_{m'}-c_j
   =\Delta+\frac{t-1}{m'}e-\frac{A_*}{m'},\qquad
 A_*=je-m'(c_{m'}-c_j)
    =\sum_{i\le m'}(c_i-c_{m'})+\sum_{i>m'}(c_i-c_j)\ge0.            \qquad(\text{145})
\]
Define the measure $\nu_{\mathrm{cl}}$ on these classes by their accepted ordered incidence weight from (97), divided by $\lambda$. Its total mass tends to one. By (98) and the retained estimate (118) at equality,
\[
        \int\Delta\,d\nu_{\mathrm{cl}}\le\lambda/2+o(1/d).
\]
Indeed (126) leaves $o(1)$ tolerance after multiplication of the projected price by $d$. The base price is at least $U_k^r-q_F x/(\gamma d)-o(1/d)$ and the readable excess has multiplier at least $1-o(1)$ by (89). Here (98) is applied to the retained classes with recomputed counts. On the other hand (101)–(102) force the total boundary cost **before** (100) to be at least $(1-o(1))\lambda^2/2$. In (100) apply (145) on the full distribution of each class, then restrict to good pairs on the boundary side. For a discarded class take boundary zero and the same nonnegative upper bound. This gives
\[
  (1-o(1))\lambda/2\le(1+o(1))
        \int\left(\Delta+\frac{t-1}{m'}e-\frac{A_*}{m'}\right)d\nu_{\mathrm{cl}}.
\]
Since $t=O(\ln d)$ and $m'\asymp d$, this forces $\int A_*\,d\nu_{\mathrm{cl}}=o(1)$.

By symmetry of each word law, the mutual information in any split into lengths $v,j-v$ with $v\le j/2$ is
\[
        \sum_{i=1}^v(c_i-c_{j-v+i})
                \le A_*+(t-1)(c_{m'}-c_j).
\]
Use $c_{m'}-c_j\le je/m'$ in the last term. Thus even the maximum information over splits has mean $o(1)$. We need a conclusion independent of the growing length.

## 6. A product test

Use the product test of [Harrow and Montanaro](https://arxiv.org/abs/1001.0017). We include a sufficient estimate using the Schmidt expansion method of [Soleimanifar and Wright, Theorem 15](https://arxiv.org/pdf/2201.01824#page=10). It is the dimension independence that matters here. We need only real finite-dimensional vectors.

For a symmetric probability law $\pi$ on words of length $j$, set $\psi=\sqrt\pi$ coordinatewise. Let $S_i$ interchange the $i$th coordinates of two copies and define
\[
        P=\prod_{i=1}^j(1+S_i)/2,\qquad
        b(\psi)=\|P(\psi\otimes\psi)\|^2 .
\]
The factors are commuting orthogonal projections. Hence $b$ is the average inner product with the words obtained by swapping any subset between copies. Mutual information $o(1)$ across a split makes the law $o(1)$ in total variation from the product of its two marginals, by Pinsker. Their square-root vectors are therefore $o(1)$ apart in Euclidean distance. The double copy of that product is fixed by the corresponding swap. Uniform small information over splits gives $b(\psi)=1-o(1)$.

For completeness, Schmidt-decompose the first coordinate,
$\psi=\sum_i\sqrt{p_i}\,a_i\otimes b_i$ with orthonormal systems and decreasing weights summing to one. Direct expansion gives
\[
       b(\psi)\le\sum_i p_i^2 b(b_i)+\sum_{i<j'}p_i p_{j'} .
\]
The diagonal terms are exact. In a mixed term, after symmetrizing the first coordinates, the remaining projection factors through the symmetric subspace of the two entire tails. The squared norm of the symmetric projection of $b_i\otimes b_{j'}$ for $i\ne j'$ is $1/2$, giving the indicated bound for each unordered pair. Since $\sum p_i^2\le p_1$,
\[
       1-b(\psi)\ge(1-p_1)/2+p_1^2(1-b(b_1)).
\]
Iterating the leading choice gives $1-b(\psi)\ge(1-\omega^2)/4$, where $\omega$ is the squared overlap with the resulting product vector. This follows by using $(1-p_1)/2\ge(1-p_1^2)/4$ at every step. Thus $\psi$ is $o(1)$ in norm from a product of unit vectors, which can be taken nonnegative by taking absolute values.

By exchangeability every permutation of the factors $\phi_i$ of this product has inner product at least $1-o(1)$ with the original product, uniformly. Taking negative logarithms and using $1-u\le-\ln u$ on each inner product gives $\sum_i\|\phi_i-\phi_{\sigma(i)}\|^2=o(1)$ for every permutation. Averaging shows that one factor can replace all others with summed squared difference $o(1)$. The product inner product then tends to one. Squaring coordinatewise, we obtain total variation $o(1)$ from a single iid word law.

Applying this to §5 gives, in $\nu_{\mathrm{cl}}$ mean, distance $o(1)$ to the nearest iid power. This follows by Markov and boundedness, since every sequence of classes with vanishing maximum information satisfies the deterministic conclusion.

## 7. From a tuple to one mark

Continue with the marked law of §3. Given $y$ alone let $r_y=(h!M_y)^{1/h}$, and write $c_h(y)$ for the final conditional entropy in its uniform word. By the coarse classes in (105),
\[
                  0\le\mathbb E[\ln r_y-c_h(y)]=O(1/d).
\]
With the pattern fixed, the information in $Z'$ about the word given $y$ is $o(1)$ on average over patterns. In fact a successful observation restricts the uniform distribution to the $M_{W,J}$ tops, with divergence $\ln(M_y/M_{W,J})$. If failure has conditional probability $f_y$, the failed posterior has density at most $1/f_y$ against the initial law. Its weighted contribution is at most $f_y\ln(1/f_y)$. Now use (142) and concavity.

We obtain, with all information and expectations averaged over the pattern and the mark,
\[
       \mathsf H(B\mid y,b)\le\mathbb E[l\ln r_y]+o(1),\qquad
       \mathsf I(B;Q\mid y,b)=o(1).                                \qquad(\text{146})
\]
Indeed for successful observations the second line of (142) gives the first bound after conditioning on $Z'$, using $M_{W,J}\le M_y$. On failures use $l\ln n$. The excess costs at most
\[
 O(k\Pr(\text{failure}))+
           O(k/h)\mathbb E|\ln(m M_y/F)|=o(1)
\]
since $\ln(n/r_y)=-\ln p_*-\ln(m M_y/F)/h$ and (105) applies. Forget $Z'$ using the preceding information bound. Finally, conditional on $y$, the word is exchangeable. Even when $Q$ is exposed first, each subsequent letter of $B$ has conditional entropy in the chain at least $c_h(y)$. This proves the second part of (146).

In particular the law of $Q$ given $y,b,Z',B$ is close in mean variation to its law given just $y,b$, by the chain rule and Pinsker. On success with a readable tuple, that first law is uniform over the genuine ordered completions. At a fixed readable class the full uniform law differs by the nongenuine fraction. Its integrated cost is $o(1)$ by (92), (97). In detail the probability of each genuine occurrence in §3 is $aF/\sum|I_Y|=1+O(1/d)$ times its weight in $\nu_{\mathrm{cl}}$, by the displayed change of measure. Thus this comparison and the product conclusion of §6 apply in the marked law. Test failures have probability $o(1)$.

It follows that $Q$ given $y,b$ is close to an iid power in mean variation. One may choose the best such power for each $y,b$, since the mean distance using the random conditioning data is already $o(1)$. As $l<j$ and the word given $y$ is exchangeable, $B$ has the same law as the first $l$ letters of $Q$. By (146) the full ordered word given $y$ is therefore close to a single iid product in mean variation. This final word law is independent of the pattern, so we may minimize over the power without specifying $b$.

## 8. Flattening an iid approximation

Suppose a uniform law on $M_0$ words has variation distance $o(1)$ from $\nu^{\otimes h}$. For iid $X_i$ with law $\nu$, we have
\[
                \sum_{i=1}^h\ln\nu(X_i)+\ln M_0\to0
                    \quad\text{in probability}.
\]
Indeed the iid law lies in the support of the uniform law with probability $1-o(1)$, and there the density ratio of the uniform to the iid law tends to one in iid probability by the variation bound.

Subtract an independent copy, and put $D=\ln\nu(X)-\ln\nu(X')$. The characteristic functions $(\mathbb E\cos(tD))^h$ tend to one uniformly on $[0,1]$, since the differenced sums tend to zero in probability. The base is nonnegative since it is a squared characteristic-function modulus. Hence $h(1-\mathbb E\cos(tD))=o(1)$ uniformly on this interval. Integrating and using $1-\sin u/u\gtrsim\min(u^2,1)$ gives
\[
                         h\,\mathbb E\min(D^2,1)=o(1).
\]
Choose $c$ by averaging over $X'$ and put $T=\{v:\nu(v)>0,\ |\ln\nu(v)-c|\le1\}$. We have $\nu(T^c)=o(1/h)$ and
\[
             \sum_{v\in T}(\sqrt{\nu(v)}-e^{c/2})^2=o(1/h).
\]
Normalizing the constant vector changes this bound by at most a fixed factor by the reverse triangle inequality. Thus the squared Hellinger distance to uniform on $T$ is $o(1/h)$ and the product distance in variation tends to zero. For two uniform laws, variation distance is one minus the size of the intersection of the supports divided by the larger support size. Consequently $|T|^h/M_0\to1$ as well.

By (144) and §7, apply this conclusion to the ordered words in each typical exact class $(W,I)$. Throughout, a property holds for typical classes if the mass of exceptions under uniform sampling of a rich top tends to zero, with all errors made uniform by discarding a further vanishing fraction. This follows from convergence in probability by a slow choice of tolerances. The marked and uniform top laws differ by $O(1/d)$ in variation. A typical class has size $M_I\sim aF/n$ and its uniform ordered words differ by $o(1)$ in variation from uniform on $T_I^h$, with
\[
             |T_I|^h\sim h!M_I,\qquad
             h\ln\frac{|T_I|}{n\gamma}=x+o(1)=1+o(1).
\]
A canonical generator in this class always avoids $I$. Removing the $O(d)$ labels in $I$ from $T_I$ changes its power by a fraction $O(hd/n)=o(1)$.

## 9. No choice of alphabet order can change a positive fraction of the words

For two arbitrary sequences of alphabet orders apply the preceding argument separately. The exact classes $(W,I)$ and their weights are intrinsic. Couple the corresponding unordered generators by using the same top. In a fixed class the two generators lie in the same $(h+q)$-element set of visible ordinary labels, where
\[
                          q=g-h-|I|\ge0 .
\]
This number is constant in the class and $O_{\mathbb P}(1)$ by (85). Thus at most $q$ letters of one generator can be missing from the other.

Let $T,T'$ be the two palettes for this class. Restrict first to $q\le K$ for any fixed $K$. With probability $1-o(1)$ the second generator lies inside $T'$, so by the first product approximation
\[
              \Pr\big(\operatorname{Bin}(h,|T\setminus T'|/|T|)>K\big)
                          =o(1).
\]
Hence $h|T\setminus T'|/|T|\to0$. Indeed a success probability at least $\eta/h$ for fixed $\eta>0$ would give positive limiting probability of more than $K$ successes, by the binomial formula. The same applies in reverse. Thus the powers of the two palettes, and therefore the actual ordered codes, coincide up to $o(1)$ of their mass. Every common word gives the same top by global generation. Letting $K$ increase proves that the two orders agree on all but $o(F)$ tops.

This holds for arbitrary sequences of orders, including the one maximizing disagreement with a fixed order. A uniform random alphabet order changes the canonical choice on any top with two distinct minimum generators with probability at least $1/2$. Compare the fixed choice and any one alternative using the earliest letter of their symmetric difference. It follows that all but $o(F)$ tops have only one minimum generator.

By (141) and (143), on all but $o(F)$ rich tops we have $W=\varnothing$ and every visible letter is active. Uniqueness then makes the visible set exactly the minimum generator, so $|I_Y|=a$. Each visible letter must form a singleton gap. Otherwise the other visible letters would still meet every gap, contrary to rank $h$. Hence all immediate deletions at visible letters occur, and intersections give the entire interval $[I_Y,Y]$. When $W=\varnothing$ every lower subrow lies in this cell, so the invisible set here is also the global invisible set.

## 10. Disjointness and the shadows

Take all typical classes with $W=\varnothing$, $|I|=a$, retaining (140) and the uniform approximations in §8. Their sizes are uniformly $(1+o(1))aF/n$. Each label in such a core belongs to every top of its class. If $r_y\ge2$ is the number of these cores containing $y$, then
\[
 h_y^L-b_L\ \ge\ (1-o(1))r_y aF/n-(1+o(1))dF/n
                         \ \gtrsim\ r_y dF/n .
\]
Indeed $b_L\sim dF/n$ by (85) and (129), and $a/d\to1-1/e>1/2$. All core labels are ordinary. By (127) we conclude that $\sum_{r_y\ge2}r_y=o(n/d)$. Discard every class meeting any other retained core. This removes at most $o(n/d)$ classes, or $o(F)$ tops. The remaining disjoint cores number $(1+o(1))n/a$ and cover $n-o(n)$ labels.

Finally keep just the top words inside their respective palettes. The variation estimate in §8 removes a uniform fraction $o(1)$ there. Repeated letters have iid probability at most $\binom h2/|T_I|=o(1)$, so passing to unordered subsets yields the claimed density among $h$-sets. Deleting a uniform letter from a uniform $h$-set gives a uniform $(h-1)$-set. This proves the shadow estimate, including exact presence of every realized lower face attached to its core by §9. Each omission here is relative to $F$, which is asymptotic to the number of all tops by (135). $\square$

The conclusion gives relative structure of the entire retained family also, since $b=o(F)$ by (50). It gives no comparison of frequencies among the original sets smaller than $r$.

## Stability, one false strengthening, and the integer threshold

**Status and sources.** The arguments in this part are proposed proofs. They concern four models defined in the unpublished notes PaletteBound, Complexes, MixedBlocks and Neighbors, and the models are not restated here. The estimates (13) and (18) are quoted from PaletteBound, (37) from Complexes, and (45) and (47) from Neighbors. None of this material is reproduced here, and the chain of notes has not been read independently as a whole. The steps that rest on it cannot be checked from this paper alone. The upper construction and the cyclic construction, called Cyclic in section 3, are not in those notes. They are printed in the companion paper D22 of this collection, *The sharp distance to a common failing cutoff*, as Proposition 16.1 and Theorem 15.1. The numbers (34) and (38) in section 3 belong to the cyclic construction and are the sufficient inequality (60) and the score estimate (64) of that paper. This part displays only (48) and (49).

Use natural logarithms. Let $d$ be the distance from ground size to cutoff, $L=\ln n$, and
\[
 \kappa=e\left(1+\ln\frac{1+1/e}{2(1-1/e)}\right)
            =2.9324543087\ldots .
\]

## 1. What the additive constant determines

For any one of the models in PaletteBound, Complexes, MixedBlocks or Neighbors, let $d_{\min}(n)$ be its minimum integer distance giving strict simultaneous failure. For a sequence-based condition, the lower bound below is interpreted along all admissible sequences with their fixed constants. The upper construction gives
\[
          eL+\kappa-o(1)\le d_{\min}(n)
                      \le \left\lceil eL+\kappa-3/L\right\rceil.       \qquad(\text{48})
\]
In particular if the fractional part of $eL+\kappa$ stays bounded away from zero, the minimum eventually equals $\lceil eL+\kappa\rceil$. For the models with just the finite structural conditions of MixedBlocks and Neighbors the minimum is well-defined for each large $n$. In either of those models
\[
 \liminf_n(d_{\min}(n)-eL)=\kappa,\qquad
 \limsup_n(d_{\min}(n)-eL)=\kappa+1 .
\]
Indeed the phases of $e\ln n+\kappa$ approach every fixed fraction from increments tending to zero. Apply (48) on phases approaching a fixed interior fraction and then let the fraction approach each endpoint. The lower error in (48) gives no exact formula on every shrinking neighborhood of an integer.

There are sequences with $d=eL+\kappa+o(1)$ and strict simultaneous failure. For example take phases just below successive integers with differences tending to zero and use the upper construction. One may also take a sequence with fixed positive slack at each stage and let that slack decrease slowly.

## 2. What near equality forces

Now assume $d=eL+\kappa+o(1)$. In all four proofs use $F,\lambda,x,\gamma$ with the normalization in the final single-level estimate. In particular in MixedBlocks and Neighbors use $F=F_h$ **after the specified omissions**. The actual sizes in the last three notes differ from the potential sizes in the first. All four arguments imply
\[
 h-d/e=o(\sqrt L),\quad x\to1,\quad
                 h\lambda\longrightarrow\frac{2}{e+1}.               \qquad(\text{49})
\]
The quadratic term gives the first claim. In (18) equality is then forced in $xe^{-x}\le1/e$, and the maximum is strict with $xe^{-x}\to0$ at infinity. This gives the second. Use $\lambda=(n/a)\gamma^h e^x$ and $h\ln(1/\gamma)=L+\kappa/e+o(1)$ for the third.

**Potential choices.** In PaletteBound each of the two lower estimates must be sharp separately, since the limiting sum exhausts the available $x/\gamma$. Therefore
\[
              K_h/F\to\frac e{e+1},\qquad
               n'A_{h-1}/F\to\frac {e^2}{e+1}.
\]
Retaining the negative heavy term of (13) gives $1-W=o(1/h)$. If $N$ counts shared light $h$-sets then $(K_h-dN)/F=o(1)$. For $r(S)\ge3$ its contribution to this difference is at least $(a-o(1))(r(S)-2)$, by $(n'-d)/m=a-o(1)$. Thus $\sum(r(S)-2)_+=o(F/h)$. Heavy occurrences have weight $o(F/h)$ as well. With $M$ the count of all palettes surviving $h$ iid uniform labels, this proves
\[
                    \mathbb E(M-1)_+\sim\Pr(M\ge2)\sim\lambda^2/2.
\]
The repeated-draw estimate in section 4 there is negligible at this scale.

**Actual choices.** In Complexes, MixedBlocks and Neighbors, $A_h/V_h=O(\lambda\ln h/n)=o(\lambda^2)$ by the budget, taking $A_h=0$ in Neighbors. Consequently (37) forces $\Delta\ge(1-o(1))\lambda/2$. In the combined estimate both terms must again saturate. In the notation for the chosen level, with $A_{h-1}$ the charged shared faces,
\[
           \Delta\sim\lambda/2,\qquad
           nA_h/F=o(1),\qquad nA_{h-1}/F\to e^2/(e+1).
\]
This identifies the shadow excess as the price for avoiding an actual double occurrence at the top level. In Neighbors this assertion concerns the substantial shared faces of (45).

**Class weights.** In each case take a class at the final level with probability $w_i$ proportional to the count used in that note. The estimates give
\[
 \sum w_i\ln^+(m w_i)=o(1),\qquad
                   p_i=\gamma(1+1/h+o_{\mathbb P}(1/h)).
\]
In PaletteBound the heavy terms cost at most $(1-W)\ln m=o(1)$, using the sharper weight estimate above. For disjoint cores the label estimate $\mathbb E|c-1|=o(1)$ gives $mw_i\to1$ in probability under the class weights, by summing $|mw_i-1|/m$ and using the resulting bound on the total variation from the uniform class law. For Neighbors, equality in (47) forces the negative part of the logarithmic sum to vanish as well. In all cases use $h\ln(p_i/\gamma)=x+\ln(mw_i)+o(1)$ and (49).

## 3. Large factorial moments remain possible

The following adversarial example applies to the **potential-palette** model with exceptional tops in PaletteBound. It shows why counting pairs directly does not give a stability theorem.

Use a diagonal sequence of the cyclic construction with $d=eL+\kappa+o(1)$ and uniform positive score at least $M n^{-o(1)}$, where $M=\binom kh$ and $k=\lfloor pn\rfloor$ are as in Cyclic. To see such a choice, at stage $j$ take $d=\lceil eL+\kappa+1/j\rceil$ and $h$ nearest $d/e$, with the phase inside the ceiling approaching an integer from below to within $1/j$. Take $n$ sufficiently large at each stage that (34) has a fixed positive slack depending only on $j$ and the score has the indicated bound by (38). For example require $E_y\ge M n^{-1/j}$ at that stage.

Select $t=\lfloor n^{4/5}\rfloor$ ordinary blocks. Change their **model palettes** to one common $k$-set $T'$ disjoint from all of them. Choose its size in each remaining block proportionally, up to one rounding unit, by rounding down and distributing the remainder. Then for each old palette $T_j$,
\[
                  |T'\cap T_j|\le (p^2+o(1))n
\]
uniformly, since the old palettes are unions of blocks, the discarded fraction tends to zero, the aggregate rounding error is $O(n/a)=o(n)$, and the old palette sizes are at most $(p+o(1))n$.

Keep the old family. The original tops of these $t$ blocks now count as exceptional, at most $(1+o(1))tM=o(F/d)$. Add the rows with each chosen core and at most $h-1$ optional labels from $T'$. Also include the subsets of all cross intersections of these new rows with different-core class rows, old and new. This closes the system. Intersections with the same core remain within an existing class layer, and the previously added small rows already form a downset.

The new class layers cost at most $tM n^{-1+o(1)}$. New against new at distinct cores costs no more than one more $(h-1)$-truncation of $T'$. For a different old core $C_j$, a subset of a cross intersection with $h-v$ common optional labels has $v\ge1$. At most $v+1$ points come from the new core, using the old optional capacity, and at most $v-1$ come from the old core, using the new optional capacity. The total cost per ordered pair of blocks is at most
\[
 \sum_{v=1}^h\binom{|T'\cap T_j|}{h-v}(a+1)^{2v}
                         \le M n^{-2+o(1)}.
\]
Indeed enlarge the common size to $(p^2+o(1))n$, compare the full $h$-layers by products, giving $M(p+o(1))^h=M n^{-1+o(1)}$, and sum a geometric bound with ratio $O(h(a+1)^2/n)$. The total addition is at most $M n^{-1/5+o(1)}$, smaller than every original score. The new rows are lower, since cross intersections are proper.

Every modeled palette weight still satisfies $mw_i\to1$ uniformly. But they include $t$ copies of the same event, so for the survivor count $N_{\mathrm{surv}}$,
\[
               \mathbb E\binom{N_{\mathrm{surv}}}2\ge\binom t2(k/n)^h=n^{3/5+o(1)} .
\]
Here the random variable in the binomial coefficient is the number of surviving palettes, unrelated to the deterministic layer size. Rare very large overlaps coexist with the sharp survival probability. No convergence of the second factorial moment follows.

## The sharp distance at a common cutoff

**Status and sources.** The argument in this part is a proposed proof of (112). This part displays (112) to (123). Every other number is quoted and not reproduced here. Preimage is Part I of the companion paper D28 of this collection, *Unused preimages and the common cutoff in union-closed families*, which prints (7), (8) and section 4 under the same numbers. The cyclic construction for the matching upper bound is Theorem 15.1 of the companion paper D22, *The sharp distance to a common failing cutoff*. The other numbers come from unpublished notes. These are (U4), (U14) and (U22) of the note Unrestricted, (18) of PaletteBound, (50), (53) and (64) of Generators, (66) of the note MarkedChoices, (85) to (102) of Tuple, (108) and (109) of Thin, and section 2 of Triple. The chain of notes has not been read independently as a whole, so the steps that rest on it cannot be checked from this paper alone.

## 1. Result and plan

Let $\mathcal U$ be a finite union-closed family on $n$ labels. Suppose for some positive integer $r$,
\[
    |\{U\in\mathcal U:x\in U,\ |U|>r\}|
          <|\{U\in\mathcal U:x\notin U,\ |U|\ge r\}|
                  \qquad\text{for every }x .
\]
Put $d=n-r$, $L=\ln n$, $p_0=1/e$. The proposed unrestricted theorem is
\[
    d\ \ge\ eL+\kappa-o(1),\qquad
    \kappa=e\left(1+\ln\frac{1+p_0}{2(1-p_0)}\right)
                      =2.9324543087\ldots .                         \qquad(\text{112})
\]
The cyclic construction supplies the matching constant up to integer rounding. No symmetry, prescribed block structure, or condition on generators is assumed here. This is a statement about the strict comparison at one cutoff.

We use Tuple and Thin, including their earlier dependencies. They give two separate experiments. The first already pays for missing extensions. The second locates many short lower rows because two sets of predictions agree. Their entire remaining cost would suffice for (112). A capacity at a short row can, however, be used by a terminal of low rank in the signed projection. We recover the cost by treating large groups of interchangeable labels separately. The directed count in Generators gives a strict margin on these groups. A preliminary pass uses half the available short-row costs to bound their total scale. With that bound we can vary a tolerance a second time and recover the full price of the rows selected in Thin.

The simultaneous prediction argument draws on a marked-row argument. For the low terminals a rotation at a unique giant gap was proposed. The proof below uses whole connected components for the directed count and a separate argument with several choices for the low terminals.

## 2. Set-up and the pair graph

Take $d\le eL+O(1)$ and normalize the retained complements as in Tuple. Use its (85) and notation $h,a=d-h,\gamma=h/d,V_j=n^j/j!,F,\lambda=F/V_h,m=n/a,p_*,x,q_F=dF/A$. Thus $h\sim L$, $\gamma\to p_0$, $F\asymp H$, $\lambda\asymp1/d$, $x=O(1)$. Here $H$ counts the large-cell tops, $A$ is the sum of their ordinary sizes and $F$ counts the rich tops in $\mathcal F$. We have $Nb_L=A+O(H)$ and $Nb_L\le A+O(d^{-90}H)$. A cell has heavy intersection $W$ and ordinary top size $g=d-|W|\ge .999d$. Unqualified closure, rank, preimage and size here refer to the **projected cell**. For a global assertion restore $W$. All lower rows used for payment are in large cells.

Use the tests of Tuple, section 3. For ordinary labels $u,v$ draw an edge in the graph for $W$ if the second step is heavy in both orders $(u,v),(v,u)$. For each row take the induced graph. Ignore in top counts the following exceptions.

* Dirty tops and those of initial cell rank below $h$ have total ordinary mass $O(d^{-90}A)$ by (U4), (50), (66).
* Ignore any top with an ordered pair such that the second letter is heavy and has a preimage through the first. By (8) of Preimage and a union bound over the $O(d^2)$ positions this costs less than every fixed inverse power in relative mass. Equivalently sum over lower rows with a specified first member and a heavy successor, at most $n\tau d b_L$ choices.

Call all remaining tops admissible. Exceptions are discarded from selected demands only. Closure and degree tests are unchanged.

On an admissible top $Y$, two adjacent labels are interchangeable for generation. Indeed if a set containing $u$ generates after adjoining $v$ but not before, its closure would be a preimage through $u$ at $v$. Apply this in both directions to a generating set enlarged by the two labels. Thus for every base set adjoining $u$, adjoining $v$ and adjoining both have the same effect on **generation of $Y$**. The equivalence propagates along every path. A connected component can be replaced in any generating set by any one of its members. We call it active if some minimum generator contains one of its labels. In that case all its labels are visible.

For $0<\delta\le\delta_*:=.0005$ put
\[
 Q_W=g-h+1-\lfloor\delta d\rfloor,\qquad a_0=\lfloor .61d\rfloor .
\]
Then $Q_W>.62d$ eventually. Use the following three collections.

1. $\mathcal C_\delta$ consists of admissible tops of rank $h$ with an active component $C$ of size at least $Q_W$. It is unique. Write $T_\delta$ for their number.
2. $\mathcal D_\delta$ consists of all rank-$(h-1)$ lower rows with at most $g-Q_W=h-1+\lfloor\delta d\rfloor$ ordinary labels.
3. Each top in $\mathcal C_\delta$ has canonical generator $P$ in the link at $C$. Its length is $j=h-1$, since adjoining $C$ saves precisely one letter. Use $\mathcal B_\delta$ for the collection of distinct rows
\[
                    B=\operatorname{cl}(C\cup(P-y)),\qquad y\in P .
\]
Such a row is proper, contains $C$ and has $C$ as its large component. Its link generator at $C$ is canonically $P-y$ by heredity. We call these the carriers. The two lower-row collections are disjoint. Also $\mathcal C_\delta$ is disjoint from $\mathcal F$, since the $h-1$ other generator letters are visible and there are at most $\delta d$ invisible letters on any such top.

Two facts explain the definition.

* The row $D=\operatorname{cl}(P)$ belongs to $\mathcal D_\delta$. It avoids $C$, since otherwise it would generate $Y$ with only $h-1$ letters. The word $P$ is its canonical generator because an improvement would improve the generator at $C$.
* If $B\in\mathcal B_\delta$ and $\operatorname{cl}(B+z)=Y'$ is any admissible top in its cell, then $Y'\in\mathcal C_\delta$. Indeed the generator $C\cup(P-y)+z$ can be compressed to a single label of $C$, the $h-2$ remaining letters and $z$. Thus rank is $h$ by admissibility, and the component containing $C$ is active and large. In particular a deletion of a link generator of an admissible top outside $\mathcal C_\delta$ cannot give $B$. This argument uses the whole $C$ inside the closure defining $B$. It would not follow just by deleting a letter while retaining one chosen mark.

## 3. The directed inequality and the reserved rows

We will use the following two estimates with some fixed $\epsilon>0$ and with $n$ in place of $N$, since $n-N\le n\tau$.
\[
 \begin{split}
 dT_\delta &\le (1-\epsilon)n
                   (|\mathcal B_\delta|+\tfrac12|\mathcal D_\delta|),       \qquad(\text{113})\\
 dT_\delta &\le (1-\epsilon)n
             (|\mathcal B_\delta|+|\mathcal D_\delta|-\Omega)+o(H).         \qquad(\text{114})
 \end{split}
\]
The first holds uniformly. The second uses the reservation below and is needed for fixed $\delta$ only. Its total weight $\Omega$ satisfies
\[
                 \Omega\ge(1-o(1))V_{h-1}\lambda^2/(2p_*^2).           \qquad(\text{115})
\]

Select $a_0$ labels of each large component by one deterministic order. For every $(j-1)$-set $R$ draw $v\to y$ when $P=R+y$ is as in section 2 and $v$ is a selected label of its component. Use all cells together. There are $a_0 j T_\delta$ arcs. Indeed $R+v+y$ generates the top in its cell and also **globally**, since every heavy label there is invisible globally. Hence it determines the top. This excludes duplicates and reciprocal arcs, as the endpoints have opposite roles in its unique component and chosen word.

Let $X_R,Y_R$ count the tails and heads. Then
\[
             \sum_R X_R\le a_0|\mathcal B_\delta|,\qquad
             \sum_R Y_R\le j|\mathcal D_\delta| .                    \qquad(\text{116})
\]
For a tail with fixed $R$ take any witnessing carrier $B$. The pair $(B,v)$ recovers $R$, since the large component is intrinsic to $B$ in its cell and $R$ is canonical in its link. At most $a_0$ selected labels are possible on that carrier. For a head, $(D,y)$ recovers $P$ and $R$ by canonicity. These are upper bounds, so several possible witnesses cause no problem.

For $s=X_R/n,t'=Y_R/n$ the arc count is at most $n^2(st'-(s+t'-1)_+^2/2)$ by the lack of reciprocals and loops. Use
\[
 st'-\tfrac12(s+t'-1)_+^2+\eta s
       \le(1-\epsilon)\left(\frac jd s+\frac{c a_0}d t'\right)        \qquad(\text{117})
\]
with $(\eta,c)=(0,1/2)$ or $(.15,1)$. As in (53) it suffices that
\[
                   (1-p_0+\eta)^2+(1-.61c)^2<1 ,
\]
which holds strictly for both choices. This follows by completing the squares on $s+t'\ge1$, then scaling radially for $s+t'\le1$. The first choice and (116) give (113).

For (114), run the separate single-mark experiment through (108) and (109) of Thin. On a successful ordered $(h-1)$-word $P$ the global closure $D_0$ is short, of size $h-1+o(d)$, and $P$ is globally canonical. Crucially it is also canonical in the cell of $D_0$. Indeed for some $z$ the word $P+z$ is a global canonical generator of a member of $\mathcal F$. Any cell improvement for $P$ generates $D_0$ after adjoining $W=D_0\cap Z$. Adjoin $z$ as well, then drop $W$ which is invisible for generation of that member. We would have improved $P+z$. Thus $D_0$ belongs to $\mathcal D_\delta$ for every fixed positive $\delta$ eventually. Each successful set has a unique row and distinct sets give distinct rows.

Give that row weight $\omega$ equal to the fraction of orderings of $P$ which succeed. Other rows have weight zero. Equation (108) after the exceptional events in Thin gives (115) for $\Omega=\sum\omega$. We reserve the last letter of a successful ordering when counting heads with this witness row. For an ordering of $R$ omit from the head list just those heads all of whose arc witnesses are reserved there. The remaining counts in (116), averaged over the orders of $R$, have second sum at most $j(|\mathcal D_\delta|-\Omega)$, by counting unreserved witnesses over the possible last letters.

Except on an $o(\lambda^2)$ fraction of ordered $R$ there are at most $.15n$ removed heads. The first $h-t$ letters fix the pruned list of at most $t^7$ groups and the last $t-2$ letters of $R$ determine which are still eligible. Here $t$ is the suffix length of Thin. Except with probability at most
\[
                     t^{21}(p_*^2-\tau_1)^{t-2}=o(\lambda^2)
\]
every eligible triple has common density at least $p_*^2-\tau_1$, by the union bound for iid letters, hence also with a $1+o(1)$ factor for distinct letters. Take $\tau_1>0$ sufficiently small. As in (64) of Generators, Triple, section 2 and the pair bound imply at most three eligible groups. The union of pair intersections then has density at most $p_*^2+2\tau_1+o(1)<.15$. Every removed head is there.

Apply (117) with the second choice to the original tails and remaining heads, spending $.15 n X_R$ on omitted heads. Bound exceptional graphs by $n^2$. Their cost after summing and rescaling is
\[
          \frac{d n^2}{a_0 j} V_{h-2}\,o(\lambda^2)=o(H)
\]
by $d\lambda\asymp1$. This proves (114).

## 4. Extra orders in the short test

Fix an integer $M\ge2$ independent of $n$. Put
\[
           K=\lceil(\ln d)^7\rceil,\qquad J_0=\lceil(\ln d)^4\rceil,
                                    \qquad r_0=2M+2 .
\]
At lengths from $K$ through $2K+1$, use the following additional orders in $s(P)$. Take $J_0$ consecutive disjoint batches of $r_0$ positions at the start. We may move any one batch to the front and permute it arbitrarily, preserving the order of the other positions. We may also leave the tuple alone. After this operation allow the original single move of any one entry to the front or no move. Take the maximum light count over these orders. The underlying step tests, including the graph, have not changed.

All earlier orders extend upon appending a letter. Thus the analogue of (7) in Preimage holds on this interval and $b_W(P)\le b(d/(n\tau))^{s(P)}$ for the same reason. Use this $s$ in $q(P)=h-s(P)$ and in the high tests of Tuple. We list the transfers in detail.

* The high probability outside $\mathcal F$ is $O_M(J_0/d)$ by the union bound over batch permutations and the original estimate (85) with the subsequent high-probability bound. For that original estimate, the persistence argument from (U22) works up to any polylogarithmic length below the chosen linear one. Each batch permutation preserves the uniform tuple law conditional on the top. The single move is already included in the original test. On $\mathcal F$ high probability still fails only on negligible mass.
* Apply (8) to all specified orders and prefixes. With combined error smaller than any fixed inverse power, no heavy step has a preimage through its preceding entries. This applies also under the exceptional reorders just specified, because there are only polynomially many tests. In particular, at a low terminal of an admissible top, in **every** such order the initial rank is $h$ and all light steps drop rank. Indeed the rank starts at least at $h$, only light steps can drop, and the final rank is at most $h-s(P)$. All these inequalities are therefore equalities.
* The signed inequality (86) continues to hold. It uses extension of the orders, the move of the last entry first for invisible terminals and the displayed-order bound on parent exceptions. The last bound holds since the maximum $s$ dominates the displayed light count. The normalized loss from excluding heavy successors is $O(\tau)$.
* Select $k\in[K,2K]$ by telescoping. The endpoint difference in $U$ is $O_M(J_0/d)$, so $U_{k+1}-U_k\le o(1/d)$. For any subset of tops its contribution to this difference is at most $o(1/d)$ as well, uniformly, because losses of high status on the complement require a heavy drop.

## 5. Projection with the large components set aside

For fixed $\delta$ retain the high occurrences at admissible tops outside $\mathcal C_\delta$ in the rank classes of (88). Call the corresponding normalized high probability $U_k^r$. Denote by $B_k^r$ the contribution to $B_k$ of **only the distinct one-deletion rows of those link classes**, with the usual multiplicity over prefixes. In particular none of these rows belongs to $\mathcal B_\delta$ by section 2. In the notation of (88), $B_k^r$ equals $N/n$ times the price expectation taken on just these classes, with their sizes recomputed. We have
\[
             B_k^r\ge U_k^r
               +q_F\big((1-o(1))\lambda/2-x/(\gamma d)\big)
               -o(1/d).                                             \qquad(\text{118})
\]

Here are the details for this restricted version of Tuple.

1. Its section 3 still applies to **all** tops with the tests above. The coarse lower estimate (89) is unchanged with this $k$. In (90)–(91) the excluded high mass $O_M(J_0/d)$ is absorbed by $O(kT/d)$. The proof using padded capacities at each ordinary label applies verbatim since the last-letter move and append rule are still allowed.
2. The extra high mass bound $O(kT/d)$ before (92) is first applied to all classes. The proof for a pair of invisible letters only requires the displayed order among the tests. The reading test at genuine occurrences is unchanged. The probability of non-genuine high occurrences is $O_M(k^3T/d)$, giving $O_M(k^4T^2/d^2)=o(1/d)$ error in (94). No member of $\mathcal F$ is set aside on account of its component. The other excluded tops cost $O(d^{-90})$ probability, also negligible in the logarithms bounded by $O(d^2)$ there.
3. Use (94)–(95) with sizes in the retained classes. One may simply start with $\mathcal F$ minus the negligible exceptions when defining $M_J$ there. It remains bounded by the same $M_y$. The genuine weight is $q_F+o(1)$. This gives the lower bound $U_k^r-q_F x/(\gamma d)-o(1/d)$ for the base price, before adding any shadow excess. The full retained price is at most $B_k+o(1/d)\le U_k+o(1/d)$. Only $O_M(J_0/d)$ high mass has been removed. Thus, at this point, the upper bound for the mean retained excess may be $O_M(J_0/d)$ rather than $O(1/d)$.

We give the simultaneous budget below to sharpen this last estimate **before** using (100)–(102). Let
\[
             \mathcal L_\delta=\mathcal B_\delta\cup\mathcal D_\delta .
\]
For each ordered terminal of length $k+1$ let $z$ denote its last label. Define $E_\delta$ as the following total in unnormalized units. For each admissible top $Y$ outside $\mathcal C_\delta$ and each of its $g$ choices of $z$, sample a uniform ordered $k$-prefix from the other labels. Count the probability that the terminal is low, that there is at least one preimage at $z$, and that **every** preimage there belongs to $\mathcal D_\delta$. Sum over the stated pairs $Y,z$. We claim
\[
 A(B_k^r-U_k^r)+n|\mathcal L_\delta|
                        \le dT_\delta+E_\delta+o(H).                \qquad(\text{119})
\]

**Proof of (119).** Use the exact nonnegative capacities in Preimage, section 4, including padding in (U14). For every selected lower row and ordinary label count one unit, divided equally among the $(g-1)_k$ prefixes attached to this pair. For a used pair these are all the prefixes of its top avoiding the terminal letter. For an unused pair pad the lower row to size $g-1$. The following accounting applies simultaneously.

* A selected preimage which is high through the prefix is paid out of $A(B_k-B_k^r)$ unless its row is counted in the retained projections. This is impossible for carriers, and for short rows even all contained prefixes cost at most
\[
           N|\mathcal D_\delta|\left(\frac{h+\delta d}{.999d-1}\right)^k
                                                           =o(H).
\]
Here $n b_L=O(dH)$. The same rule applies to unused pairs. In $A(B_k-B_k^r)$ each unprojected high lower row at a prefix has one unit for **every** ordinary terminal label, at the indicated normalization. Use these units for the high triples actually subtracted from the capacity count, avoiding any double use.
* For every unused pair all other units are available in $A S_k$. At a high terminal every preimage has its unit either here or in the high triples just accounted for. At a low terminal at most one unit may be lost. More precisely, at a visible incidence with $m_z$ preimages and low terminal, before the high-triple subtraction there are at least $m_z-1$ units. If a selected unit must be lost although an unselected preimage exists, all unselected preimages must have contributed subtracted triples. Then the step is light, and there is a **low** preimage through the prefix outside the parent exceptions, by closing a completion of the last step as in section 3 of Tuple. This low preimage is therefore selected. Outside $\mathcal C_\delta$ it must be short, so its contained prefix costs only the preceding $o(H)$ bound. If any unselected preimage did not contribute a subtracted triple, assign the missing unit to it. Equivalently, for a heavy step no triples are subtracted, while for a light step one can assign the sole loss to a low preimage through the prefix.
* Thus outside $\mathcal C_\delta$ the loss is at most $E_\delta+o(H)$, since no carrier has an admissible top image there. The discarded top and tuple exceptions cost $o(H)$, as at most one unit is lost per terminal even for them. On $\mathcal C_\delta$ allow one lost unit for every low terminal. In (86) the high terminals from this collection already occur on the right. Combining these two contributions costs only $\sum_{\mathcal C_\delta} g\le dT_\delta$.

Apply (86), replace the retained part of $U_{k+1}$ by $U_k^r+o(1/d)$ by section 4, and use $\sigma\ge-O(d^{-90})$. Replacing $N$ by $n$ costs at most $n\tau b_L=o(H)$. This proves (119).

In the preliminary pass we use only the base-price lower bound just obtained, hence
\[
      n|\mathcal L_\delta|\le dT_\delta+E_\delta+O(H).               \qquad(\text{120})
\]
The $O(H)$ constant here may be chosen absolute for each fixed $M$ once $n$ is sufficiently large, since $x=O(1)$ independently of $M$ and the other errors are $o_M(H)$. After the preliminary pass we finish the proof of (118).

## 6. A low terminal with only short preimages

Here is a finite observation. Fix an admissible top $Y$ of rank $h$ and $z\in Y$. Suppose all its preimages at $z$ are rows $D_1,\ldots,D_s$ of $\mathcal D_\delta$, with $s\ge1$. Each such row has a canonical word $P_i$ of size $h-1$ and $P_i+z$ is a minimum generator of $Y$. Write
\[
                         E=Y\setminus\bigcup_i D_i .
\]
For $w\in E-z$ there is no preimage at $z$ through $w$, so $z$ cannot help generation after $w$. In particular no minimum generator contains them both.

Consider a terminal with last letter $z$ passing the no-heavy-preimage tests of section 4. If it is low, move any batch first and then $z$ first, choosing an entry $w\in E-z$ as the second letter. This second letter must be heavy, since a light letter would drop after $z$ and give a minimum generator containing both. There can therefore be no preimage at $w$ through $z$ either. We conclude that each such sampled $w$ is interchangeable with $z$ for generation of $Y$.

This gives a useful test for a large component, using only the graph defined in section 2. For any tolerance $\xi>0$ with $\xi d\gg1$, apart from terminal probability $O(\exp(-c\xi J_0))$ and the already excluded heavy-step errors, a low terminal forces an active component of size at least
\[
                            |E|-3\xi d                              \qquad(\text{121})
\]
provided $|E|\ge .60d$. Indeed if $\xi d$ members of $E$ fail interchangeability then a first batch entry sees one except at this error. Otherwise take the set of members interchangeable with $z$. They cannot occur two at a time in any minimum generator. If they have no component of the indicated size, two sampled members in different components occur with probability at least $c\xi$ on the first two positions of a batch, omitting $z$ itself. Order those two first **without** moving $z$. In one direction their second step is light, since there is no edge. This contradicts the drop requirement. Every member of this set is active because $z$ is. For the probability bounds take independent uniform samples on $Y-z$ for the batches and condition on distinctness. This increases the upper bounds for failures by at most $1+o(1)$ since only $O_M((\ln d)^4)$ letters are sampled. These bounds do not add an error of the order of the birthday probability.

For $s=1$ we have $|E|\ge Q_W$ immediately. In particular with $\xi=(\ln d)^{-2}$ and $\delta'=\delta+4\xi\le\delta_*$ the total of such losses outside $\mathcal C_{\delta'}$ is $o(H)$, uniformly. We also need the following assertion.

**Several preimages.** Put $C_M=5M+10$. For any fixed $\delta>0$ with $C_M\delta\le\delta_*$, the total of the losses with $s\le M$ outside $\mathcal C_{C_M\delta}$ is $o_{\delta,M}(H)$.

To prove this write $P=P_1$. Call an index close if $|P\setminus D_i|<\delta d$. The union of the close rows has size at most $h-1+2M\delta d$, since each adds at most $2\delta d$ labels outside $P$. Suppose that $\bigcup P_i$ contains at least $\delta d$ labels outside that union. With probability at least a fixed $c_{\delta,M}>0$ a batch supplies the following entries, all distinct.

1. One letter $v$ from these outside labels, so $z,v$ are together in a minimum generator.
2. For each nonclose row $D_i$, two candidates in $P\setminus D_i$.

This follows by prescribing the positions and using the size of each set. Working on a low terminal, place $z$ first, then $v$. Next we can choose one candidate from each pair so that all the chosen letters together with $z,v$ extend to a minimum generator. Here is the verification.

Let $U$ be $z$ together with the candidates already chosen. Then $U$ and $U$ together with both fresh candidates are subsets of $P+z$. In particular writing $r_S(Y)$ for link rank at $S$, and $y,y'$ for the candidates,
\[
                  r_{U+y+y'}(Y)=r_U(Y)-2.
\]
Inductively $U+v$ extends to a minimum generator so $r_{U+v}(Y)=r_U(Y)-1$. If neither candidate drops the rank after $U+v$, each is heavy in its prescribed order because we can try either first. Both then have no preimage through $U+v$. Adjoining both has no effect on generation given $U+v$, even with other letters adjoined. This is impossible since
\[
 r_{U+v}(Y)= r_{U+v+y+y'}(Y)\le r_{U+y+y'}(Y)=r_U(Y)-2 .
\]
Choosing a dropping candidate continues the induction. All the possible orders used here are among the fixed tests, since the batch may be permuted before moving $z$ first.

Delete $z$ from the resulting minimum generator and take the closure. This gives a preimage at $z$ containing $v$ and at least one selected letter outside every nonclose row. The close rows cannot contain $v$ either. This contradiction excludes a successful batch on any such low terminal. The probability of no successful batch is $O(\exp(-c_{\delta,M}J_0))$ by the same conditioning argument.

In the remaining case
\[
 |\bigcup_i D_i|\le|\bigcup_i P_i|+M\delta d
               \le h-1+(3M+1)\delta d .
\]
Use (121) with $\xi=\delta$. Here $|E|\ge.60d$ for the allowed constants. This proves the several-preimage assertion, allowing for the integer parts. All error probabilities used above are smaller than every fixed inverse power of $d$ apart from the previously bounded global test errors. Integrating over $O(dH)$ incidences therefore costs $o(H)$.

## 7. Preliminary bound on the scale

A loss at a terminal counted by $E_\delta$ with at least two preimages can be charged at most half a unit per preimage. Each preimage-label pair determines its top, so this costs at most $n|\mathcal D_\delta|/2$. For a single preimage use (121). With $\delta'=\delta+4/(\ln d)^2$ in the allowed interval we get
\[
 E_\delta\le n|\mathcal D_\delta|/2
                         +d(T_{\delta'}-T_\delta)+o(H).
\]
Combine with (120) and write $R_\delta=n(|\mathcal B_\delta|+|\mathcal D_\delta|/2)$. We have
\[
         dT_\delta\le(1-\epsilon)R_\delta,\qquad
                  R_\delta\le dT_{\delta'}+O(H),                    \qquad(\text{122})
\]
using (113).

For $\delta\le\delta_*/2$ iterate (122) at least $\lfloor\delta_*(\ln d)^2/9\rfloor$ times. The final $dT$ is at most $dH$, and the geometric coefficient kills this term. The remaining sum is $O(H)$. Use (122) again, or start the same iteration at $\delta'$, to get
\[
           dT_\delta+n|\mathcal B_\delta|+n|\mathcal D_\delta|
                                      \le C H .                      \qquad(\text{123})
\]
The constant is independent of the later choice of $M$. Indeed (123) can be proved first just for $M=2$. The collections in section 2 use no batch tests or sampled lengths. Thus (123) is a property of the fixed system, for all these tolerances.

**Completing (118).** Now perform sections 4–5 with any fixed $M$. By (123) the removed high mass is $O(1/d)$ for $\delta\le\delta_*/2$. Thus the retained excess in (88) has mean $O(1/d)$, as required in (93) and (98). The proof of (96) is unchanged. Apply Tuple, sections 6–8 to the retained classes. The ratio in (97) remains $1+o(1)$ for $d-g\le\sqrt d$, and $d^k=n^{o(1)}$ in (99). The non-genuine error in (92) is still a polynomial in $\ln d$ divided by $d$, and the $O(d^{-50})$ test exceptions there are unaffected. The power tolerances and all changes of measure therefore apply. In the grouping argument the candidate law starts with $\mathcal F$ excluding only the negligible top exceptions, since none belongs to $\mathcal C_\delta$. The canonical completion at each retained occurrence is still chosen using all rows. Thus (102) supplies the excess $\lambda/2$ up to relative $o(1)$, multiplied by $q_F$ in the retained price by (89) and (93). This proves (118). In this step we use the shadow price derivation of (93), leaving $B_k-B_k^r$ and $S_k$ exclusively in (119).

## 8. The full cost

Take $M\ge2$ fixed. For $s>M$ at most $1/M$ per preimage is needed for the one possible loss. For $s\le M$ use the several-preimage assertion. Thus for each fixed $\delta$ with $C_M\delta\le\delta_*/2$ we have
\[
 E_\delta\le n|\mathcal D_\delta|/M+
                     d(T_{C_M\delta}-T_\delta)+o_{\delta,M}(H).
\]
Take the $M$ successive tolerances $\delta_i=(\delta_*/2) C_M^{-i}$ for $1\le i\le M$. The differences telescope. By (123) at least one of the tolerances satisfies
\[
                         E_{\delta_i}\le 2 C H/M+o_M(H).
\]
Here we can choose the index separately for each system. For fixed $M$ the list is finite and all errors are uniform on it. In particular the reservation in (114) works at every listed tolerance eventually.

For this index, apply (119) and (114) and use $|\mathcal D_\delta|\ge\Omega$ to obtain
\[
          A(B_k^r-U_k^r)+n\Omega\le 2 C H/M+o_M(H).
\]
By (118), $A q_F=dF$, (115) and $n V_{h-1}=h V_h$,
\[
       x/\gamma+O(1/M)+o_M(1)\ge (1-o_M(1))\frac{\lambda}2
                                       \left(d+\frac h{p_*^2}\right).
\]
The constants in $O(1/M)$ are independent of $M$. The quantities in this final inequality use the original system and do not depend on any choices of orders, tolerances or sampled lengths. Take the limit along the given sequence first, then let $M$ grow. We get
\[
         x+o(1)\ge (1-o(1)) e^x n\gamma^h
                                      \frac{1+\gamma}{2(1-\gamma)} .
\]
As in (18) of PaletteBound, $xe^{-x}\le1/e$ gives $h\ln(d/h)\ge L+\kappa/e-o(1)$. Using $h\ln(d/h)\le d/e$ proves (112) on the normalized systems. Restoring the common intersection only increases the distance and changes $L$ by $o(1)$. $\square$
