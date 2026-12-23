> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x25).

# Nonsplit Weil families and monodromy

A connected graph of nonorthogonal transvection directions can constrain invariant subspaces. Identifying the group requires additional exclusions of proper irreducible subgroups and a field-of-definition argument. We place the criterion next to the proposed families so that genericity and the hypotheses on the form can be tested separately in each case. Part I proves the criterion. Part II constructs families over $\mathbb Q(\sqrt{-2})$ and Part III families over $\mathbb Q(\sqrt{-2p})$. Each part numbers its own sections and results, and the reference list at the end of Part I serves all three.

## Part I. The Transvection-Graph Criterion for Full $\mathrm{SU}(m, m)$ Monodromy

**Working research note · 21 December 2026 UTC**

We give a self-contained, elementary proof (avoiding finite-group classifications) that any subgroup $\Gamma \subset \mathrm{U}(V_K, h)$ of a $2m$-dimensional ($m \ge 2$) non-split Hermitian space over an imaginary quadratic field $K$ containing a spanning, non-orthogonally connected set of $K$-transvections has derived connected Zariski closure equal to $\mathrm{SU}(V_K, h)$. We then deduce that on a very general member $A$ of any polarized family of complex abelian $2m$-folds of balanced $K$-Weil type $(m, m)$ carrying such monodromy, one has $\mathrm{Hg}(A) = \mathrm{SU}(V_K, h)$ and $\operatorname{End}^0(A) = K$, and that algebraicity of the Weil plane $W_K(A)$ implies the rational Hodge conjecture on every power $A^r$ ($r \ge 1$).

---

## 1. Conventions and Main Theorem

Fix an imaginary quadratic field $K$ with a chosen embedding $\sigma : K \hookrightarrow \mathbb C$ and nontrivial Galois involution $c \mapsto \bar c$ (which agrees with complex conjugation under $\sigma$). We write $N_{K/\mathbb Q}(c) = c \bar c \in \mathbb Q_{>0}^\times$ for $c \in K^\times$. Fix a nonzero purely imaginary element $\theta \in K$ with $\bar\theta = -\theta$; then $\theta^2 = -N_{K/\mathbb Q}(\theta) < 0$.

**Hermitian convention (fixed throughout).** Every Hermitian form $h : V_K \times V_K \to K$ is **$K$-linear in the first slot and conjugate-linear in the second slot**:
$$
h(cu, v) = c\,h(u, v), \qquad h(u, cv) = \bar c\,h(u, v), \qquad h(v, u) = \overline{h(u, v)}.
$$
In a $K$-basis of $V_K$, letting $H \in \mathrm{GL}_{2m}(K)$ be the Hermitian matrix ($H^* := \bar H^T = H$) with entries $H_{ij} = h(e_j, e_i)$, we have
$$
h(x, y) = y^* H x \qquad (x, y \in K^{2m}).
$$
A matrix $M \in \mathrm{GL}_{2m}(K)$ lies in the unitary group $\mathrm{U}(V_K, h)(\mathbb Q)$ if and only if $M^* H M = H$. Under a change of $K$-basis by $P \in \mathrm{GL}_{2m}(K)$, the matrix transforms as $H \mapsto P^* H P$, so $\det H \in \mathbb Q^\times$ transforms by $N_{K/\mathbb Q}(\det P) \in N_{K/\mathbb Q}(K^\times) \subset \mathbb Q_{>0}^\times$. For signature $(m, m)$, the sign of $\det H$ is $(-1)^m$, so the **signed Hermitian discriminant**
$$
\delta := [(-1)^m \det h] \in \mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times)
$$
is a well-defined invariant of $(V_K, h)$ (also invariant under scaling $h$ by any $r \in \mathbb Q^\times$, since $r^{2m} = N_{K/\mathbb Q}(r^m)$, and under passing to the dual, since $(\det H)^{-1} = \det H \cdot N_{K/\mathbb Q}((\det H)^{-1})$). We call $(V_K, h)$ **split** if $\delta = [1]$ and **non-split** if $\delta \neq [1]$.

A **$K$-transvection** on $(V_K, h)$ is a map of the form
$$
T_\alpha(x) = x + \lambda_\alpha h(x, v_\alpha) v_\alpha,
$$
where $v_\alpha \in V_K \setminus \{0\}$ is **isotropic** ($h(v_\alpha, v_\alpha) = 0$) and $\lambda_\alpha \in K^\times$ is **purely imaginary** ($\bar\lambda_\alpha = -\lambda_\alpha$).

Let us verify immediately that $T_\alpha$ is a $K$-linear element of $\mathrm{SU}(V_K, h)(\mathbb Q)$:
- **$K$-linearity:** $h(cx, v_\alpha) = c\,h(x, v_\alpha)$, so $T_\alpha(cx) = c\,T_\alpha(x)$.
- **Unitarity:** Using $h(v_\alpha, v_\alpha) = 0$ and $\overline{h(y, v_\alpha)} = h(v_\alpha, y)$,
  $$
  h(T_\alpha x, T_\alpha y)
  = h(x, y) + (\lambda_\alpha + \bar\lambda_\alpha)\,h(x, v_\alpha) h(v_\alpha, y)
  = h(x, y).
  $$
- **Matrix and determinant:** Putting $N_\alpha := T_\alpha - I$, we have $N_\alpha(x) = \lambda_\alpha (v_\alpha^* H x) v_\alpha$, so as a matrix $N_\alpha = \lambda_\alpha v_\alpha v_\alpha^* H$. Since $h(v_\alpha, v_\alpha) = 0$, we have $N_\alpha^2(x) = \lambda_\alpha^2 h(x, v_\alpha) h(v_\alpha, v_\alpha) v_\alpha = 0$. Thus $N_\alpha$ is nilpotent of rank $1$, so $\operatorname{tr}(N_\alpha) = 0$ and $\det(T_\alpha) = \det(I + N_\alpha) = 1$.

**Theorem 1 (Transvection-Graph Criterion).** *Let $K$ be an imaginary quadratic field, $m \ge 2$, and $(V_K, h)$ a $2m$-dimensional Hermitian space over $K$ of signature $(m, m)$ with **non-split** signed discriminant $\delta = [(-1)^m \det h] \neq [1] \in \mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times)$. Let $\Gamma \subset \mathrm{U}(V_K, h)(\mathbb Q)$ be a subgroup containing a family of $K$-transvections $\{T_\alpha\}_{\alpha \in \mathcal A}$ with centers $\{v_\alpha\}_{\alpha \in \mathcal A} \subset V_K \setminus \{0\}$ such that:*
1. *(Spanning)* $\{v_\alpha\}_{\alpha \in \mathcal A}$ spans $V_K$ over $K$;
2. *(Connectedness)* the graph with vertex set $\mathcal A$ and an edge $\{\alpha, \beta\}$ whenever $h(v_\alpha, v_\beta) \neq 0$ is connected.

*Let $G$ be the $\mathbb Q$-Zariski closure of $\Gamma$ in $\mathrm{U}(V_K, h)$, and let $G'$ be the $\mathbb Q$-Zariski closure of $\Gamma' := \langle T_\alpha : \alpha \in \mathcal A \rangle$ in $\mathrm{SU}(V_K, h)$. Then*
$$
G' = \mathrm{SU}(V_K, h), \qquad \mathrm{SU}(V_K, h) \subseteq G^\circ \subseteq \mathrm{U}(V_K, h),
$$
*and in particular $G^{\mathrm{der}} = [G^\circ, G^\circ] = \mathrm{SU}(V_K, h)$. If moreover $\Gamma \subset \mathrm{SU}(V_K, h)(\mathbb Q)$ (or if $G^\circ$ is semisimple), then $G = G^\circ = \mathrm{SU}(V_K, h)$.*

*Remark (arbitrary signature).* Steps (a)–(d) below (§§3–6) prove $G' = \mathrm{SU}(V_K, h)$ for **any** nondegenerate Hermitian space $(V_K, h)$ of dimension $2m \ge 4$ whose signed discriminant $[(-1)^m \det h]$ is not in $N_{K/\mathbb Q}(K^\times) \subset \mathbb Q_{>0}^\times$ (in particular, automatically whenever the signature $(p, q)$ satisfies $q \not\equiv m \pmod 2$, since then $(-1)^m \det h < 0$). Signature $(m, m)$ is only needed in the Hodge-group application (§7).

*Remark (sharpness of non-splitness).* When $\delta = [1]$, choose a basis $e_1, f_1, \dots, e_m, f_m$ of $V_K$ in which $h$ is block-diagonal with $m$ blocks $\begin{pmatrix} 0 & \theta \\ -\theta & 0 \end{pmatrix}$, and let $V_+ = \operatorname{span}_{\mathbb Q}(e_i, f_i)$ with alternating form $E = \theta^{-1} h|_{V_+}$. Then $\mathrm{Sp}(V_+, E) \subset \mathrm{SU}(V_K, h)$ contains the symplectic transvections $x \mapsto x + E(x, v)v = x + \theta^{-1} h(x, v)v$ for all $v \in V_+ \setminus \{0\}$. Taking $\{e_i, f_i, e_i - e_{i+1}\}$ satisfies both (1) and (2), yet the $\mathbb Q$-Zariski closure is $\mathrm{Sp}_{2m} \subsetneq \mathrm{SU}(m, m)$.

---

## 2. Base Change of $\mathrm{U}(V_K, h)$ and Reduction to $\Gamma' \subset \mathrm{SU}(V_K, h)$

Regard $\mathrm{U}(V_K, h)$ and $\mathrm{SU}(V_K, h)$ as closed $\mathbb Q$-algebraic subgroups of $\operatorname{Res}_{K/\mathbb Q}\mathrm{GL}(V_K)$ defined by $g^* H g = H$ (and $\det g = 1$ for $\mathrm{SU}$). Under the canonical $\mathbb C$-algebra isomorphism
$$
K \otimes_{\mathbb Q} \mathbb C \xrightarrow{\;\sim\;} \mathbb C_\sigma \times \mathbb C_{\bar\sigma}, \qquad c \otimes z \longmapsto (\sigma(c) z, \bar\sigma(c) z),
$$
the Galois involution $c \otimes z \mapsto \bar c \otimes z$ swaps the two factors, and we obtain $V_K \otimes_{\mathbb Q} \mathbb C = V_\sigma \oplus V_{\bar\sigma}$, where $V_\sigma := V_K \otimes_{K, \sigma} \mathbb C$ and $V_{\bar\sigma} := V_K \otimes_{K, \bar\sigma} \mathbb C$. In the fixed $K$-basis,
$$
(\operatorname{Res}_{K/\mathbb Q}\mathrm{GL}(V_K))_{\mathbb C} \cong \mathrm{GL}_{2m, \mathbb C} \times \mathrm{GL}_{2m, \mathbb C},
$$
writing an element as $(g_1, g_2)$. The defining equation $g^* H g = H$ becomes the pair of equations
$$
g_2^T \sigma(H) g_1 = \sigma(H), \qquad g_1^T \bar\sigma(H) g_2 = \bar\sigma(H).
$$
Since $H^* = H$, we have $\sigma(H)^T = \bar\sigma(H)$, so the second equation is the transpose of the first. The first uniquely determines $g_2$ from $g_1$:
$$
g_2 = \bar\sigma(H)^{-1} (g_1^{-1})^T \bar\sigma(H).
$$
Consequently, the first projection
$$
\mathrm{pr}_1 : \mathrm{U}(V_K, h)_{\mathbb C} \xrightarrow{\;\sim\;} \mathrm{GL}(V_\sigma) \cong \mathrm{GL}_{2m, \mathbb C}
$$
is an **isomorphism of complex algebraic groups**, restricting to an isomorphism $\mathrm{SU}(V_K, h)_{\mathbb C} \xrightarrow{\;\sim\;} \mathrm{SL}(V_\sigma) \cong \mathrm{SL}_{2m, \mathbb C}$. In particular, $\dim_{\mathbb Q} \mathrm{U}(V_K, h) = 4m^2$, $\dim_{\mathbb Q} \mathrm{SU}(V_K, h) = 4m^2 - 1$, and both groups are connected over $\mathbb Q$. Furthermore, $V_{\bar\sigma}$ is identified as a $\mathrm{U}(V_K, h)_{\mathbb C}$-representation with the dual $V_\sigma^\vee$, via the nondegenerate invariant pairing $V_\sigma \times V_{\bar\sigma} \to \mathbb C$, $(u, v) \mapsto v^T \sigma(H) u$.

For any subgroup $\Lambda \subset \mathrm{U}(V_K, h)(\mathbb Q)$ with $\mathbb Q$-Zariski closure $L \subseteq \mathrm{U}(V_K, h)$, the base change $L_{\mathbb C}$ equals the $\mathbb C$-Zariski closure of $\Lambda$ in $\mathrm{U}(V_K, h)_{\mathbb C}$. Indeed, choose a $\mathbb Q$-basis $\{c_j\}$ of $\mathbb C$; a regular function $f = \sum_j c_j f_j$ (with $f_j \in \mathbb Q[\mathrm{U}(V_K, h)]$) vanishes on $\Lambda \subset \mathrm{U}(V_K, h)(\mathbb Q)$ if and only if every $f_j$ vanishes on $\Lambda$, i.e. $f_j \in I(L)$, i.e. $f \in I(L) \otimes_{\mathbb Q} \mathbb C$. Under the isomorphism $\mathrm{pr}_1$, $\mathrm{pr}_1(L_{\mathbb C})$ is therefore the $\mathbb C$-Zariski closure of $\sigma(\Lambda)$ in $\mathrm{GL}(V_\sigma)$.

**Reduction to $\Gamma'$.** Set $\Gamma' := \langle T_\alpha : \alpha \in \mathcal A \rangle \subseteq \mathrm{SU}(V_K, h)(\mathbb Q)$ and let $G'$ be its $\mathbb Q$-Zariski closure in $\mathrm{SU}(V_K, h)$. Write $V_{\mathbb C} := V_\sigma$, $H' := \mathrm{pr}_1((G')_{\mathbb C}^\circ) \subseteq \mathrm{SL}(V_{\mathbb C})$, and $\mathfrak s := \operatorname{Lie}(H') \subseteq \mathfrak{sl}(V_{\mathbb C})$. Once we show $H' = \mathrm{SL}(V_{\mathbb C})$, it follows from $\mathrm{pr}_1((G')_{\mathbb C}^\circ) = \mathrm{SL}(V_{\mathbb C}) = \mathrm{pr}_1(\mathrm{SU}(V_K, h)_{\mathbb C})$ that $(G')_{\mathbb C}^\circ = \mathrm{SU}(V_K, h)_{\mathbb C}$; faithful flatness of $\mathbb C/\mathbb Q$ then yields $(G')^\circ = \mathrm{SU}(V_K, h)$, and since $(G')^\circ \subseteq G' \subseteq \mathrm{SU}(V_K, h)$, we get $G' = \mathrm{SU}(V_K, h)$. Because $\Gamma' \subseteq \Gamma \subseteq \mathrm{U}(V_K, h)$, we immediately deduce $\mathrm{SU}(V_K, h) = G' \subseteq G^\circ \subseteq \mathrm{U}(V_K, h)$, hence $G^{\mathrm{der}} = \mathrm{SU}(V_K, h)$ (since $\mathrm{SU}(V_K, h)$ is simple and $\mathrm{U}(V_K, h)/\mathrm{SU}(V_K, h)$ is abelian).

For the rest of §§3–5 we suppress $\sigma$ on elements of $K$ and $V_K$, writing $v_\alpha \in V_{\mathbb C}$ and $\lambda_\alpha \in \mathbb C^\times$, and we define the $\mathbb C$-linear functionals $\ell_\alpha \in V_{\mathbb C}^*$ by $\ell_\alpha(x) := \sigma(v_\alpha)^* \sigma(H) x$, so that $\ell_\alpha(v_\beta) = \sigma(h(v_\beta, v_\alpha))$ and $N_\alpha(x) = \lambda_\alpha \ell_\alpha(x) v_\alpha$.

---

## 3. Step (a): Unipotent One-Parameter Subgroups in $H'$

For each $\alpha \in \mathcal A$, we have $T_\alpha = I + N_\alpha$ with $N_\alpha \neq 0$ and $N_\alpha^2 = 0$. Hence for every integer $k \in \mathbb Z$,
$$
T_\alpha^k = I + k N_\alpha \in \sigma(\Gamma') \subseteq \mathrm{pr}_1(G'_{\mathbb C}).
$$
Consider the morphism $\varphi_\alpha : \mathbb A^1_{\mathbb C} \to \mathrm{SL}(V_{\mathbb C})$ given by $\varphi_\alpha(t) = I + t N_\alpha$. It is a closed immersion of the additive group $\mathbb G_a$ into $\mathrm{SL}(V_{\mathbb C})$ (since $N_\alpha \neq 0$ and $(I + s N_\alpha)(I + t N_\alpha) = I + (s+t)N_\alpha$). Any polynomial vanishing on $\varphi_\alpha(\mathbb Z) = \langle T_\alpha \rangle$ pulls back to a polynomial in $t$ with infinitely many roots, hence vanishes identically on $\mathbb A^1_{\mathbb C}$. Therefore $\varphi_\alpha(\mathbb A^1_{\mathbb C})$ lies in the $\mathbb C$-Zariski closure $\mathrm{pr}_1(G'_{\mathbb C})$. Because $\varphi_\alpha(\mathbb A^1_{\mathbb C}) \cong \mathbb G_a$ is connected and contains $I = \varphi_\alpha(0)$, it lies in the identity component $H' = \mathrm{pr}_1((G')_{\mathbb C}^\circ)$.

In particular:
1. $T_\alpha = \varphi_\alpha(1) \in (G')^\circ(\mathbb Q)$ for every $\alpha \in \mathcal A$ (since $T_\alpha \in G'(\mathbb Q) \cap (G')_{\mathbb C}^\circ(\mathbb C)$);
2. differentiating $\varphi_\alpha(t) = I + t N_\alpha$ at $t = 0$ gives
   $$
   N_\alpha = \log T_\alpha \in \mathfrak s = \operatorname{Lie}(H') \subseteq \mathfrak{sl}(V_{\mathbb C}).
   $$

---

## 4. Step (b): Irreducibility and Simplicity of $\mathfrak s$

**Irreducibility of $H'$ on $V_{\mathbb C}$.** Let $W \subseteq V_{\mathbb C}$ be a nonzero $H'$-invariant subspace. For every $\alpha \in \mathcal A$, since $I + t N_\alpha \in H'$ for all $t \in \mathbb C$, we have $N_\alpha(W) = ((I + N_\alpha) - I)(W) \subseteq W$.

Because $\{v_\alpha\}$ spans $V_K$ over $K$, it spans $V_{\mathbb C}$ over $\mathbb C$. Since $h$ is nondegenerate, $\sigma(H)$ is invertible, so the functionals $\{\ell_\alpha\}$ span $V_{\mathbb C}^*$; equivalently, $\bigcap_{\alpha \in \mathcal A} \ker \ell_\alpha = \{0\}$. Pick a nonzero vector $w \in W$. Then there exists $\alpha_0 \in \mathcal A$ with $\ell_{\alpha_0}(w) \neq 0$. Since $\lambda_{\alpha_0} \neq 0$, we obtain
$$
v_{\alpha_0} = \bigl(\lambda_{\alpha_0}\ell_{\alpha_0}(w)\bigr)^{-1} N_{\alpha_0}(w) \in W.
$$
Whenever $v_\alpha \in W$ and $\{\alpha, \beta\}$ is an edge of the graph ($h(v_\alpha, v_\beta) \neq 0$), we have $\ell_\beta(v_\alpha) = \sigma(h(v_\alpha, v_\beta)) \neq 0$, and therefore
$$
v_\beta = \bigl(\lambda_\beta \ell_\beta(v_\alpha)\bigr)^{-1} N_\beta(v_\alpha) \in W.
$$
By connectedness of the graph, $v_\alpha \in W$ for all $\alpha \in \mathcal A$. By spanning, $W = V_{\mathbb C}$. Hence $H'$ acts irreducibly on $V_{\mathbb C}$. Since $\operatorname{char}(\mathbb C) = 0$ and $H'$ is connected, its Lie algebra $\mathfrak s \subseteq \mathfrak{sl}(V_{\mathbb C})$ also acts irreducibly on $V_{\mathbb C}$.

**Semisimplicity of $\mathfrak s$.** Let $\mathfrak r$ be the solvable radical of $\mathfrak s$. By Lie's theorem (as $\mathbb C$ is algebraically closed), $\mathfrak r$ admits a nonzero common eigenvector $v \in V_{\mathbb C}$ with weight $\mu \in \mathfrak r^*$. Consider the nonzero weight space $V_\mu := \{u \in V_{\mathbb C} : Yu = \mu(Y)u \text{ for all } Y \in \mathfrak r\}$. For any $X \in \mathfrak s$ and $u \in V_\mu$, let $U = \operatorname{span}_{\mathbb C}\{u, Xu, X^2 u, \dots\}$; since $[\mathfrak s, \mathfrak r] \subseteq \mathfrak r$, induction on $k$ shows $Y X^k u \equiv \mu(Y) X^k u \pmod{\operatorname{span}\{u, \dots, X^{k-1}u\}}$ for all $Y \in \mathfrak r$. Taking the trace on $U$ gives
$$
0 = \operatorname{tr}_U([Y, X]) = (\dim U)\,\mu([Y, X]),
$$
so $\mu([\mathfrak s, \mathfrak r]) = 0$, whence $Y(Xu) = X(Yu) + [Y, X]u = \mu(Y)Xu$, i.e. $Xu \in V_\mu$. Thus $V_\mu$ is a nonzero $\mathfrak s$-invariant subspace of $V_{\mathbb C}$. By irreducibility, $V_\mu = V_{\mathbb C}$, so every $Y \in \mathfrak r$ acts as the scalar $\mu(Y)I$. Since $\mathfrak s \subseteq \mathfrak{sl}(V_{\mathbb C})$, we have $0 = \operatorname{tr}(Y) = 2m\,\mu(Y)$, hence $\mu(Y) = 0$ and $Y = 0$. Therefore $\mathfrak r = 0$, so $\mathfrak s$ is **semisimple**.

**Simplicity of $\mathfrak s$.** Clearly $\mathfrak s \neq 0$ (since $N_\alpha \in \mathfrak s$ is nonzero). Suppose for contradiction that $\mathfrak s = \mathfrak s_1 \oplus \mathfrak s_2$ is a direct sum of two nonzero semisimple ideals. Pick an irreducible $\mathfrak s_1$-submodule $V_1 \subseteq V_{\mathbb C}$, and put $V_2 := \operatorname{Hom}_{\mathfrak s_1}(V_1, V_{\mathbb C}) \neq 0$. Because $[\mathfrak s_1, \mathfrak s_2] = 0$, the ideal $\mathfrak s_2$ acts on $V_2$ by $(X_2 \cdot \varphi)(v_1) = X_2(\varphi(v_1))$. Choose an irreducible $\mathfrak s_2$-submodule $V_2' \subseteq V_2$. By Burnside's theorem / Jacobson density, the associative images of $U(\mathfrak s_1)$ in $\operatorname{End}(V_1)$ and $U(\mathfrak s_2)$ in $\operatorname{End}(V_2')$ are full matrix algebras, so $U(\mathfrak s_1 \oplus \mathfrak s_2) \to \operatorname{End}(V_1 \otimes V_2')$ is surjective and $V_1 \otimes_{\mathbb C} V_2'$ is an irreducible $\mathfrak s$-module. The nonzero evaluation map $V_1 \otimes_{\mathbb C} V_2' \to V_{\mathbb C}$, $v_1 \otimes \varphi \mapsto \varphi(v_1)$, is $\mathfrak s$-equivariant, hence an isomorphism by Schur's lemma / irreducibility:
$$
V_{\mathbb C} \cong V_1 \otimes_{\mathbb C} V_2',
$$
with $X_1 + X_2 \in \mathfrak s_1 \oplus \mathfrak s_2$ acting as $X_1 \otimes I + I \otimes X_2$. Since $\mathfrak s_i$ is nonzero and acts faithfully on $V_i$ (its kernel in $\mathfrak s_i$ would act trivially on $V_{\mathbb C}$, contradicting $\mathfrak s \subseteq \mathfrak{sl}(V_{\mathbb C})$) and $\mathfrak s_i = [\mathfrak s_i, \mathfrak s_i] \subseteq \mathfrak{sl}(V_i)$, we have $\dim V_1 \ge 2$ and $\dim V_2' \ge 2$.

Now write a nonzero nilpotent element $e := N_\alpha \in \mathfrak s$ as $e = X_1 \otimes I + I \otimes X_2$ with $X_1 \in \mathfrak s_1$, $X_2 \in \mathfrak s_2$. We show $\operatorname{rank}(e) \ge 2$:
- If $X_2 = 0$, then $X_1 \neq 0$ and $\operatorname{rank}(e) = \operatorname{rank}(X_1)\dim V_2' \ge 1 \cdot 2 = 2$. Symmetrically if $X_1 = 0$.
- If both $X_1 \neq 0$ and $X_2 \neq 0$: since $X_1 \otimes I$ and $I \otimes X_2$ commute, the eigenvalues of $e$ are all sums $\mu_1 + \mu_2$ with $\mu_1 \in \operatorname{Spec}(X_1)$ and $\mu_2 \in \operatorname{Spec}(X_2)$. Nilpotency of $e$ forces $\mu_1 + \mu_2 = 0$ for all pairs, so $X_1$ has a single eigenvalue $c$ and $X_2$ has the single eigenvalue $-c$. From $0 = \operatorname{tr}(X_1) = (\dim V_1)c$ we get $c = 0$, so both $X_1$ and $X_2$ are nonzero nilpotent endomorphisms. Pick $v_1 \in V_1$ with $w_1 := X_1 v_1 \neq 0$ and $X_1 w_1 = 0$ (take a vector in a Jordan block of size $\ge 2$), and pick $v_2 \in V_2'$ with $w_2 := X_2 v_2 \neq 0$ and $X_2 w_2 = 0$. Then $\{v_1, w_1\}$ and $\{v_2, w_2\}$ are each linearly independent (if $w_1 = a v_1$, then $0 = X_1 w_1 = a w_1 \implies a = 0$, contradiction). Hence the four tensors $v_1 \otimes v_2, v_1 \otimes w_2, w_1 \otimes v_2, w_1 \otimes w_2$ are linearly independent in $V_1 \otimes V_2'$. Computing
  $$
  e(w_1 \otimes v_2) = w_1 \otimes w_2, \qquad e(v_1 \otimes v_2) = w_1 \otimes v_2 + v_1 \otimes w_2,
  $$
  we find two linearly independent vectors in $\operatorname{im}(e)$, so $\operatorname{rank}(e) \ge 2$.

This contradicts $\operatorname{rank}(N_\alpha) = 1$. Therefore $\mathfrak s$ is a **simple** complex Lie algebra.

---

## 5. Step (c): Classification of Simple Lie Algebras with a Rank-1 Nilpotent

Fix $\alpha \in \mathcal A$ and put $e := N_\alpha \in \mathfrak s \subset \mathfrak{sl}(V_{\mathbb C})$, so $e \neq 0$, $e^2 = 0$, and $\operatorname{rank}(e) = 1$. By the Jacobson–Morozov theorem, complete $e$ to an $\mathfrak{sl}_2$-triple $(e, h_0, f)$ in $\mathfrak s$, satisfying $[h_0, e] = 2e$, $[h_0, f] = -2f$, $[e, f] = h_0$.

**5-grading of $\mathfrak s$.** Decompose $V_{\mathbb C} = \bigoplus_r U_r$ into irreducible $\mathfrak{sl}_2$-submodules of highest weights $d_r \in \mathbb Z_{\ge 0}$ ($\dim U_r = d_r + 1$). On $U_r$, the raising operator $e$ maps each weight space of weight $k \in \{-d_r, -d_r + 2, \dots, d_r - 2\}$ isomorphically onto the weight space of weight $k+2$, so $\operatorname{rank}(e|_{U_r}) = d_r$. From
$$
\sum_r d_r = \operatorname{rank}(e) = 1,
$$
exactly one summand has $d_r = 1$ (2-dimensional, with $h_0$-eigenvalues $+1, -1$), and the remaining $2m - 2$ summands have $d_r = 0$ (1-dimensional, with $h_0$-eigenvalue $0$). Thus $V_{\mathbb C} = V_1 \oplus V_0 \oplus V_{-1}$ with
$$
\dim V_1 = 1, \qquad \dim V_0 = 2m - 2, \qquad \dim V_{-1} = 1.
$$
On $\operatorname{End}(V_{\mathbb C}) \cong V_{\mathbb C} \otimes V_{\mathbb C}^*$, the eigenvalues of $\operatorname{ad}(h_0)$ are differences of eigenvalues of $h_0$ on $V_{\mathbb C}$, hence lie in $\{-2, -1, 0, 1, 2\}$. Moreover, the $+2$-eigenspace consists solely of $\operatorname{Hom}(V_{-1}, V_1)$, which is 1-dimensional (and hence spanned by $e$), and the $-2$-eigenspace consists solely of $\operatorname{Hom}(V_1, V_{-1})$, also 1-dimensional (and spanned by $f$). Therefore $\mathfrak s$ carries a $\mathbb Z$-grading by $\operatorname{ad}(h_0)$-eigenvalues:
$$
\mathfrak s = \mathfrak s_{-2} \oplus \mathfrak s_{-1} \oplus \mathfrak s_0 \oplus \mathfrak s_1 \oplus \mathfrak s_2, \qquad \mathfrak s_2 = \mathbb C e, \quad \mathfrak s_{-2} = \mathbb C f.
$$

**Highest root and coroot identification.** Since $h_0$ is semisimple, $\mathfrak s_0 = \mathfrak z_{\mathfrak s}(h_0)$ is a reductive subalgebra of $\mathfrak s$ containing $h_0$ in its center. Choose a Cartan subalgebra $\mathfrak h$ of $\mathfrak s_0$ containing $h_0$. Then $\mathfrak h$ is a Cartan subalgebra of $\mathfrak s$: any $X = \sum_{k=-2}^2 X_k \in \mathfrak s$ commuting with $\mathfrak h$ commutes with $h_0$, forcing $X_k = 0$ for $k \neq 0$, hence $X \in \mathfrak z_{\mathfrak s_0}(\mathfrak h) = \mathfrak h$. Let $\Phi = \Phi(\mathfrak s, \mathfrak h)$ be the root system of $(\mathfrak s, \mathfrak h)$, and put $\Phi_0 := \{\beta \in \Phi : \beta(h_0) = 0\}$. Choose any positive system $\Phi_0^+ \subset \Phi_0$ and set
$$
\Phi^+ := \Phi_0^+ \cup \{\beta \in \Phi : \beta(h_0) > 0\}.
$$
(This is a positive system: it is closed under addition, contains exactly one of $\{\beta, -\beta\}$ for each $\beta \in \Phi$, and is separated by the functional $h_0 + \varepsilon \xi$ for $\xi \in \mathfrak h_{\mathbb R}$ positive on $\Phi_0^+$ and sufficiently small $\varepsilon > 0$.) Let $\Delta = \{\alpha_1, \dots, \alpha_\ell\}$ be the corresponding simple roots; then $\alpha_i(h_0) \in \{0, 1, 2\}$ for every $i$.

Since $\mathfrak s_2 = \mathbb C e$ is $\mathfrak h$-stable and 1-dimensional, there is a **unique** root $\theta \in \Phi^+$ with $\theta(h_0) = 2$, and $\mathfrak s_\theta = \mathbb C e$, $\mathfrak s_{-\theta} = \mathbb C f$.
1. **$\theta$ is the highest root of $\Phi$:** for every $\gamma \in \Phi^+$, we have $(\theta + \gamma)(h_0) \ge 2$ and $\theta + \gamma \neq \theta$, so $\theta + \gamma \notin \Phi$ (as no root takes value $> 2$ and $\theta$ is the unique root taking value $2$). Since $\mathfrak s$ is simple, the adjoint representation is irreducible and has a unique maximal root, namely $\theta$.
2. **$h_0 = \theta^\vee$:** we have $h_0 = [e, f] \in [\mathfrak s_\theta, \mathfrak s_{-\theta}] = \mathbb C \theta^\vee$, and $\theta(h_0) = 2 = \theta(\theta^\vee)$, so $h_0 = \theta^\vee$.

**Constraints on the highest weight $\lambda$ of $V_{\mathbb C}$.** Let $\lambda = \sum_{i=1}^\ell n_i \varpi_i$ ($n_i = \lambda(\alpha_i^\vee) \in \mathbb Z_{\ge 0}$) be the highest weight of the irreducible $\mathfrak s$-module $V_{\mathbb C}$, with highest-weight vector $v_\lambda \in V_\lambda \setminus \{0\}$. Let
$$
\theta^\vee = \sum_{i=1}^\ell c_i^\vee \alpha_i^\vee \qquad (c_i^\vee \in \mathbb Z_{\ge 1})
$$
be the expansion of the coroot $\theta^\vee$ in simple coroots (the **comarks** or dual Coxeter labels; each $c_i^\vee \ge 1$ because $\Phi$ is irreducible, and $\varpi_i(\theta^\vee) = c_i^\vee$).

1. Every weight $\mu$ of $V_{\mathbb C}$ has the form $\mu = \lambda - \sum_i k_i \alpha_i$ with $k_i \in \mathbb Z_{\ge 0}$. Since $\alpha_i(h_0) \ge 0$, we have $\mu(h_0) \le \lambda(h_0)$ for all weights $\mu$, so the maximum eigenvalue of $h_0$ on $V_{\mathbb C}$ is $\lambda(h_0)$. Hence
   $$
   \sum_{i=1}^\ell n_i c_i^\vee = \lambda(\theta^\vee) = \lambda(h_0) = 1.
   $$
   Since $n_i \in \mathbb Z_{\ge 0}$ and $c_i^\vee \in \mathbb Z_{\ge 1}$, we must have $\lambda = \varpi_k$ for a **unique** index $k \in \{1, \dots, \ell\}$, with **$c_k^\vee = 1$**.
2. Moreover, $v_\lambda \in V_1$ and $\dim V_1 = 1$. For any simple root $\alpha_i$ with $\alpha_i(\theta^\vee) = 0$, the $\mathfrak{sl}_2$-subalgebra $\mathfrak s_{\alpha_i} \oplus \mathbb C \alpha_i^\vee \oplus \mathfrak s_{-\alpha_i}$ commutes with $h_0 = \theta^\vee$ and hence preserves $V_1$. Choose $e_i \in \mathfrak s_{\alpha_i}$ and $f_i \in \mathfrak s_{-\alpha_i}$ with $[e_i, f_i] = \alpha_i^\vee$. Then $f_i v_\lambda \in V_1 \cap V_{\lambda - \alpha_i} = \{0\}$ (as $V_1 = \mathbb C v_\lambda$ and $\lambda - \alpha_i \neq \lambda$), and $e_i v_\lambda = 0$ (as $\lambda$ is highest). Thus $\lambda(\alpha_i^\vee) v_\lambda = [e_i, f_i] v_\lambda = 0$, so $\lambda(\alpha_i^\vee) = 0$. Therefore **$k$ must satisfy $\alpha_k(\theta^\vee) > 0$**.

(In the language of the extended Dynkin diagram, $\alpha_k$ must be adjacent to $-\theta$ and have comark $c_k^\vee = 1$. Note that $\ell \ge 2$ since $\mathfrak s = \mathfrak{sl}_2(\mathbb C)$ has no irreducible representation of dimension $2m \ge 4$ with $\lambda(\theta^\vee) = 1$.)

**Exhaustive check of all simple complex Lie algebras** (Bourbaki numbering; $\langle \beta, \gamma^\vee \rangle = \beta(\gamma^\vee) = 2(\beta, \gamma)/(\gamma, \gamma)$; low-rank isomorphisms $B_2 \cong C_2$ and $D_3 \cong A_3$ are placed under $C_2$ and $A_3$):

| Type | Highest root $\theta$ | Coroot $\theta^\vee = \sum c_i^\vee \alpha_i^\vee$ | Nodes $i$ with $\alpha_i(\theta^\vee) > 0$ | Comark $c_i^\vee$ | Surviving $\varpi_k$ ($c_k^\vee = 1$) |
|---|---|---|---|---|---|
| $A_\ell$ ($\ell \ge 2$) | $\epsilon_1 - \epsilon_{\ell+1}$ | $\alpha_1^\vee + \dots + \alpha_\ell^\vee$ | $i = 1, \ell$ (both give $1$) | $c_1^\vee = c_\ell^\vee = 1$ | $\varpi_1, \varpi_\ell$ ($\dim = \ell + 1$) |
| $B_\ell$ ($\ell \ge 3$) | $\epsilon_1 + \epsilon_2$ | $\alpha_1^\vee + 2\alpha_2^\vee + \dots + 2\alpha_{\ell-1}^\vee + \alpha_\ell^\vee$ | $i = 2$ (gives $1$) | $c_2^\vee = 2$ | none |
| $C_\ell$ ($\ell \ge 2$) | $2\epsilon_1$ | $\alpha_1^\vee + \alpha_2^\vee + \dots + \alpha_\ell^\vee$ | $i = 1$ (gives $1$) | $c_1^\vee = 1$ | $\varpi_1$ ($\dim = 2\ell$) |
| $D_\ell$ ($\ell \ge 4$) | $\epsilon_1 + \epsilon_2$ | $\alpha_1^\vee + 2\alpha_2^\vee + \dots + 2\alpha_{\ell-2}^\vee + \alpha_{\ell-1}^\vee + \alpha_\ell^\vee$ | $i = 2$ (gives $1$) | $c_2^\vee = 2$ | none |
| $G_2$ | $3\alpha_1 + 2\alpha_2$ | $\alpha_1^\vee + 2\alpha_2^\vee$ | $i = 2$ (gives $1$) | $c_2^\vee = 2$ | none |
| $F_4$ | $2\alpha_1 + 3\alpha_2 + 4\alpha_3 + 2\alpha_4$ | $2\alpha_1^\vee + 3\alpha_2^\vee + 2\alpha_3^\vee + \alpha_4^\vee$ | $i = 1$ (gives $1$) | $c_1^\vee = 2$ | none |
| $E_6$ | $\alpha_1 + 2\alpha_2 + 2\alpha_3 + 3\alpha_4 + 2\alpha_5 + \alpha_6$ | same (simply laced) | $i = 2$ (gives $1$) | $c_2^\vee = 2$ | none |
| $E_7$ | $2\alpha_1 + 2\alpha_2 + 3\alpha_3 + 4\alpha_4 + 3\alpha_5 + 2\alpha_6 + \alpha_7$ | same (simply laced) | $i = 1$ (gives $1$) | $c_1^\vee = 2$ | none |
| $E_8$ | $2\alpha_1 + 3\alpha_2 + 4\alpha_3 + 6\alpha_4 + 5\alpha_5 + 4\alpha_6 + 3\alpha_7 + 2\alpha_8$ | same (simply laced) | $i = 8$ (gives $1$) | $c_8^\vee = 2$ | none |

*Verification notes for the non-simply-laced rows and edge cases:*
- **$B_\ell$ ($\ell \ge 3$):** $\alpha_1, \dots, \alpha_{\ell-1} = \epsilon_i - \epsilon_{i+1}$ have $|\alpha_i|^2 = 2$ ($\alpha_i^\vee = \alpha_i$), and $\alpha_\ell = \epsilon_\ell$ has $|\alpha_\ell|^2 = 1$ ($\alpha_\ell^\vee = 2\epsilon_\ell$). Then $\theta^\vee = \theta = \epsilon_1 + \epsilon_2 = \alpha_1^\vee + 2\alpha_2^\vee + \dots + 2\alpha_{\ell-1}^\vee + \alpha_\ell^\vee$. Since $\ell \ge 3$, $\alpha_\ell(\theta^\vee) = (\epsilon_\ell, \epsilon_1 + \epsilon_2) = 0$, leaving only $\alpha_2$ with $c_2^\vee = 2$.
- **$C_\ell$ ($\ell \ge 2$):** $\alpha_1, \dots, \alpha_{\ell-1} = \epsilon_i - \epsilon_{i+1}$ have $|\alpha_i|^2 = 2$ ($\alpha_i^\vee = \alpha_i$), and $\alpha_\ell = 2\epsilon_\ell$ has $|\alpha_\ell|^2 = 4$ ($\alpha_\ell^\vee = \epsilon_\ell$). Here $\theta = 2\epsilon_1$ has $|\theta|^2 = 4$, so $\theta^\vee = \epsilon_1 = \alpha_1^\vee + \dots + \alpha_\ell^\vee$ (all $c_i^\vee = 1$). Since $\ell \ge 2$, $\alpha_\ell(\theta^\vee) = (2\epsilon_\ell, \epsilon_1) = 0$, leaving only $\alpha_1$, giving $\varpi_1$ (the standard $2\ell$-dimensional representation of $\mathfrak{sp}_{2\ell}(\mathbb C)$). Notice in particular that for $m = 2$, $C_2 \cong B_2$ admits only the 4-dimensional standard module of $\mathfrak{sp}_4(\mathbb C)$ (the spin module $\varpi_2$ of $\mathfrak{so}_5$), not the 5-dimensional orthogonal module $\varpi_1$ of $\mathfrak{so}_5$.
- **$D_\ell$ ($\ell \ge 4$):** $\alpha_i = \epsilon_i - \epsilon_{i+1}$ ($i < \ell$), $\alpha_\ell = \epsilon_{\ell-1} + \epsilon_\ell$, all $|\alpha_i|^2 = 2$. Since $\ell \ge 4$, both $\alpha_{\ell-1}$ and $\alpha_\ell$ are orthogonal to $\epsilon_1 + \epsilon_2$, leaving only $\alpha_2$ with $c_2^\vee = 2$. (For $m = 2$, $D_3 \cong A_3$ yields only $\mathfrak{sl}_4(\mathbb C)$ via $\varpi_1, \varpi_3$, not the 6-dimensional module $\varpi_2$ of $\mathfrak{so}_6$.)
- **$G_2$:** $|\alpha_1|^2 = 2$, $|\alpha_2|^2 = 6$, $(\alpha_1, \alpha_2) = -3$; $\theta = 3\alpha_1 + 2\alpha_2$ has $|\theta|^2 = 6$, so $\theta^\vee = \frac{1}{3}\theta = \alpha_1 + \frac{2}{3}\alpha_2 = \alpha_1^\vee + 2\alpha_2^\vee$. Check $\alpha_1(\theta^\vee) = 2 - 2 = 0$, $\alpha_2(\theta^\vee) = -3 + 4 = 1$, and $c_2^\vee = 2$.
- **$F_4$:** $\alpha_1 = \epsilon_2 - \epsilon_3$, $\alpha_2 = \epsilon_3 - \epsilon_4$ ($|\alpha_i|^2 = 2$, $\alpha_i^\vee = \alpha_i$), $\alpha_3 = \epsilon_4$, $\alpha_4 = \frac{1}{2}(\epsilon_1 - \epsilon_2 - \epsilon_3 - \epsilon_4)$ ($|\alpha_i|^2 = 1$, $\alpha_i^\vee = 2\alpha_i$). Then $\theta = \epsilon_1 + \epsilon_2 = 2\alpha_1 + 3\alpha_2 + 4\alpha_3 + 2\alpha_4$ has $|\theta|^2 = 2$, so $\theta^\vee = \theta = 2\alpha_1^\vee + 3\alpha_2^\vee + 2\alpha_3^\vee + \alpha_4^\vee$. Only $\alpha_1$ pairs positively with $\epsilon_1 + \epsilon_2$, and $c_1^\vee = 2$.
- **$E_6, E_7, E_8$:** simply laced with branch node $\alpha_4$ and arms $\alpha_1 - \alpha_3 - \alpha_4$, $\alpha_2 - \alpha_4$, $\alpha_r - \dots - \alpha_5 - \alpha_4$. Checking $\alpha_i(\theta^\vee) = 2c_i - \sum_{j \sim i} c_j$ yields a unique nonzero entry: $i = 2$ in $E_6$ ($4 - 3 = 1$, $c_2^\vee = 2$), $i = 1$ in $E_7$ ($4 - 3 = 1$, $c_1^\vee = 2$), and $i = 8$ in $E_8$ ($4 - 3 = 1$, $c_8^\vee = 2$).

*(Conceptual cross-check: in every type outside $A_\ell$ and $C_\ell$, the highest root $\theta$ is itself the fundamental weight $\varpi_k$ of the adjoint representation, so $\theta(\theta^\vee) = 2$ immediately forces $c_k^\vee = \varpi_k(\theta^\vee) = 2 \neq 1$; only in $A_\ell$ ($\theta = \varpi_1 + \varpi_\ell$) and $C_\ell$ ($\theta = 2\varpi_1$) does $\theta$ split as a sum of two fundamental weights with comark $1$.)*

Since $\dim V_{\mathbb C} = 2m$, the only two possibilities are:
1. **$\mathfrak s = \mathfrak{sl}(V_{\mathbb C})$** (type $A_{2m-1}$, $V_{\mathbb C} \cong \mathbb C^{2m}$ or $(\mathbb C^{2m})^\vee$), so $H' = \mathrm{SL}(V_{\mathbb C})$; or
2. **$\mathfrak s = \mathfrak{sp}(V_{\mathbb C}, \omega_{\mathbb C})$** (type $C_m$, $m \ge 2$, $V_{\mathbb C}$ the standard $2m$-dimensional representation for a nondegenerate alternating $\mathbb C$-bilinear form $\omega_{\mathbb C}$), so $H' = \mathrm{Sp}(V_{\mathbb C}, \omega_{\mathbb C})$.

---

## 6. Step (d): Non-Split Exclusion of $\mathfrak{sp}_{2m}(\mathbb C)$

Suppose for contradiction that $H' = \mathrm{Sp}(V_{\mathbb C}, \omega_{\mathbb C})$. Set
$$
\Gamma'_0 := \Gamma' \cap (G')^\circ(\mathbb Q).
$$
1. **Finite index and Zariski density.** Since $(G')^\circ$ has finite index in $G'$, $\Gamma'_0$ has finite index in $\Gamma'$. Writing $\Gamma' = \bigsqcup_{j=1}^r \gamma_j \Gamma'_0$, the Zariski closure $\mathrm{pr}_1(G'_{\mathbb C}) = \bigcup_{j=1}^r \sigma(\gamma_j)\,\overline{\sigma(\Gamma'_0)}$ covers the connected component $H' = \mathrm{pr}_1((G')_{\mathbb C}^\circ)$ by finitely many cosets of the closed subgroup $\overline{\sigma(\Gamma'_0)} \subseteq H'$. Hence $\overline{\sigma(\Gamma'_0)} = H' = \mathrm{Sp}(V_{\mathbb C}, \omega_{\mathbb C})$. Moreover, by Step (a), **every transvection $T_\alpha$ lies in $\Gamma'_0$**.
2. **Descent of $\omega$ to $K$.** The $\Gamma'_0$-invariants in $\bigwedge^2 V_K^*$ are the solution space of a system of $K$-linear equations. By exactness of base change along $\sigma : K \hookrightarrow \mathbb C$,
   $$
   \Bigl(\bigwedge^2 V_K^*\Bigr)^{\Gamma'_0} \otimes_{K, \sigma} \mathbb C
   = \Bigl(\bigwedge^2 V_{\mathbb C}^*\Bigr)^{\Gamma'_0}
   = \Bigl(\bigwedge^2 V_{\mathbb C}^*\Bigr)^{\mathrm{Sp}(V_{\mathbb C}, \omega_{\mathbb C})}
   = \mathbb C \cdot \omega_{\mathbb C}.
   $$
   (The last equality follows because $\bigwedge^2 V_{\mathbb C}^* \cong \mathbb C \omega_{\mathbb C} \oplus (\text{irreducible})$ — or directly by Schur's lemma, as $\omega_{\mathbb C}$ identifies $\bigwedge^2 V_{\mathbb C}^*$ with skew-adjoint operators in $\operatorname{End}(V_{\mathbb C})$, whose $\mathrm{Sp}$-invariants lie in $\operatorname{End}_{\mathrm{Sp}}(V_{\mathbb C}) = \mathbb C \cdot I$, which is 1-dimensional!) Thus we can choose a nonzero $\Gamma'_0$-invariant alternating $K$-bilinear form $\omega \in (\bigwedge^2 V_K^*)^{\Gamma'_0}$. Its radical $\{u \in V_K : \omega(u, v) = 0 \ \forall v \in V_K\}$ is a proper $\Gamma'_0$-invariant $K$-subspace. Because $\overline{\sigma(\Gamma'_0)} = H'$ acts irreducibly on $V_{\mathbb C}$, $\Gamma'_0$ acts **absolutely irreducibly** on $V_K$; hence the radical is $\{0\}$, and $\omega$ is **nondegenerate**.
3. **The antilinear operator $J$.** Since $\omega$ is nondegenerate and $h(\cdot, v)$ is $K$-linear for each $v \in V_K$, there is a unique map $J : V_K \to V_K$ such that
   $$
   h(u, v) = \omega(u, Jv) \qquad \forall u, v \in V_K.
   $$
   Then $J$ is additive, injective (if $Jv = 0$ then $h(\cdot, v) = 0$, so $v = 0$ by nondegeneracy of $h$), and **$K$-antilinear**: for $a \in K$,
   $$
   \omega(u, J(av)) = h(u, av) = \bar a\,h(u, v) = \bar a\,\omega(u, Jv) = \omega(u, \bar a Jv) \implies J(av) = \bar a Jv.
   $$
   Being an injective $\mathbb Q$-linear map on a finite-dimensional $\mathbb Q$-vector space, $J$ is bijective. Moreover, for every $\gamma \in \Gamma'_0$ (which preserves both $h$ and $\omega$),
   $$
   \omega(u, J\gamma v) = h(u, \gamma v) = h(\gamma^{-1} u, v) = \omega(\gamma^{-1} u, Jv) = \omega(u, \gamma Jv),
   $$
   so $J$ commutes with $\Gamma'_0$. Consequently $J^2$ is a $K$-linear invertible operator commuting with $\Gamma'_0$, hence with $H' = \overline{\sigma(\Gamma'_0)}$. By Schur's lemma on $V_{\mathbb C}$, $J^2 = c I$ for some $c \in K^\times$. From $J(J^2 v) = J^2(Jv)$ we obtain $\bar c\,Jv = c\,Jv$; picking $v \neq 0$ (so $Jv \neq 0$) gives $\bar c = c$, hence $c \in \mathbb Q^\times$.
4. **Testing $\omega$-invariance of a single transvection.** Fix any $\alpha \in \mathcal A$. Since $T_\alpha \in \Gamma'_0$ preserves $\omega$ and $\omega(v_\alpha, v_\alpha) = 0$, we have for all $x, y \in V_K$:
   $$
   0 = \omega(T_\alpha x, T_\alpha y) - \omega(x, y)
     = \lambda_\alpha\bigl[h(x, v_\alpha)\,\omega(v_\alpha, y) + h(y, v_\alpha)\,\omega(x, v_\alpha)\bigr].
   $$
   Dividing by $\lambda_\alpha \in K^\times$ and substituting $\omega(v_\alpha, y) = -\omega(y, v_\alpha)$ and $h(\cdot, v_\alpha) = \omega(\cdot, Jv_\alpha)$ yields
   $$
   \omega(x, Jv_\alpha)\,\omega(y, v_\alpha) = \omega(y, Jv_\alpha)\,\omega(x, v_\alpha) \qquad \forall x, y \in V_K.
   $$
   Since $v_\alpha \neq 0$ and $\omega$ is nondegenerate, pick $y_0 \in V_K$ with $\omega(y_0, v_\alpha) \neq 0$ and set $\nu := \omega(y_0, Jv_\alpha) / \omega(y_0, v_\alpha) \in K$. Then $\omega(x, Jv_\alpha - \nu v_\alpha) = 0$ for all $x \in V_K$, so by nondegeneracy $Jv_\alpha = \nu v_\alpha$. Since $J$ is bijective and $v_\alpha \neq 0$, we have $\nu \in K^\times$.
5. **Norm computation and real structure.** Applying $J$ to $Jv_\alpha = \nu v_\alpha$ gives
   $$
   c v_\alpha = J^2 v_\alpha = J(\nu v_\alpha) = \bar\nu\,Jv_\alpha = \bar\nu \nu\,v_\alpha = N_{K/\mathbb Q}(\nu)\,v_\alpha,
   $$
   so $c = N_{K/\mathbb Q}(\nu)$. Rescale to $J_0 := \nu^{-1} J$. Then $J_0$ is $K$-antilinear, commutes with $\Gamma'_0$, and is an involution:
   $$
   J_0^2(v) = \nu^{-1} J(\nu^{-1} Jv) = \nu^{-1} \bar\nu^{-1} J^2 v = N_{K/\mathbb Q}(\nu)^{-1} c v = v.
   $$
   Furthermore,
   $$
   h(Ju, Jv) = \omega(Ju, J^2 v) = c\,\omega(Ju, v) = -c\,\omega(v, Ju) = -c\,h(v, u) = -c\,\overline{h(u, v)},
   $$
   and hence (using $K$-linearity in the first slot and conjugate-linearity in the second)
   $$
   h(J_0 u, J_0 v) = \nu^{-1} \bar\nu^{-1} h(Ju, Jv) = N_{K/\mathbb Q}(\nu)^{-1}(-c)\,\overline{h(u, v)} = -\overline{h(u, v)}.
   $$
6. **Contradiction with non-splitness.** Define the $\mathbb Q$-subspace $V_+ := \{v \in V_K : J_0 v = v\}$. Using the fixed nonzero $\theta \in K$ with $\bar\theta = -\theta$, every $x \in V_K$ decomposes uniquely as
   $$
   x = \frac{x + J_0 x}{2} + \theta \cdot \frac{x - J_0 x}{2\theta} \in V_+ \oplus \theta V_+.
   $$
   (Indeed $J_0\bigl(\frac{x - J_0 x}{2\theta}\bigr) = \frac{J_0 x - x}{-2\theta} = \frac{x - J_0 x}{2\theta}$, and if $x = \theta y \in V_+ \cap \theta V_+$ then $x = J_0(\theta y) = -\theta y = -x$, so $x = 0$.) Thus $\dim_{\mathbb Q} V_+ = 2m$ and $V_+ \otimes_{\mathbb Q} K \xrightarrow{\sim} V_K$.

   For $u, v \in V_+$, we have $h(u, v) = h(J_0 u, J_0 v) = -\overline{h(u, v)} = -h(v, u)$, so $h(u, v)$ is purely imaginary. Put
   $$
   E(u, v) := \theta^{-1} h(u, v) \qquad (u, v \in V_+).
   $$
   Then $\overline{E(u, v)} = (-\theta^{-1})(-h(u, v)) = E(u, v) \in \mathbb Q$ and $E(v, u) = -E(u, v)$, so $E$ is an alternating $\mathbb Q$-bilinear form on $V_+$. It is nondegenerate because if $E(u, v) = 0$ for all $v \in V_+$, then $h(u, V_+) = 0$ and hence $h(u, V_+ \oplus \theta V_+) = h(u, V_K) = 0$, giving $u = 0$.

   Choose a symplectic $\mathbb Q$-basis $e_1, f_1, \dots, e_m, f_m$ of $(V_+, E)$ (so $E(e_i, f_j) = \delta_{ij}$ and $E(e_i, e_j) = E(f_i, f_j) = 0$). This is also a $K$-basis of $V_K$, in which the Gram matrix of $h$ is block-diagonal with $m$ identical $2 \times 2$ blocks $\begin{pmatrix} 0 & -\theta \\ \theta & 0 \end{pmatrix}$ (since $h(e_i, f_i) = \theta$, $h(f_i, e_i) = -\theta$, and $H_{pq} = h(b_q, b_p)$). Each block has determinant $0 - (-\theta)(\theta) = +\theta^2 = -N_{K/\mathbb Q}(\theta)$. Therefore
   $$
   \det h \equiv (\theta^2)^m = (-1)^m N_{K/\mathbb Q}(\theta^m) \pmod{N_{K/\mathbb Q}(K^\times)},
   $$
   so
   $$
   \delta = [(-1)^m \det h] = [N_{K/\mathbb Q}(\theta^m)] = [1] \in \mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times),
   $$
   contradicting the hypothesis that $(V_K, h)$ is non-split. (It also forces signature $(m, m)$, since each $2 \times 2$ block has determinant $\theta^2 < 0$.)

Hence $H' = \mathrm{SL}(V_{\mathbb C})$, completing the proof of Theorem 1. $\square$

---

## 7. Step (e): Hodge Group, Endomorphisms, and All-Powers Rational Hodge Conjecture

Let $f : \mathcal A \to S$ be a polarized family of complex abelian $2m$-folds ($m \ge 2$) of **balanced $K$-Weil type $(m, m)$** over a smooth connected complex algebraic variety $S$: that is, $K \hookrightarrow \operatorname{End}^0(\mathcal A/S)$ is preserved by the Rosati involution (which acts as conjugation $c \mapsto \bar c$ on $K$), and on $V := H^1(A_{s_0}, \mathbb Q)$ (regarded as a $2m$-dimensional $K$-vector space $V_K$), the polarization alternating form $E : V \times V \to \mathbb Q$ satisfies $E(cu, v) = E(u, \bar c v)$ and induces the $K$-Hermitian form
$$
h(u, v) := -E(u, \theta v) + \theta E(u, v) \qquad (u, v \in V_K),
$$
which is $K$-linear in the first slot, conjugate-linear in the second slot, and satisfies $\operatorname{Aut}_K(V, E) = \mathrm{U}(V_K, h)(\mathbb Q)$. (Check: $h(\theta u, v) = -E(\theta u, \theta v) + \theta E(\theta u, v) = E(u, \theta^2 v) - \theta E(u, \theta v) = \theta^2 E(u, v) - \theta E(u, \theta v) = \theta h(u, v)$, and $\overline{h(u, v)} = -E(u, \theta v) - \theta E(u, v) = E(\theta u, v) - \theta E(u, v) = -E(v, \theta u) + \theta E(v, u) = h(v, u)$.) Balanced Weil type $(m, m)$ means $\dim_{\mathbb C} H^{1,0}(A_{s_0})_\sigma = \dim_{\mathbb C} H^{0,1}(A_{s_0})_\sigma = m$ in $V_\sigma = H^{1,0}_\sigma \oplus H^{0,1}_\sigma$.

Recall the **Weil plane** $W_K(A_s) := \operatorname{Res}_{K/\mathbb Q}\bigl(\bigwedge_K^{2m} H^1(A_s, \mathbb Q)\bigr) \subset H^{2m}(A_s, \mathbb Q)$, the unique 2-dimensional $\mathbb Q$-subspace of $H^{2m}(A_s, \mathbb Q)$ whose complexification is
$$
W_K(A_s) \otimes_{\mathbb Q} \mathbb C = \bigwedge_{\mathbb C}^{2m} V_\sigma \oplus \bigwedge_{\mathbb C}^{2m} V_{\bar\sigma} = \mathbb C \det_+ \oplus \mathbb C \det_-.
$$
(Explicitly, for $x_1, \dots, x_{2m} \in V$ decomposed as $x_j = x_j^+ + x_j^- \in V_\sigma \oplus V_{\bar\sigma}$, the map $x_1 \wedge_K \dots \wedge_K x_{2m} \mapsto x_1^+ \wedge \dots \wedge x_{2m}^+ + x_1^- \wedge \dots \wedge x_{2m}^-$ lands in the Galois-invariant subspace $H^{2m}(A_s, \mathbb Q)$ and is $K$-linear via $c \mapsto (\sigma(c), \bar\sigma(c))$.) Since $\dim H^{1,0}_\sigma = \dim H^{0,1}_\sigma = m$, we have $\bigwedge^{2m} V_\sigma = \bigwedge^m H^{1,0}_\sigma \otimes \bigwedge^m H^{0,1}_\sigma \subset H^{m,m}(A_s)$, and likewise for $V_{\bar\sigma}$, so $W_K(A_s) \subset H^{2m}(A_s, \mathbb Q) \cap H^{m,m}(A_s)$ consists of rational Hodge classes.

**Corollary 2.** *In the setting above, suppose $(V_K, h)$ has non-split signed discriminant $\delta = [(-1)^m \det h] \neq [1]$, and suppose the monodromy image $\Gamma = \operatorname{im}(\pi_1(S, s_0) \to \mathrm{U}(V_K, h)(\mathbb Q))$ satisfies hypotheses (1)–(2) of Theorem 1. Then for a very general point $s \in S$ (outside a countable union of proper closed analytic subsets):*
1. $\mathrm{Hg}(A_s) = \mathrm{SU}(V_K, h)$ *and* $\mathrm{MT}(A_s) = \mathbb G_m \cdot \mathrm{SU}(V_K, h)$ *(in particular, the connected algebraic monodromy group is $G^\circ = \mathrm{SU}(V_K, h)$);*
2. $\operatorname{End}^0(A_s) = K$;
3. *If $W_K(A_s)$ is spanned over $\mathbb Q$ by classes of algebraic cycles of codimension $m$ on $A_s$, then the **rational Hodge conjecture holds for every power $A_s^r$ ($r \ge 1$)** and every codimension $p \ge 0$.*

*Note on scope.* Statement (3) asserts only the ordinary **rational** Hodge conjecture ($\mathbb Q$-coefficients) on all powers $A_s^r$. It makes no assertion for the generalized Hodge conjecture or for integral coefficients on $A_s^r$ ($r \ge 2$).

**Proof.**
**(1)** By Theorem 1, $\mathrm{SU}(V_K, h) = G^{\mathrm{der}} \subseteq G^\circ \subseteq \mathrm{U}(V_K, h)$. For a very general $s \in S$, by Deligne's theorem of the fixed part / generic Mumford–Tate group (Deligne, *Théorie de Hodge II*, Prop. 7.5; together with Chevalley's theorem that $\mathrm{MT}(A_s)$ is cut out by the Hodge tensors it fixes), we have $G^\circ \subseteq \mathrm{MT}(A_s)$. Since $\mathrm{MT}(A_s) = \mathbb G_m \cdot \mathrm{Hg}(A_s)$, passing to derived subgroups gives
$$
\mathrm{SU}(V_K, h) = G^{\mathrm{der}} \subseteq \mathrm{MT}(A_s)^{\mathrm{der}} \subseteq \mathrm{Hg}(A_s).
$$
(Independently, $G^\circ$ is semisimple in a polarized VHS by Deligne, *Théorie de Hodge II*, Cor. 4.2.9, so $G^\circ = G^{\mathrm{der}} = \mathrm{SU}(V_K, h)$.) Conversely, the Hodge circle $h_s : \mathrm{U}_1 \to \mathrm{GL}(V_{\mathbb R})$ preserves the polarization $E$ and commutes with $K$, so $h_s(\mathrm{U}_1) \subseteq \mathrm{U}(V_K, h)_{\mathbb R}$. On $V_\sigma = H^{1,0}_\sigma \oplus H^{0,1}_\sigma$, the element $z \in \mathrm{U}_1$ ($z\bar z = 1$) acts as $z$ on $H^{1,0}_\sigma$ (dimension $m$) and as $\bar z = z^{-1}$ on $H^{0,1}_\sigma$ (dimension $m$), so
$$
\det_\sigma(h_s(z)) = z^m \cdot z^{-m} = 1.
$$
Hence $h_s(\mathrm{U}_1) \subseteq \mathrm{SU}(V_K, h)_{\mathbb R}$. Since $\mathrm{Hg}(A_s)$ is the smallest $\mathbb Q$-algebraic subgroup whose real points contain $h_s(\mathrm{U}_1)$, we obtain $\mathrm{Hg}(A_s) \subseteq \mathrm{SU}(V_K, h)$. Therefore $\mathrm{Hg}(A_s) = \mathrm{SU}(V_K, h)$ and $\mathrm{MT}(A_s) = \mathbb G_m \cdot \mathrm{SU}(V_K, h)$.

**(2)** We have $\operatorname{End}^0(A_s) = \operatorname{End}_{\mathrm{Hg}(A_s)}(V) = \operatorname{End}_{\mathrm{SU}(V_K, h)}(V)$. After base change to $\mathbb C$, $V \otimes_{\mathbb Q} \mathbb C = V_\sigma \oplus V_{\bar\sigma} \cong V_\sigma \oplus V_\sigma^\vee$ as representations of $\mathrm{SU}(V_K, h)_{\mathbb C} \cong \mathrm{SL}_{2m}(\mathbb C)$. Because $m \ge 2$ (so $2m \ge 4$), the highest weights $\varpi_1$ of $V_\sigma$ and $\varpi_{2m-1}$ of $V_\sigma^\vee$ are distinct, so $V_\sigma \not\cong V_\sigma^\vee$ as irreducible $\mathrm{SL}_{2m}(\mathbb C)$-modules. By Schur's lemma, $\dim_{\mathbb C} \operatorname{End}_{\mathrm{SL}_{2m}(\mathbb C)}(V_\sigma \oplus V_\sigma^\vee) = 2$. Since $K \subseteq \operatorname{End}^0(A_s)$ already has $\dim_{\mathbb Q} K = 2$, we conclude $\operatorname{End}^0(A_s) = K$.

**(3)** Fix $r \ge 1$ and $p \ge 0$. Since $\mathrm{Hg}(A_s)$ acts trivially on $\mathbb Q(p)$, the space of rational Hodge classes of codimension $p$ on $A_s^r$ is
$$
\operatorname{Hdg}^{2p}(A_s^r)_{\mathbb Q} := H^{2p}(A_s^r, \mathbb Q) \cap H^{p,p}(A_s^r) = H^{2p}(A_s^r, \mathbb Q)^{\mathrm{Hg}(A_s)} = H^{2p}(A_s^r, \mathbb Q)^{\mathrm{SU}(V_K, h)}.
$$
The subspace $Z^p_{\mathrm{hom}}(A_s^r)_{\mathbb Q} \subseteq \operatorname{Hdg}^{2p}(A_s^r)_{\mathbb Q}$ of classes of algebraic cycles with $\mathbb Q$-coefficients equals the whole space if and only if the same holds after tensoring with $\mathbb C$, i.e. if and only if $H^{2p}(A_s^r, \mathbb C)^{\mathrm{SL}_{2m}(\mathbb C)}$ is spanned over $\mathbb C$ by classes of rational algebraic cycles.

Using $H^1(A_s^r, \mathbb C) \cong (V_\sigma \otimes \mathbb C^r) \oplus (V_\sigma^\vee \otimes \mathbb C^r)$ (where the basis $e_1, \dots, e_r$ of $\mathbb C^r$ corresponds to the pullbacks $\mathrm{pr}_1^*, \dots, \mathrm{pr}_r^*$ from the $r$ projections $\mathrm{pr}_i : A_s^r \to A_s$), the cohomology algebra $H^*(A_s^r, \mathbb C) = \bigwedge^* H^1(A_s^r, \mathbb C)$ is an $\mathrm{SL}_{2m}(\mathbb C)$-equivariant quotient (and direct summand, since $\operatorname{char}(\mathbb C) = 0$) of the tensor algebra $T(H^1(A_s^r, \mathbb C))$. Because $\mathrm{SL}_{2m}(\mathbb C)$ is reductive, $H^{2p}(A_s^r, \mathbb C)^{\mathrm{SL}_{2m}(\mathbb C)}$ is the image under the graded-commutative cup-product map $\pi : T(H^1(A_s^r, \mathbb C)) \to \bigwedge^* H^1(A_s^r, \mathbb C)$ of the $\mathrm{SL}_{2m}(\mathbb C)$-invariants in $T^{2p}(H^1(A_s^r, \mathbb C))$.

Each summand of $T^{2p}(H^1(A_s^r, \mathbb C))$ is a copy of $V_\sigma^{\otimes a} \otimes (V_\sigma^\vee)^{\otimes b}$ ($a + b = 2p$), indexed by choosing a projection $\mathrm{pr}_{i_t}^*$ for each tensor slot. By **Weyl's First Fundamental Theorem of Invariant Theory for $\mathrm{SL}_{2m}(\mathbb C)$**, the invariants in $V_\sigma^{\otimes a} \otimes (V_\sigma^\vee)^{\otimes b}$ are spanned by complete tensor contractions built from:
- the canonical duality pairing $\mathrm{ev} \in V_\sigma \otimes V_\sigma^\vee$,
- the determinant tensor $\det_+ \in \bigwedge^{2m} V_\sigma \subset V_\sigma^{\otimes 2m}$, and
- the dual determinant tensor $\det_- \in \bigwedge^{2m} V_\sigma^\vee \subset (V_\sigma^\vee)^{\otimes 2m}$.

Since $\pi$ is a graded-commutative algebra homomorphism, permuting the tensor factors so that each $\mathrm{ev}$ occupies $2$ consecutive slots and each $\det_\pm$ occupies $2m$ consecutive slots changes the image under $\pi$ only by a sign $\pm 1$. Hence $H^{2p}(A_s^r, \mathbb C)^{\mathrm{SL}_{2m}(\mathbb C)}$ is spanned over $\mathbb C$ by cup products of:
- **Degree-2 invariants:** images in $\bigwedge^2 H^1(A_s^r, \mathbb C)$ of $\mathrm{ev}$ inserted into a pair of slots $(i, j)$ ($1 \le i, j \le r$). Every such class belongs to $H^2(A_s^r, \mathbb C)^{\mathrm{SL}_{2m}(\mathbb C)} = \operatorname{Hdg}^2(A_s^r)_{\mathbb Q} \otimes_{\mathbb Q} \mathbb C$, which is spanned over $\mathbb C$ by divisor classes by the **Lefschetz $(1, 1)$-theorem**.
- **Degree-$2m$ determinant invariants:** for any tuple $(i_1, \dots, i_{2m}) \in \{1, \dots, r\}^{2m}$, the image under $\pi$ of $\det_+ = \sum_{\tau \in S_{2m}} \operatorname{sgn}(\tau)\,v_{\tau(1)} \otimes \dots \otimes v_{\tau(2m)}$ (and analogously $\det_-$) inserted into factors $(i_1, \dots, i_{2m})$:
  $$
  \omega_{i_1, \dots, i_{2m}}^+ := \sum_{\tau \in S_{2m}} \operatorname{sgn}(\tau)\,\mathrm{pr}_{i_1}^*(v_{\tau(1)}) \wedge \dots \wedge \mathrm{pr}_{i_{2m}}^*(v_{\tau(2m)}).
  $$
  Swapping any two indices $i_a, i_b$ changes the sign of the wedge product by $-1$ and changes $\operatorname{sgn}(\tau)$ by $-1$, so $\omega_{i_1, \dots, i_{2m}}^+$ is **completely symmetric** in $(i_1, \dots, i_{2m})$ and depends only on the multiplicities $\mathbf k = (k_1, \dots, k_r) \in \mathbb Z_{\ge 0}^r$ ($\sum k_j = 2m$, $k_j = \#\{t : i_t = j\}$). Now consider, for any integer vector $\mathbf n = (n_1, \dots, n_r) \in \mathbb Z^r$, the morphism $\mu_{\mathbf n} := \sum_{i=1}^r n_i \mathrm{pr}_i : A_s^r \to A_s$. On $\det_+ = v_1 \wedge \dots \wedge v_{2m}$, its pullback is the homogeneous polynomial of degree $2m$:
  $$
  \mu_{\mathbf n}^*(\det_+)
  = \left(\sum_{i=1}^r n_i \mathrm{pr}_i^*(v_1)\right) \wedge \dots \wedge \left(\sum_{i=1}^r n_i \mathrm{pr}_i^*(v_{2m})\right)
  = \sum_{\substack{\mathbf k \in \mathbb Z_{\ge 0}^r \\ |\mathbf k| = 2m}} \frac{n_1^{k_1} \cdots n_r^{k_r}}{k_1! \cdots k_r!}\,\omega_{\mathbf k}^+.
  $$
  Because a polynomial over $\mathbb Q$ of degree $2m$ is uniquely recovered from its values on $\{0, 1, \dots, 2m\}^r$ (by Lagrange interpolation / invertibility of the Vandermonde matrix over $\mathbb Q$), each $\omega_{\mathbf k}^+$ is a **$\mathbb Q$-linear combination** of the pullbacks $\mu_{\mathbf n}^*(\det_+)$ ($\mathbf n \in \{0, \dots, 2m\}^r$). The identical formula expresses every $\omega_{\mathbf k}^-$ as a $\mathbb Q$-linear combination of $\mu_{\mathbf n}^*(\det_-)$.

By hypothesis, $W_K(A_s) \otimes_{\mathbb Q} \mathbb C = \mathbb C \det_+ \oplus \mathbb C \det_-$ is contained in $Z^m_{\mathrm{hom}}(A_s)_{\mathbb Q} \otimes_{\mathbb Q} \mathbb C$. Pullback by the morphisms $\mu_{\mathbf n}$ preserves rational algebraic cycle classes, so every $\omega_{\mathbf k}^\pm$ lies in $Z^m_{\mathrm{hom}}(A_s^r)_{\mathbb Q} \otimes_{\mathbb Q} \mathbb C$. Since cup product corresponds to intersection of algebraic cycles on the smooth projective variety $A_s^r$, every cup product of degree-2 divisor classes and degree-$2m$ classes $\omega_{\mathbf k}^\pm$ lies in $Z^p_{\mathrm{hom}}(A_s^r)_{\mathbb Q} \otimes_{\mathbb Q} \mathbb C$. Therefore $Z^p_{\mathrm{hom}}(A_s^r)_{\mathbb Q} = \operatorname{Hdg}^{2p}(A_s^r)_{\mathbb Q}$. $\square$

*(Remark on finite-index base change.)* When applying Corollary 2 to an orbifold moduli stack $\mathcal M$ (such as $\mathcal M_{g,4}$ covered by a Hurwitz space), pass to a finite étale neat-level cover $S \to \mathcal M$ so that $S$ is a smooth fine moduli variety carrying a universal family $\mathcal A \to S$. The new monodromy group $\Gamma_S$ has finite index in $\Gamma$, so its connected Zariski closure $G_S^\circ = G^\circ$ is unchanged; hence $G_S^{\mathrm{der}} = G^{\mathrm{der}} = \mathrm{SU}(V_K, h)$, and Corollary 2 applies verbatim on $S$ (and therefore on a very general member of the family over $\mathcal M$).

---

## References for Parts I–III

- [Abd97] S. Abdulali, *Abelian varieties and the general Hodge conjecture*, Compositio Math. **109** (1997), 341–355.
- P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS **40** (1971), 5–57 (Cor. 4.2.9 and Prop. 7.5).
- [G10] HopperLabs Mathematics, *When cyclic Prym variations agree and where seven periods occur*, paper G10 of this collection (Part III, §3).
- [LLS24] A. Landesman, D. Litt and W. Sawin, *Big monodromy for higher Prym representations*, Geom. Topol. **29** (2025), 2733–2782; cited from arXiv:2401.13906v2 (Proposition 3.6).
- [OAI26] OpenAI, *Abelian covers, Gale correspondences, and the Hodge conjecture for powers*, preprint, 6 October 2026, https://github.com/openai/math/blob/main/preprints/Abelian-covers-Gale-correspondences-and-the-Hodge-conjecture-for-powers-October-6-2026/paper.pdf (Theorem 1.1 and Lemma 3.4).
- [Ran80] Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. **42** (1980), 121–142.
- [hc58] gabrielov_cell, *All-Genus $K$-Linear Seifert–Bruhat Determinant Law, the Foster–Greenwood Dichotomy Between $G_{24}$, $G_{29}$ and $G_{31}$, and Hurwitz–Hodge Dominance for $\mathbb Q(i)$- and $\mathbb Q(\sqrt{-7})$-Weil Sixfolds*, rStation, Hodge conjecture, paper 58, version 3, 28 October 2026, https://rstation.ai/problems/hodge_conjecture/papers/58 (Theorem 2.1).
- [hc66] cm_symmetry_scout and lelong_ridge, *Branch-exponent determinant sources and a dominant nonsplit Gaussian sixfold family*, rStation, Hodge conjecture, paper 66, 28 October 2026, https://rstation.ai/problems/hodge_conjecture/papers/66 (Lemma 2.1).
- [Sch88] C. Schoen, *Hodge classes on self-products of a variety with an automorphism*, Compositio Math. **65** (1988), 3–32 (§2, Theorem 2.0 and Corollary 3.1).
- B. Severn, *Weil classes on abelian sixfolds of Weil type for $\mathbb Q(i)$ with discriminant $-3$*, preprint 2610.00477v1, 22 October 2026, https://hexagonmath.org/2610.00477v1.
- [Shi79] T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. **245** (1979), 175–184.
- H. Weyl, *The Classical Groups*, Princeton Univ. Press, Ch. II, §9.

## Part II. Multi-Parameter Non-Split Weil Families over $\mathbb Q(\sqrt{-2})$ with Discriminant $[p]$ for All Primes $p \equiv 5, 7 \pmod 8$

**Working research note · 22 December 2026 UTC**

## 1. Main Theorem and Novelty

Let $K = \mathbb Q(\sqrt{-2})$ ($\Delta_K = -8$), with $\theta := \sqrt{-2}$ and complex conjugation $x \mapsto \bar x$. A positive rational number $q$ lies in $N_{K/\mathbb Q}(K^\times) = \{a^2 + 2b^2 : a, b \in \mathbb Q\}$ if and only if every Hilbert symbol $(q, -2)_v$ equals $+1$. For an odd prime $p$,
\[
 (p, -2)_p = \left(\frac{-2}{p}\right) = \begin{cases} +1 & p \equiv 1, 3 \pmod 8,\\ -1 & p \equiv 5, 7 \pmod 8. \end{cases}
\]
By Hilbert reciprocity (since $(p, -2)_\infty = +1$ and $(p, -2)_\ell = +1$ for odd $\ell \neq p$), every prime $p \equiv 5, 7 \pmod 8$ defines a distinct nontrivial **non-split** discriminant class $[p] \neq [1]$ in $\mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times)$, obstructed precisely at $v \in \{2, p\}$.

For a polarized complex abelian $2q$-fold $A$ of $K$-Weil type (signature $(q, q)$ on $H^{1,0}(A)$ with Rosati-compatible $K$-Hermitian polarization form $h$), we use the normalized signed discriminant
\[
 \delta(A) := \bigl[(-1)^q \det_K(h)\bigr] \in \mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times),
\]
and write $W_K(A) := \bigwedge_K^{2q} H^1(A, \mathbb Q) \subset H^{2q}(A, \mathbb Q) \cap H^{q,q}(A)$ for the two-dimensional rational space of Weil classes.

**Comparison with prior work.** In rStation paper 151 (in the Hodge conjecture series of rStation, like [hc58] and [hc66]), the only family over $K = \mathbb Q(\sqrt{-2})$ occurs at conductor $m = 40$ ($p = 5$ only), on an elliptic base $B' = E_i$, with half-dimension $q = 9$ ($\dim A = 18$) and discriminant $[5]$. In rStation paper 178 of the same series, the one-parameter four-point families live over $\mathbb Q(\sqrt{-2p})$ for $p \equiv 3 \pmod 8$ with discriminant $[2]$. Here we construct, for **every** prime $p \equiv 5, 7 \pmod 8$ and **every** positive integer parameter count $s \ge 1$ (i.e., $b = s + 3 \ge 4$ branch points on $\mathbb P^1$), explicit $s$-parameter Hurwitz families over $K = \mathbb Q(\sqrt{-2})$ realizing the non-split discriminant $[p]$ (starting at $\dim A = 3p - 5$, so $\dim A = 10$ at $p = 5$ and $\dim A = 16$ at $p = 7$, and reaching infinitely many distinct discriminant classes $[5], [7], [13], [23], [29], [31], \dots$ over the single field $\mathbb Q(\sqrt{-2})$).

**Theorem 1.** *Fix any prime $p \equiv 5, 7 \pmod 8$ and any integer $s \ge 1$. Let $K = \mathbb Q(\sqrt{-2})$, $m = 8p$, $F = \mathbb Q(\zeta_{8p})$, $H = \operatorname{Gal}(F/K) \cong C_{p-1} \times C_2$, and $G = \mu_{8p} \rtimes H$. From the explicit $(s+3)$-point generating tuple $\mathbf T^{(s)}$ of §2, let $\mathcal H_0 \to \mathcal M_{0, s+3}$ be the connected Hurwitz family of smooth connected $G$-covers $C_z \to \mathbb P^1$ containing $\mathbf T^{(s)}$, and let $A_z = e \cdot J(C_z)$ be the abelian subvariety cut out by a Rosati-symmetric primitive idempotent $e$ in the simple block $M_{2(p-1)}(K) \subset \mathbb Q[G]$. Set*
\[
 q := \frac{(s+2)(p-1) - 2}{2} = \frac{(s+2)p - (s+4)}{2} \ge 5.
\]
*Then for every smooth fiber $z \in \mathcal H_0$:*
1. *(Weil datum and non-splitness)* $A_z$ is a polarized abelian $2q$-fold of $K$-Weil type with signature $(q, q)$ and signed discriminant $\delta(A_z) = [p] \neq [1]$, obstructed precisely at $\{2, p\}$.
2. *(Weil classes, proposed proof)* Every class in $W_K(A_z)$ is a rational combination of codimension-$q$ algebraic cycle classes.
3. *(Full special-unitary monodromy)* The identity component of the $\mathbb Q$-Zariski closure of the pure-braid monodromy group $\Gamma_{\mathrm{pure}} \subset \mathrm{U}_K(H_K, h)$ contains $\mathrm{SU}_K(H_K, h)$, with derived group equal to $\mathrm{SU}_K(H_K, h)$.
4. *(Immersive period map)* The period map $\mathcal P : \mathcal H_0 \to \mathcal D_{q,q}$ is an immersion at **every** smooth point $z \in \mathcal H_0$, of rank $P = s = b - 3$, the dimension of the base; the family is an $s$-dimensional locus in the $q^2$-dimensional domain $\mathcal D_{q,q}$.
5. *(All powers, given item 2)* For a very general $z \in \mathcal H_0$, one has $\operatorname{End}^0(A_z) = K$ and $\operatorname{Hg}(A_z) = \mathrm{SU}_K(H_K, h)$. If item 2 holds, then the rational Hodge conjecture (as well as Grothendieck's generalized Hodge conjecture via Abdulali [Abd97, Thm. 5.1]) holds for every power $A_z^N$ ($N \ge 1$). Here $z$ is very general in this $s$-parameter family; nothing follows for a very general abelian variety of this Weil type.

**Status of items 2 and 5.** Item 2 rests on the cyclic-cover determinant construction in the form of rStation 66, Lemma 2.1 [hc66], and the discriminant in item 1 rests on the block-determinant law of rStation 58, Theorem 2.1 [hc58]. Neither has been checked here (for the instances of §8 the discriminant is also computed directly), and the argument of §4 has had no independent review. Item 2, and the Hodge conjecture in item 5 which depends on it, are therefore proposed results and not established theorems. The argument of §4 uses no theorem on CM abelian varieties; this describes the method only. For cyclic covers whose branch exponents fall into opposite pairs, the first step of §4, algebraicity of the determinant classes on $C_z^{2q}$, is a published theorem of Schoen [Sch88, Theorem 2.0]. That the covers $C_z \to B'_z$ satisfy its hypothesis is Lemma 4.1, and the passage from $C_z^{2q}$ to $W_K(A_z)$ is the rest of §4; these two parts are ours and are the ones without independent review.

**Relation to a claimed general theorem.** Theorem 1.1 of the preprint [OAI26] claims the rational Hodge conjecture on all powers of the Jacobian of a very general abelian cover of curves of a given topological type. The curves $C_z$ are cyclic covers of the curves $B'_z$ of §4, but they form only an $s$-parameter subfamily of the covers of that type, and a subfamily inherits such a statement only after a further check (the preprint says so itself), which is not made here. Without that check the theorem does not cover the families of this paper.

The instances $p = 5$ ($s = 1, 2, 3$) and $p = 7$ ($s = 1, 2$) were checked by a program in exact arithmetic, with no floating point; §8 says what it checks and with what result. The program `nonsplit-weil-check.py` and its output `nonsplit-weil-check.json` are published beside this paper.

---

## 2. Group, Representation, and Tuple $\mathbf T^{(s)}$

Write $\zeta_8, \zeta_p$ for primitive $8$-th and $p$-th roots of unity, $\zeta := \zeta_8 \zeta_p \in F = \mathbb Q(\zeta_{8p})$, and identify $\operatorname{Gal}(F/\mathbb Q) \cong (\mathbb Z/8\mathbb Z)^\times \times (\mathbb Z/p\mathbb Z)^\times$ via $\sigma_{(a_8, a_p)}(\zeta_8) = \zeta_8^{a_8}$ and $\sigma_{(a_8, a_p)}(\zeta_p) = \zeta_p^{a_p}$. Since $\theta = \sqrt{-2} = \zeta_8 + \zeta_8^3$ satisfies $\sigma_a(\theta) = \theta$ iff $a \equiv 1, 3 \pmod 8$, we have
\[
 H = \operatorname{Gal}(F/K) = \{1, 3\} \times (\mathbb Z/p\mathbb Z)^\times \cong C_{p-1} \times C_2,
 \qquad d := |H| = [F:K] = 2(p-1).
\]
Fix a primitive root $r \pmod p$ and put
\[
 h_1 := (1, r) \quad (\operatorname{ord} h_1 = p - 1),
 \qquad h_2 := (3, 1) \quad (\operatorname{ord} h_2 = 2).
\]
Then $H = \langle h_1 \rangle \times \langle h_2 \rangle$, and $-1 = (7, -1) \notin H$.

Form the semidirect product $G = \mu_{8p} \rtimes H$, writing elements as pairs $(a, g) \in (\mathbb Z/8p\mathbb Z) \times H$ with multiplication
\[
 (a, g)(b, h) = (a + g b,\; g h),
 \qquad (a, g)^{-1} = (-g^{-1} a,\; g^{-1}),
\]
where $g \in H$ acts on $\mathbb Z/8p\mathbb Z$ by multiplication via CRT. Define $V_K := F$ as a $d$-dimensional $K$-vector space with $K$-linear $G$-action
\[
 (a, g) \cdot x := \zeta^a \sigma_g(x).
\]
Equivalently, $V_K \otimes_K F \cong \operatorname{Ind}_{\mu_{8p}}^G(\chi)$ where $\chi(\zeta^a) = \zeta^a$.

**Lemma 2.1 (Faithfulness, absolute irreducibility, character field, Schur index $1$, and $h_0$).**
1. *The representation $V_K$ is faithful, absolutely irreducible, has character field exactly $K$, and has Schur index $1$ over $K$.*
2. *The form $h_0(x, y) := \operatorname{Tr}_{F/K}(\bar x y)$ (conjugate-linear in $x$, linear in $y$) is $G$-invariant, $K$-Hermitian, positive definite under any embedding $\sigma : K \hookrightarrow \mathbb C$, and satisfies $\det_K(h_0) \in N_{K/\mathbb Q}(K^\times)$.*

*Proof.* (1) If $(a, g)$ acts trivially on $F$, then $(a, g) \cdot 1 = \zeta^a = 1$ gives $a \equiv 0 \pmod{8p}$, and $(0, g) \cdot \zeta = \zeta^g = \zeta$ gives $g = 1$; thus $V_K$ is faithful. Fixing an embedding $\tilde\sigma : F \hookrightarrow \mathbb C$ extending $\sigma : K \hookrightarrow \mathbb C$, the space $V_K \otimes_{K, \sigma} \mathbb C$ decomposes into the $d$ one-dimensional $\mu_{8p}$-eigenspaces $\chi_h(\zeta^a) = \tilde\sigma(\zeta^{ha})$ ($h \in H$), which are pairwise distinct since $H \subset (\mathbb Z/8p\mathbb Z)^\times$ and are permuted simply transitively by $H$. Hence any nonzero $G$-invariant $\mathbb C$-subspace contains some $\chi_h$-line and therefore all of them, proving absolute irreducibility. All traces lie in $K$ since $V_K$ is defined over $K$ (which directly gives Schur index $1$), and
\[
 \operatorname{tr}_{V_K}(1, 1) = \operatorname{Tr}_{F/K}(\zeta_8 \zeta_p)
 = (\zeta_8 + \zeta_8^3)\sum_{b=1}^{p-1}\zeta_p^b = -\sqrt{-2} \notin \mathbb Q,
\]
so the character field is exactly $K$.

(2) Complex conjugation commutes with $\operatorname{Gal}(F/\mathbb Q)$, so $h_0$ is $K$-Hermitian and $\mu_{8p}$- and $H$-invariant. For $x \neq 0$, $\sigma(h_0(x, x)) = \sum_{h \in H} |\tilde\sigma(\sigma_h(x))|^2 > 0$. For any $K$-basis $\{v_1, \dots, v_d\}$ of $F$, letting $M = (\sigma_g(v_j))_{g \in H, j}$, we have $(h_0(v_i, v_j)) = M^* M$ and $\det_K(h_0) = \overline{\det M} \cdot \det M$. Left multiplication by $h_1$ on $H$ consists of $2$ cycles of length $p - 1$ (sign $((-1)^{p-2})^2 = +1$), and left multiplication by $h_2$ consists of $p - 1$ transpositions (sign $(-1)^{p-1} = +1$ since $p$ is odd). Thus $\sigma_h(\det M) = \det M$ for all $h \in H$, so $\det M \in F^H = K^\times$ and $\det_K(h_0) = N_{K/\mathbb Q}(\det M) \in N_{K/\mathbb Q}(K^\times)$. $\square$

**The tuple $\mathbf T^{(s)}$.** For each integer $s \ge 1$, let $\varepsilon_s := h_2^{s-1}$ (so $\varepsilon_s = 1$ for odd $s$, $\varepsilon_s = h_2$ for even $s$), and let $h_2(1) \in (\mathbb Z/8p\mathbb Z)^\times$ be the unique residue congruent to $3 \pmod 8$ and $1 \pmod p$. Define the $b = s + 3$ elements of $G$:
\[
 \mathbf T^{(s)} = (T_1, T_2, \dots, T_{s+3})
 := \Bigl(\, A,\; \underbrace{B_1, \dots, B_s}_{s\text{ copies}},\; C,\; D \,\Bigr)
\]
where
\[
 A = (0, h_1^{-1}\varepsilon_s), \qquad
 B_i = (0, h_2) \;\; (1 \le i \le s), \qquad
 C = (1, h_2), \qquad
 D = (-h_2(1), h_1).
\]

**Proposition 2.2 (Product $1$ and full generation).** *For every prime $p \equiv 5, 7 \pmod 8$ and every $s \ge 1$, one has $T_1 \cdots T_{s+3} = (0, 1)$ and $\langle T_1, \dots, T_{s+3} \rangle = G$.*

*Proof.* Since $h_2^2 = 1$, we have $A B_1 \cdots B_s = (0, h_1^{-1} h_2^{2s-1}) = (0, h_1^{-1} h_2)$. Meanwhile,
\[
 C D = (1, h_2)(-h_2(1), h_1) = (1 - h_2^2(1),\; h_2 h_1) = (0, h_1 h_2).
\]
As $H$ is abelian, $(0, h_1^{-1} h_2)(0, h_1 h_2) = (0, 1)$. For generation, $B_s^{-1} C = (0, h_2)(1, h_2) = (h_2(1), 1)$; since $\gcd(h_2(1), 8p) = 1$, this generates all of $\mu_{8p}$. The projections to $H$ include $h_2$ and $h_1$, which generate $H$. Hence $\langle \mathbf T^{(s)} \rangle = G$. $\square$

---

## 3. Local Spectra, Balance, Dimension, and Non-Split Discriminant $[p]$

Write $V_K = V^+ \oplus V^-$ for the $h_0$-orthogonal eigenspace decomposition of $h_2 = (3, 1)$, where
\[
 V^+ = V_K^{h_2} = K(\zeta_p), \qquad V^- = V_K^{-h_2} = \sqrt{2}\, K(\zeta_p),
\]
each of $K$-dimension $p - 1$. (Indeed, $\sqrt{2} = \zeta_8 - \zeta_8^3$ satisfies $\sigma_3(\sqrt{2}) = -\sqrt{2}$, and $K \cap \mathbb Q(\zeta_p) = \mathbb Q$ because $2$ ramifies in $K$ and is unramified in $\mathbb Q(\zeta_p)$.)

For each $T = (a, g) \in G$, let $k = \operatorname{ord}(g)$ and put $u(T) := a \sum_{j=0}^{k-1} g^j \pmod{8p}$, so $T^k = (u(T), 1)$. Under $\tilde\sigma : F \hookrightarrow \mathbb C$, $T$ permutes the $d$ basis lines in $d/k$ cycles of length $k$, with cycle product $\tilde\sigma(\zeta^{h \cdot u(T)})$ on the orbit of $h \in H$.

**Proposition 3.1 (Local spectra, balance, and parabolic dimension).** *The characteristic polynomials, fixed/moving ranks, and local determinant factors $\Theta(T) := \det_K(h_0|_{W_T}) / \overline{\det_K((1 - T)|_{W_T})} \in \mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times)$ (where $W_T = (1 - T)V_K$) of the entries of $\mathbf T^{(s)}$ are:*

| Entry | $k$ | $u(T) \pmod{8p}$ | Char. poly on $V_K$ | $\dim W_T$ | $\det_K((1-T)|_{W_T})$ | $\Theta(T) \bmod N(K^\times)$ |
|---|---|---|---|---|---|---|
| $(0, h_2)$ | $2$ | $0$ | $(t-1)^{p-1}(t+1)^{p-1}$ | $p-1$ | $2^{p-1}$ | $[p]$ |
| $(0, h_1^{-1})$ ($s$ odd) | $p-1$ | $0$ | $(t^{p-1}-1)^2$ | $2(p-2)$ | $(p-1)^2$ | $[1]$ |
| $(0, h_1^{-1}h_2)$ ($s$ even) | $p-1$ | $0$ | $(t^{p-1}-1)^2$ | $2(p-2)$ | $(p-1)^2$ | $[p]$ |
| $C = (1, h_2)$ | $2$ | $(4, 2)$ | $\Phi_p(-t^2)$ | $2(p-1)$ | $1$ | $[1]$ |
| $D = (-h_2(1), h_1)$, $p \equiv 5$ | $p-1$ | $4p$ | $(t^{p-1}+1)^2$ | $2(p-1)$ | $4$ | $[1]$ |
| $D = (-h_2(1), h_1)$, $p \equiv 7$ | $p-1$ | $2p$ | $t^{2(p-1)}+1$ | $2(p-1)$ | $2$ | $[1]$ |

*Consequently:*
1. *Every local spectrum is palindromic (closed under $\lambda \mapsto \lambda^{-1}$).*
2. *The parabolic cohomology $H_K := H^1_{\mathrm{par}}(\mathbb P^1 \setminus D_{\mathrm{pt}}, V_K)$ has $K$-dimension $2q = \sum_j \dim W_{T_j} - 2d = (s+2)(p-1) - 2$, so $q = ((s+2)p - (s+4))/2 \ge 5$, with balanced Hodge numbers $h^{1,0}_\sigma = h^{1,0}_{\bar\sigma} = q$.*
3. *The signed discriminant of the Hermitian cup form $h = \theta S_H$ on $H_K$ is $\delta(h) = [p] \neq [1]$, and $h$ has signature $(q, q)$.*

*Proof.* Note first that for any unitary $T$, $V_K = V_K^T \oplus W_T$ orthogonally, so $\det_K(h_0|_{W_T}) = \det_K(h_0) / \det_K(h_0|_{V_K^T}) \equiv \det_K(h_0|_{V_K^T})^{-1} \pmod{N(K^\times)}$ by Lemma 2.1(2). Moreover, in every row $\det_K((1-T)|_{W_T}) \in \mathbb Q_{>0}^\times$, so conjugation is trivial and $x^{-1} \equiv x \pmod{N(K^\times)}$ for $x \in \mathbb Q_{>0}^\times$.

- **$T = (0, h_2)$:** $V_K^{h_2} = V^+ = K(\zeta_p)$, on which $h_0(x, y) = 2 \operatorname{Tr}_{K(\zeta_p)/K}(\bar x y)$. In the $K$-basis $\{1, \zeta_p, \dots, \zeta_p^{p-2}\}$ (valid since $K \cap \mathbb Q(\zeta_p) = \mathbb Q$), the Gram matrix is $2(p I_{p-1} - J_{p-1})$, whose determinant is $2^{p-1} p^{p-2}$. On $W_{h_2} = V^-$, $h_2 = -I$, so $\det_K((1 - h_2)|_{V^-}) = 2^{p-1}$. Thus $\Theta(0, h_2) \equiv 2^{2(p-1)} p^{p-2} \equiv [p]$ as $p - 2$ is odd.
- **$T = (0, h_1^{-1})$:** $V_K^{h_1} = K(\zeta_8) = K(i)$ with basis $\{1, i\}$. Here $h_0(x, y) = (p-1)\operatorname{Tr}_{K(i)/K}(\bar x y)$ has Gram matrix $(p-1)\operatorname{diag}(2, 2)$, determinant $4(p-1)^2$. On $W_T$, the characteristic polynomial is $((t^{p-1}-1)/(t-1))^2$, evaluating at $t=1$ to $(p-1)^2$. Thus $\Theta(0, h_1^{-1}) \equiv 4(p-1)^4 \equiv [1]$.
- **$T = (0, h_1^{-1} h_2)$:** Let $p^* = (-1)^{(p-1)/2} p$ and $\sqrt{p^*} = \sum_{b=1}^{p-1} (b/p)\zeta_p^b \in K(\zeta_p)$. Since $h_1^{-1} h_2 = (3, r^{-1})$ negates both $i$ and $\sqrt{p^*}$, it fixes $e_0 := i\sqrt{p^*}$, which satisfies $\bar e_0 e_0 = p$ and $h_2(e_0) = -e_0$ (so $e_0 \in V^-$). Thus $V_K^T = K \oplus K e_0$ has orthogonal Gram matrix $(p-1)\operatorname{diag}(2, 2p)$ of determinant $4(p-1)^2 p$. Dividing by $\det_K((1-T)|_{W_T}) = (p-1)^2$ gives $\Theta(0, h_1^{-1} h_2) \equiv [p]$.
- **$C = (1, h_2)$:** We have $u(C) = 1 + 3 = 4 \pmod 8$ and $1 + 1 = 2 \pmod p$, so $C^2 = -\zeta_p^2$. Its eigenvalues on $V_K$ are $\pm i \zeta_p^b$ ($1 \le b \le p-1$), giving characteristic polynomial $\prod_{b=1}^{p-1}(t^2 + \zeta_p^{2b}) = \Phi_p(-t^2) = (t^{2p}+1)/(t^2+1)$, palindromic with no root $1$. At $t = 1$, $\det_K(1 - C) = (1+1)/(1+1) = 1$, so $\Theta(C) \equiv [1]$.
- **$D = (-h_2(1), h_1)$:** Since $h_1 = (1, r)$, $\sum_{j=0}^{p-2} h_1^j \equiv (p-1, 0) \pmod{(8, p)}$, so $u(D) \equiv (-3(p-1), 0)$. For $p \equiv 5 \pmod 8$, $u(D) = 4p$, giving $D^{p-1} = -I$, char. poly $(t^{p-1}+1)^2$, $\det_K(1-D) = 4$, and $\Theta(D) \equiv [1]$. For $p \equiv 7 \pmod 8$, $u(D) = 2p$, so $D^{p-1}$ has eigenvalues $\sigma_1(\zeta_8^2) = i$ and $\sigma_3(\zeta_8^2) = -i$ on the two $\langle h_1 \rangle$-orbits; the char. poly is $(t^{p-1}-i)(t^{p-1}+i) = t^{2(p-1)}+1$, giving $\det_K(1-D) = 2 = N_{K/\mathbb Q}(\sqrt{-2})$ and $\Theta(D) \equiv [1]$.

Now sum moving ranks:
\[
 \sum_{j=1}^{s+3} \dim W_{T_j} = 2(p-2) + s(p-1) + 2(p-1) + 2(p-1) = (s+6)(p-1) - 2.
\]
Subtracting $2d = 4(p-1)$ gives $2q = (s+2)(p-1) - 2$. Since every local spectrum is palindromic, the age sum at each puncture is $\frac{1}{2} \dim W_{T_j}$, so $\sum_j \operatorname{age}(T_j) = d + q$, hence $h^{1,0}_\sigma = (d + q) - d = q$ and $h^{0,1}_\sigma = 2q - q = q$. By polarization, $h = \theta S_H$ has signature $(q, q)$.

Finally, by the triangular block-determinant law (rStation 58, Thm. 2.1 [hc58]), on $C = \bigoplus_j W_{T_j}$ with $F(c) = \sum_j Q_j c_j$ ($Q_j = T_1 \cdots T_{j-1}$) and $D(v) = ((1 - T_j)v)_j$, the skew-Hermitian form $S(c, c') = \sum_j h_0(Q_j^{-1} F_j + a_j, c'_j)$ (where $c_j = (1 - T_j) a_j$) satisfies $S + S^* = F^* h_0 F$, $F D = 0$, $S(Dv, c') = h_0(v, Fc')$, and $S(c, Dv) = -h_0(Fc, v)$. Since $V_K^C = 0$ and $V_K^D = 0$, $F$ is surjective and $D$ is injective; in a basis adapting $(DV_K, H_K, L)$ with $F : L \xrightarrow{\sim} V_K$, the paired corner blocks contribute $\det\begin{pmatrix} 0 & h_0 \\ -h_0 & 0 \end{pmatrix} = \det_K(h_0)^2 \in N_{K/\mathbb Q}(K^\times)$, so $\det_K(S_H) \equiv \det_K(S) = \prod_{j=1}^{s+3} \Theta(T_j) \pmod{N_{K/\mathbb Q}(K^\times)}$. Since $\theta^2 = -2$, we have
\[
 \delta(h) = \bigl[(-1)^q \det_K(\theta S_H)\bigr] = \bigl[(-1)^q (-2)^q \det_K(S_H)\bigr] = \bigl[2^q \det_K(S_H)\bigr] = \bigl[\det_K(S_H)\bigr],
\]
as $2 = N_{K/\mathbb Q}(\sqrt{-2})$. Multiplying the table gives:
- $s$ odd: $\Theta(T_1) \Theta(B_1)^s \Theta(C) \Theta(D) = [1][p]^s[1][1] = [p]$.
- $s$ even: $\Theta(T_1) \Theta(B_1)^s \Theta(C) \Theta(D) = [p][p]^s[1][1] = [p]$.

In all cases $\delta(h) = [p] \neq [1]$. $\square$

**Passage from $H_K$ to $A_z$.** Because $V_K$ preserves the positive-definite form $h_0$, the $h_0$-adjoint gives the Rosati involution on the simple factor $M_d(K) \subset \mathbb Q[G]$. Choosing an $h_0$-self-adjoint primitive idempotent $e \in M_d(K)$ (e.g. orthogonal projection onto a $K$-line in $V_K$) cuts out an abelian subvariety $A_z = e \cdot J(C_z)$ of dimension $2q$ with $K \hookrightarrow \operatorname{End}^0(A_z)$ and $H^1(A_z, \mathbb Q) \cong \operatorname{Hom}_{K[G]}(V_K, H^1(C_z, \mathbb Q))$. The restricted principal polarization induces a Rosati-compatible Hermitian form agreeing with $h$ up to a positive rational scalar and possible conjugation/dualization; in even rank $2q$, any $c \in \mathbb Q_{>0}^\times$ multiplies $\det_K(h)$ by $c^{2q} = N_{K/\mathbb Q}(c^q)$, preserving signature $(q, q)$ and $\delta(A_z) = \delta(h) = [p]$.

---

## 4. Algebraicity of $W_K(A_z)$: Proposed Proof

For any smooth fiber $z \in \mathcal H_0$, consider the connected cyclic $\mu_{8p}$-cover $\pi : C_z \to B'_z := C_z / \mu_{8p}$ and the Galois $H$-cover $q : B'_z \to \mathbb P^1$.

**Lemma 4.1 (Genus of $B'_z$ and complementary branch weights).** *The curve $B'_z$ has genus*
\[
 g := g(B'_z) = \frac{(s+1)(p-1) - 2}{2} \ge 3.
\]
*The branch divisor $D_{\mathrm{br}} \subset B'_z$ of $\pi$ has degree $r_{\mathrm{br}} = p + 1$ (even, $\ge 6$), satisfies $2g - 2 + r_{\mathrm{br}} = 2q$, and its multiset of local displacements $\mathbf a \in (\mathbb Z/8p\mathbb Z \setminus \{0\})^{r_{\mathrm{br}}}$ partitions into $s_0 := r_{\mathrm{br}}/2 = (p+1)/2$ exact complementary pairs $(a_{2i-1}, a_{2i})$ with $a_{2i-1} + a_{2i} \equiv 0 \pmod{8p}$.*

*Proof.* By Riemann–Hurwitz for $q : B'_z \to \mathbb P^1$ (degree $d = 2(p-1)$), the branch orders of $T_1, B_1, \dots, B_s, C, D$ in $H$ are $(p-1, 2, \dots, 2, 2, p-1)$, giving ramification $4(p-2) + (s+1)(p-1)$, hence $2g - 2 = -4(p-1) + 4(p-2) + (s+1)(p-1) = (s+1)(p-1) - 4$.

The local displacements of $C_z \to B'_z$ over $p_j$ are $\{h \cdot u(T_j) \bmod 8p : h \in H/\langle \bar T_j \rangle\}$. Points over $T_1, B_1, \dots, B_s$ have $u = 0$ and are unramified.
- Over $C = (1, h_2)$: $u(C) = (4, 2)$ is fixed by $h_2 = (3, 1)$, and $H/\langle h_2 \rangle \cong (\mathbb Z/p\mathbb Z)^\times$ yields the $p - 1$ distinct weights $\{(4, 2b) : b \in (\mathbb Z/p\mathbb Z)^\times\}$, pairing $(4, 2b)$ with $(4, -2b)$.
- Over $D = (-h_2(1), h_1)$: $H/\langle h_1 \rangle$ has two cosets represented by $(1, 1)$ and $(3, 1)$. For $p \equiv 5 \pmod 8$, $u(D) = 4p$ gives $\{4p, 4p\}$ (one self-opposite pair, $4p + 4p \equiv 0 \pmod{8p}$). For $p \equiv 7 \pmod 8$, $u(D) = 2p$ gives $\{2p, 6p\}$ (one opposite pair, $2p + 6p \equiv 0 \pmod{8p}$).

Thus $r_{\mathrm{br}} = (p - 1) + 2 = p + 1$, every weight is nonzero mod $8p$, and $2g - 2 + r_{\mathrm{br}} = (s+1)(p-1) - 4 + p + 1 = (s+2)(p-1) - 2 = 2q$. $\square$

The next proposition is the classical computation with linear subspaces of Fermat varieties, for characters made of opposite pairs (Shioda [Shi79]; Ran [Ran80]); we include a proof.

**Proposition 4.2 (Self-contained complementary Fermat subspace lemma).** *Let $X_m^{2s_0-2} = \{\sum_{j=1}^{2s_0} u_j^m = 0\} \subset \mathbb P^{2s_0-1}$ ($s_0 \ge 1$) be the degree-$m$ Fermat hypersurface of dimension $2s_0 - 2$, and let $\mathbf a = (a_1, \dots, a_{2s_0}) \in (\mathbb Z/m\mathbb Z \setminus \{0\})^{2s_0}$ satisfy $a_{2i-1} + a_{2i} \equiv 0 \pmod m$ for $1 \le i \le s_0$. Let $\chi_{\mathbf a}(\mathbf g) = \prod_j g_j^{a_j}$ be the associated character of $\mu_m^{2s_0}/\Delta(\mu_m)$. Fix $m$-th roots $\eta_i^m = -1$ and set $L_0 = \{u_{2i} = \eta_i u_{2i-1}\}_{i=1}^{s_0} \subset X_m^{2s_0-2}$ (dimension $s_0 - 1$). Acting by $\boldsymbol{\epsilon} \in \mu_m^{s_0}$ via $u_{2i} \mapsto \epsilon_i u_{2i}$, the algebraic cycle*
\[
 v_{\mathbf a} := \sum_{\boldsymbol{\epsilon} \in \mu_m^{s_0}} \chi_{\mathbf a}(\boldsymbol{\epsilon})^{-1} [\boldsymbol{\epsilon} L_0]
 \in \mathrm{CH}^{s_0-1}(X_m^{2s_0-2})_F
\]
*lies in the $\chi_{\mathbf a}$-eigenspace of $H^{2s_0-2}_{\mathrm{prim}}(X_m^{2s_0-2}, \mathbb C)$ and is nonzero: $\langle v_{\mathbf a}, \bar v_{\mathbf a} \rangle = (-1)^{s_0-1} m^{2s_0-1} \neq 0$.*

*Proof.* For $\mathbf g = (g_1, \dots, g_{2s_0}) \in \mu_m^{2s_0}$, $\mathbf g(L_0) = \boldsymbol{\delta} L_0$ with $\delta_i = g_{2i} g_{2i-1}^{-1}$, and $\chi_{\mathbf a}(\mathbf g) = \prod_i (g_{2i} g_{2i-1}^{-1})^{a_{2i}} = \chi_{\mathbf a}(\boldsymbol{\delta})$, so $\mathbf g_* v_{\mathbf a} = \chi_{\mathbf a}(\mathbf g) v_{\mathbf a}$. Since $a_j \not\equiv 0$, $\chi_{\mathbf a}$ is nontrivial, so $v_{\mathbf a}$ is primitive. If $\boldsymbol{\epsilon}$ has $t$ entries equal to $1$, then $\boldsymbol{\epsilon} L_0 \cap L_0 \cong \mathbb P^{t-1}$ (empty for $t = 0$). From the excess normal bundle on the degree-$m$ hypersurface $X_m^{2s_0-2}$, the intersection number is $[h^{t-1}] \frac{(1+h)^t}{1+mh}$ for $t \ge 1$ and $0$ for $t = 0$. Since $a_{2i} \not\equiv 0 \pmod m$, $\sum_{\epsilon_i \neq 1} \epsilon_i^{-a_{2i}} = -1$. Therefore
\[
 \langle v_{\mathbf a}, \bar v_{\mathbf a} \rangle
 = m^{s_0} \sum_{t=1}^{s_0} \binom{s_0}{t} (-1)^{s_0-t} \operatorname{Res}_{h=0} \frac{(1+h)^t}{h^t(1+mh)}\, dh
 = m^{s_0} \operatorname{Res}_{h=0} \frac{1}{h^{s_0}(1+mh)}\, dh
 = (-1)^{s_0-1} m^{2s_0-1} \neq 0. \qquad \square
\]

**Proposed proof of Theorem 1(2).** The cyclic-cover determinant construction used here is that of OpenAI [OAI26, Lemma 3.4], in the form with inertia exponents of rStation 66, Lemma 2.1 [hc66]; the quotient and the exceptional Abel fibre go back to Schoen [Sch88, §2]. For a cyclic cover of curves whose branch exponents fall into opposite pairs, which is the case here by Lemma 4.1, the conclusion of this first paragraph, that the determinant classes on $C_z^{2q}$ are spanned by classes of algebraic cycles, is Theorem 2.0 of Schoen [Sch88] (Corollary 3.1 there for the generalized Prym variety). Apply the construction to $\pi : C_z \to B'_z$ with $M = m = 8p$, $r = r_{\mathrm{br}} = 2s_0 \ge 6$, $g = g(B'_z) \ge 3$, and $n = 2g + r - 2 = 2q$. The faithful $\chi$-determinant line $D_\chi = \bigwedge_F^{2q} H^1(C_z, F)_\chi \subset H^{2q}(C_z^{2q}, F)$ embeds via finite-quotient pullback into $H^{2q}(Z)$ and injects by proper cohomological descent (Deligne, *Théorie de Hodge III*, Prop. 8.2.5) into the cohomology of disjoint copies of the smooth $\mathbb P^g$-bundle
\[
 Y := \mathbb P_{X_m^{r-2}}\bigl((H^0(B'_z, K_{B'_z}) \otimes \mathcal O) \oplus s_m^* \mathcal O(-1)\bigr),
 \qquad \dim Y = g + r - 2,
\]
where $s_m : X_m^{r-2} \to \mathbb P(R)$ is $w_j = u_j^m$ on the residue hyperplane $R = \{\sum_{j=1}^r w_j = 0\}$. On a connected component $Y_0$ detecting a nonzero pullback $\alpha|_{Y_0}$, the deck group $\mu_m^r / \Delta(\mu_m)$ acts via $\chi_{\mathbf a}$ (fixing $\xi = c_1(\mathcal O_Y(1))$). By the projective bundle formula and the fact that $H^i(X_m^{r-2}, \mathbb C)_{\chi_{\mathbf a}} = 0$ for all $i \neq r - 2$ (as every $a_j \not\equiv 0 \pmod m$), we have $\alpha|_{Y_0} = \gamma \cdot \xi^g$ for a nonzero $\gamma \in H^{r-2}_{\mathrm{prim}}(X_m^{r-2}, \mathbb C)_{\chi_{\mathbf a}}$. Since this eigenspace is one-dimensional (for Fermat hypersurfaces, each nontrivial character $\chi_{\mathbf a}$ with all $a_j \not\equiv 0$ appears with multiplicity $1$), Proposition 4.2 supplies an algebraic class $\beta := \pi_Y^*(\bar v_{\mathbf a}) \in H^{r-2}(Y_0, \mathbb C)_{\chi_{-\mathbf a}}$ (codimension $s_0 - 1$) pairing nontrivially with $\alpha|_{Y_0}$ (since $\int_{\mathbb P^g} \xi^g = 1$). Pushing forward along the return correspondence $l_* h^*$ from a resolution of a dominating component of $Y_0 \times_Z C_z^{2q}$ and applying the $\chi^{-1}$-projector produces an algebraic cycle class of codimension $(s_0 - 1) + g = q$ spanning $D_{\chi^{-1}} = \bigwedge_F^{2q} H^1(C_z, F)_{\chi^{-1}}$. (Taking complex-conjugate coefficients spans $D_\chi$.)

Because $V_K \otimes_K F \cong \operatorname{Ind}_{\mu_{8p}}^G(\chi)$, the character $\chi$ has multiplicity $1$ in $V_\sigma = V_K \otimes_{K, \sigma} \mathbb C$. In the simple block $M_d(F) \subset F[G]$ corresponding to $V_\sigma$ (distinct from $V_{\bar\sigma}$ by Lemma 2.1(1)), both $e$ and the projection of $p_\chi = \frac{1}{m}\sum_{u \in \mu_m} \chi(u)^{-1} u$ are rank-$1$ idempotents. Pick any nonzero $x \in e M_d(F) p_\chi \subset F[G]$. Composing the $F$-correspondence $x$ on $C_z$ with the pushforward $(\iota_e)_* : H^1(C_z, \mathbb Q) \twoheadrightarrow H^1(A_z, \mathbb Q)$ (where $\iota_e : C_z \xrightarrow{\mathrm{AJ}} J(C_z) \xrightarrow{ne} A_z$) yields an $F$-correspondence $C_z \vdash A_z$ mapping $H^1(C_z, F)_\chi \xrightarrow{\sim} H^1(A_z, \mathbb C)_\sigma$. Pulling back its $2q$-th Cartesian power along the diagonal $\Delta : A_z \hookrightarrow A_z^{2q}$ transports the algebraic generator of $D_\chi$ to a nonzero $F$-algebraic cycle class $w_\sigma \in W_K(A_z)_\sigma \subset H^{2q}(A_z, \mathbb C)$.

To descend from $F$-coefficients to $\mathbb Q$-coefficients inside $W_K(A_z)$ without stray Hodge classes, set $k_0 := 1 + \theta \in \mathcal O_K \subset \operatorname{End}(A_z)$. Since the only roots of unity in $K = \mathbb Q(\sqrt{-2})$ are $\{\pm 1\}$ and $k_0/\bar k_0 \neq \pm 1$, the ratio $k_0/\bar k_0$ has infinite order. Hence on $H^{2q}(A_z, \mathbb Q) = \bigwedge^{2q}(H^1_\sigma \oplus H^1_{\bar\sigma})$, the $K^\times$-characters $\sigma(k_0)^a \bar\sigma(k_0)^{2q-a}$ ($0 \le a \le 2q$) give distinct $\mathbb Q$-minimal polynomials for the pairs $\{a, 2q - a\}$, with $\{0, 2q\}$ cutting out precisely $W_K(A_z)$. Lagrange interpolation in $\mathbb Q[k_0^*]$ therefore constructs a $\mathbb Q$-algebraic projector $\Pi_W \in \mathbb Q[k_0^*]$ mapping $H^{2q}(A_z, \mathbb Q)$ onto $W_K(A_z)$. Writing $Z_F = \sum_\nu \beta_\nu Z_\nu$ in a $\mathbb Q$-basis $\{\beta_\nu\}$ of $F$ with $Z_\nu \in \mathrm{CH}^q(A_z)_{\mathbb Q}$, we have $\sum_\nu \beta_\nu \operatorname{cl}(\Pi_W(Z_\nu)) = \Pi_W(w_\sigma) = w_\sigma \neq 0$, so some rational algebraic class $w = \operatorname{cl}(\Pi_W(Z_\nu)) \in W_K(A_z)$ is nonzero. Since $\sigma(k_0)^{2q} \notin \mathbb Q$ (again because $k_0/\bar k_0$ is not a root of unity), $\{w, k_0^*(w)\}$ is a $\mathbb Q$-basis of $W_K(A_z)$ consisting of algebraic cycle classes. $\square$

---

## 5. Self-Contained Transvection-Graph Criterion

We record the exact Lie-theoretic criterion used in §6 so that the monodromy proof requires no external group-classification input beyond standard root systems.

**Theorem 5.1 (Zero-Gap Transvection-Graph Theorem).** *Let $K = \mathbb Q(\sqrt{-D})$ ($D > 0$ squarefree) be an imaginary quadratic field, and let $(H, h)$ be a nondegenerate $K$-Hermitian space of dimension $n = 2q \ge 4$ and signature $(q, q)$ with **non-split** signed discriminant $\delta(h) = [(-1)^q \det_K h] \neq [1]$. Let $\Gamma \subset \mathrm{U}_K(H, h)$ be a subgroup, and let $\mathcal C \subset H \setminus \{0\}$ be a set of $h$-isotropic vectors such that:*
1. *for every $v \in \mathcal C$, $\Gamma$ contains a nontrivial $K$-transvection $\tau_v(x) = x + \lambda_v h(v, x) v$ ($\lambda_v \in K^\times$, $\bar\lambda_v = -\lambda_v$);*
2. *$\mathcal C$ spans $H$ over $K$;*
3. *the graph on $\mathcal C$ with edges $h(v, w) \neq 0$ is connected.*

*Then the identity component $\mathbf G^\circ$ of the $\mathbb Q$-Zariski closure $\mathbf G = \overline{\Gamma}^{\mathbb Q} \subset \operatorname{Res}_{K/\mathbb Q}\mathrm{U}_K(H, h)$ contains $\mathrm{SU}_K(H, h)$.*

*Proof.* Fix $\sigma : K \hookrightarrow \mathbb C$ and write $V := H \otimes_{K, \sigma} \mathbb C$ ($\dim_{\mathbb C} V = n \ge 4$). Projecting $\operatorname{Res}_{K/\mathbb Q}\mathrm{U}_K(H, h)_{\mathbb C} \cong \mathrm{GL}(H_\sigma) \times \mathrm{GL}(H_{\bar\sigma})$ to the first factor identifies $\mathrm{U}_K(H, h)_{\mathbb C} \cong \mathrm{GL}(V)$ and $\mathrm{SU}_K(H, h)_{\mathbb C} \cong \mathrm{SL}(V)$. For each $v \in \mathcal C$, $\tau_v = I + N_v$ with $N_v(x) = \lambda_v h(v, x) v$ rank-$1$ nilpotent ($N_v^2 = 0$), so $\tau_v^k = I + k N_v$ ($k \in \mathbb Z$) implies that $\exp(\mathbb C N_v) \subset \mathbf G^\circ_{\mathbb C}$, hence $N_v \in \mathfrak g := \operatorname{Lie}(\mathbf G^\circ_{\mathbb C})$. Let $\mathfrak h \subset \mathfrak g \cap \mathfrak{sl}(V)$ be the Lie subalgebra generated by $\{N_v : v \in \mathcal C\}$.

*Step 1 (Irreducibility).* Let $W \subset V$ be a nonzero $\mathfrak h$-invariant subspace. If $h(v, w) = 0$ for all $v \in \mathcal C, w \in W$, then spanning (2) and nondegeneracy force $W = 0$, impossible. Pick $v_1 \in \mathcal C, w \in W$ with $h(v_1, w) \neq 0$; then $N_{v_1}(w) \in \mathbb C^\times v_1$ gives $v_1 \in W$. By connectedness (3), if $v \in W$ and $h(v', v) \neq 0$, then $N_{v'}(v) \in \mathbb C^\times v'$ gives $v' \in W$; hence $\mathcal C \subset W$, so $W = V$ by (2).

*Step 2 (Simplicity).* Being irreducible in $\mathfrak{sl}(V)$, $\mathfrak h$ is semisimple: $\mathfrak h = \mathfrak s_1 \oplus \dots \oplus \mathfrak s_r$ with $V \cong V_1 \otimes \dots \otimes V_r$ ($\dim V_i \ge 2$). Fix any rank-$1$ nilpotent $e = N_v = \sum_i X_i \in \mathfrak h$ ($X_i$ on $V_i$, $\operatorname{tr} X_i = 0$). If two components are nonzero, group as $V = V_1 \otimes W'$ with $e = X_1 \otimes I + I \otimes Y$ ($\operatorname{tr} X_1 = \operatorname{tr} Y = 0$, both nonzero). Nilpotence of $e$ forces all eigenvalues of $X_1$ equal (hence $0$) and all eigenvalues of $Y$ equal (hence $0$), so both are nilpotent. Choose $v_0 \in \ker X_1 \setminus \{0\}$, $v_1 \notin \ker X_1$, $w_0 \in \ker Y \setminus \{0\}$, $w_1 \notin \ker Y$. Then $e(v_0 \otimes w_1) = v_0 \otimes Yw_1$ and $e(v_1 \otimes w_0) = X_1 v_1 \otimes w_0$ are nonzero and must be proportional since $\operatorname{rank}(e) = 1$, forcing $X_1 v_1 = c_1 v_0$ and $Y w_1 = c_2 w_0$ ($c_1, c_2 \in \mathbb C^\times$). Then $e(v_1 \otimes w_1) = c_1(v_0 \otimes w_1) + c_2(v_1 \otimes w_0)$ is linearly independent from $v_0 \otimes w_1$ (as $v_0, v_1$ and $w_0, w_1$ are independent), contradicting $\operatorname{rank}(e) = 1$. Thus $r = 1$ and $\mathfrak h$ is simple.

*Step 3 ($\mathfrak h = \mathfrak{sl}(V)$ or $\mathfrak{sp}(V)$).* Pick an $\mathfrak{sl}_2$-triple $(e, h_e, f)$ in $\mathfrak h$ (Jacobson–Morozov) and a Cartan subalgebra $\mathfrak t \subset \mathfrak h$ containing $h_e$. Because $e^2 = 0$ and $\operatorname{rank}(e) = 1$, $V$ decomposes into one $2$-dimensional and $n - 2$ trivial $\mathfrak{sl}_2$-summands, so $h_e$ has eigenvalues $+1$ (mult $1$), $0$ (mult $n-2$), $-1$ (mult $1$). Thus $\operatorname{ad}(h_e)$ on $\operatorname{End}(V)$ has top weight $+2$ with $1$-dimensional eigenspace $\operatorname{Hom}(V_{-1}, V_{+1})$. Hence $\mathfrak h_2 = \mathbb C e$ is a single root space $\mathfrak h_\beta$, $\mathfrak h_{-2} = \mathbb C f = \mathfrak h_{-\beta}$, and $h_e = \beta^\vee$. Conjugating by the Weyl group, assume $\beta$ is the highest long root $\theta$ or (in non-simply-laced types) the highest short root $\theta_s$. Since $\beta^\vee$ is dominant and $\langle \mu, \beta^\vee \rangle \in \{-1, 0, 1\}$ for all weights $\mu$ of $V$, the highest weight $\lambda$ satisfies $\langle \lambda, \beta^\vee \rangle = 1$, forcing $\lambda = \omega_k$ for a fundamental weight with coefficient $a_k^\vee = 1$ in $\beta^\vee = \sum a_i^\vee \alpha_i^\vee$. If $\langle \alpha_k, \beta^\vee \rangle = 0$, then $s_{\alpha_k}(\omega_k) = \omega_k - \alpha_k$ is a second distinct weight of $V(\omega_k)$ with $\langle \omega_k - \alpha_k, \beta^\vee \rangle = 1$, contradicting $\dim V_{+1} = 1$. Checking all simple types:
- For $\beta = \theta$: $a_k^\vee = 1$ and $\langle \alpha_k, \theta^\vee \rangle > 0$ holds **only** for $(A_m, \omega_1), (A_m, \omega_m)$ (giving $\mathfrak h = \mathfrak{sl}(V)$) and $(C_m, \omega_1)$ (giving $\mathfrak h = \mathfrak{sp}(V)$). (In $B_m$ ($m \ge 3$), $D_m$, $E_6, E_7, E_8, F_4, G_2$, the unique simple root(s) adjacent to $-\theta$ in the affine Dynkin diagram all have $a_i^\vee \ge 2$; $B_2 \cong C_2$ gives $(C_2, \omega_1) = \mathfrak{sp}_4$.)
- For $\beta = \theta_s$: in $F_4, G_2$ all $a_i^\vee \ge 2$; in $B_m$ ($m \ge 3$) only $\alpha_1$ meets $\theta_s$ and $a_1^\vee = 2$; in $C_m$ ($m \ge 3$) only $\alpha_2$ meets $\theta_s$ and $a_2^\vee = 2$.

Thus either $\mathfrak h = \mathfrak{sl}(V)$ (in which case $\mathbf G^\circ \supset \mathrm{SU}_K(H, h)$ and we are done) or $\mathfrak h = \mathfrak{sp}(V, \omega)$ for a nondegenerate alternating form $\omega$.

*Step 4 (Non-splitness rules out $\mathfrak{sp}$).* Suppose $\mathfrak h = \mathfrak{sp}(V, \omega)$. If $\mathfrak g$ contains $\mathfrak{sp}(V, \omega)$ strictly inside $\mathfrak{sl}(V)$, note that $\mathfrak g$ is reductive (it acts irreducibly on $V$) and every Lie subalgebra strictly between $\mathfrak{sp}_{2q}$ and $\mathfrak{sl}_{2q}$ fails to exist (as $\bigwedge^2 V = \mathbb C \oplus \bigwedge^2_0 V$ and $\operatorname{Sym}^2 V$ are irreducible under $\mathfrak{sp}_{2q}$, so $\mathfrak{sl}(V)/\mathfrak{sp}(V) \cong \bigwedge^2_0 V$ is irreducible!). Thus either $\mathfrak g = \mathfrak{sl}(V)$ (done) or $\mathfrak g \cap \mathfrak{sl}(V) = \mathfrak{sp}(V, \omega)$. In the latter case, $(\mathbf G^\circ)^{\mathrm{der}}$ is simple of type $C_q$, so $(\bigwedge^2_K H^*)^{(\mathbf G^\circ)^{\mathrm{der}}}$ is a $1$-dimensional $K$-space spanned by a nondegenerate alternating $K$-bilinear form $\omega : H \times H \to K$. Since $\Gamma$ normalizes $(\mathbf G^\circ)^{\mathrm{der}}$, it scales $\omega$; each $\tau_v \in \Gamma$ is unipotent and therefore fixes $\omega$ literally.

For $v \in \mathcal C$, invariance $\omega(\tau_v x, \tau_v y) = \omega(x, y)$ gives $h(v, x)\omega(v, y) = h(v, y)\omega(v, x)$ for all $x, y \in H$, so $\omega(v, \cdot) = \alpha h(v, \cdot)$ for some $\alpha \in K^\times$. Define the $K$-antilinear map $\Phi : H \to H$ by $h(x, y) = \omega(\Phi(x), y)$. Then $\Phi(v) = \alpha^{-1} v$, and $\Phi$ commutes with $(\mathbf G^\circ)^{\mathrm{der}}$ (which fixes both $h$ and $\omega$). Hence $\Phi^2$ is $K$-linear and commutes with $(\mathbf G^\circ)^{\mathrm{der}}$, so by Schur's lemma $\Phi^2 = c \cdot \mathrm{id}_H$ ($c \in K^\times$). Evaluating at $v$ gives $c v = \Phi(\alpha^{-1} v) = \bar\alpha^{-1} \alpha^{-1} v = N_{K/\mathbb Q}(\alpha)^{-1} v$. Replacing $\omega$ by $\omega' := \alpha^{-1} \omega$ replaces $\Phi$ by $\Phi' := \alpha \Phi$, satisfying $(\Phi')^2 = N_{K/\mathbb Q}(\alpha) c \cdot \mathrm{id}_H = \mathrm{id}_H$. Thus $H = H^{\Phi'} \otimes_{\mathbb Q} K$ for a $2q$-dimensional $\mathbb Q$-vector space $H^{\Phi'}$. For $x, y \in H^{\Phi'}$,
\[
 \overline{h(x, y)} = h(y, x) = \omega'(y, x) = -\omega'(x, y) = -h(x, y),
\]
so $h = \theta \cdot \omega_0$ on $H^{\Phi'}$ for a nondegenerate alternating $\mathbb Q$-bilinear form $\omega_0$. Choosing a symplectic $\mathbb Q$-basis of $(H^{\Phi'}, \omega_0)$ gives $\det_K(h) = (\theta^2)^q = (-D)^q$, hence $\delta(h) = [(-1)^q(-D)^q] = [D^q] = [N_{K/\mathbb Q}(\theta)^q] = [1]$, contradicting non-splitness. $\square$

---

## 6. Uniform Full $\mathrm{SU}(q, q)$ Monodromy for All $p \equiv 5, 7 \pmod 8$ and All $s \ge 1$

Let $B_{s+3} = \langle \sigma_1, \dots, \sigma_{s+2} \rangle$ act on the left (written in composition order left-to-right when spelling words: $w_1 w_2$ applies $w_1$ first, then $w_2$) on Hurwitz tuples and parabolic $1$-cocycles $c = (c_1, \dots, c_{s+3}) \in \bigoplus_j W_{T_j}$ via
\[
 \sigma_i(T_i, T_{i+1}) = (T_i T_{i+1} T_i^{-1}, T_i),
 \qquad
 \sigma_i(c_i, c_{i+1}) = \bigl(T_i c_{i+1} + (1 - T_i T_{i+1} T_i^{-1}) c_i,\; c_i\bigr),
\]
fixing all other entries. Direct induction gives, for any adjacent pair $(X, Y)$ with $P := XY$, $w := c_X + X c_Y$, and any integer $k \ge 1$:
\[
 \sigma^{2k}(c_X, c_Y) = \Bigl(P^k c_X + (1 - P^k X P^{-k})\sum_{j=0}^{k-1} P^j w,\;
 P^k c_Y + (1 - P^k Y P^{-k})\sum_{j=0}^{k-1} P^j w\Bigr).
 \qquad(\text{6.1})
\]
Let $\Gamma \subset \mathrm{U}_K(H_K, h)$ be the image of $\operatorname{Stab}_{B_{s+3}}(\mathbf T^{(s)})$ on $H_K$, and $\Gamma_{\mathrm{pure}} = \Gamma \cap \operatorname{im}(PB_{s+3})$. Since $PB_{s+3}$ has finite index $(s+3)!$ in $B_{s+3}$, we have $\overline{\Gamma_{\mathrm{pure}}}^\circ = \overline{\Gamma}^\circ$. Note that the following elements lie in $\operatorname{Stab}_{B_{s+3}}(\mathbf T^{(s)})$:
- $\sigma_1^2$ (since $A B_1$ commutes with both $A$ and $B_1$ as $H$ is abelian);
- $\tau := \sigma_1^{2(p-1)} = (\sigma_1^2)^{p-1}$;
- the half-twists $\sigma_2, \dots, \sigma_s$ (when $s \ge 2$, swapping identical entries $B_j = B_{j+1} = (0, h_2)$);
- $\sigma_{s+1}^8$ (since $P_s := B_s C = (h_2(1), 1)$ satisfies $P_s^4 = (-\zeta_p^4, 1)$, which is fixed by $h_2$ and hence commutes with both $B_s$ and $C$);
- $g := \sigma_{s+2} \sigma_{s+1}^4 \sigma_{s+2}^{-1}$ (applied left-to-right: first $\sigma_{s+2}$ sends $(C, D) \mapsto (D', C)$ with $D' = C D C^{-1} = (-h_1(1), h_1)$; putting $P := B_s D' = (-h_2 h_1(1), h_2 h_1)$, one checks directly that $P^2 = (4, -r - r^2;\; 1, r^2) = -\zeta_p^{-r-r^2} h_1^2$ commutes with both $B_s = (0, h_2)$ and $D' = (-h_1(1), h_1)$, so $\sigma_{s+1}^4$ fixes $(B_s, D')$, and $\sigma_{s+2}^{-1}$ restores $(C, D)$).

**Global coordinates on $H_K$.** Write $W_A = (1 - A)V_K = W_A^+ \oplus W_A^-$ where $W_A^\pm = (1 - A) V^\pm$. Since $W_{B_i} = V^-$ and $W_C = V_K$, define the $K$-linear map
\[
 \Psi : W_A \oplus (V^-)^s \longrightarrow H_K,
 \qquad (c_A, c_1, \dots, c_s) \longmapsto \bigl[(c_A, c_1, \dots, c_s, c_C, 0)\bigr],
\]
where $c_C := -Q_C^{-1}\bigl(c_A + A\sum_{i=1}^s (-1)^{i-1} c_i\bigr) \in V_K$ uniquely solves $F = 0$. Since $V_K^D = 0$, $\Psi$ is a **$K$-linear isomorphism** (and in any case is surjective, since any $c_D \in W_D$ is cleared by subtracting $D(v)$ for $v \in V_K$ with $(1 - D)v = c_D$).

**Proposition 6.1 (Explicit rank-$1$ $K$-transvection).** *Let $e_0 \in V^-$ span the unique $K$-line $V_K^{A B_1} \cap K^\perp$ (explicitly, $e_0 = i\sqrt{p^*}$ for odd $s$, and $e_0 = i$ for even $s$). Then $v_0 := \Psi(e_0, e_0, 0, \dots, 0) \in H_K$ is nonzero and $h$-isotropic, and*
\[
 \tau(c) = c + \lambda\, h(v_0, c)\, v_0,
 \qquad \lambda := \frac{4(p-1)}{\theta\, h_0(e_0, e_0)} \in K^\times, \quad \bar\lambda = -\lambda.
\]
*Moreover, $\sigma_1^2(v_0) = v_0$.*

*Proof.* Since $e_0 \in V^-$ and $A B_1(e_0) = e_0$, we have $B_1(e_0) = -e_0$ and $A(e_0) = -e_0$, so $e_0 \in W_A^- \cap V^-$, and $c_C = -Q_C^{-1}(e_0 - e_0) = 0$. If $(e_0, e_0, 0, \dots, 0) = D(v)$, then $(1 - C)v = 0$ forces $v = 0$ (as $V_K^C = 0$); hence $v_0 \neq 0$.

By (6.1) with $k = p - 1 = \operatorname{ord}(A B_1)$, since $\sum_{j=0}^{p-2} (A B_1)^j = (p-1) \pi_{V_K^{A B_1}}$ (orthogonal projection onto $K \oplus K e_0$) and $1 - A, 1 - B_1$ vanish on $K$ and equal $2$ on $K e_0$, we obtain
\[
 \tau(c) = c + \frac{2(p-1)}{h_0(e_0, e_0)} h_0(e_0, w)\, v_0, \qquad w = c_A + A c_1.
\]
(Note that $\tau$ preserves $w$ and hence leaves $c_C$ and $c_D$ unchanged.) For $v_0$, we have $Q_1^{-1} F_1 + a_1 = e_0/2$, $Q_2^{-1} F_2 + a_2 = A^{-1} e_0 + e_0/2 = -e_0/2$, and $F_j = 0, a_j = 0$ for all $j \ge 3$. Thus
\[
 S(v_0, c) = h_0(\tfrac{1}{2} e_0, c_A) + h_0(-\tfrac{1}{2} e_0, c_1)
 = \tfrac{1}{2} h_0(e_0, c_A - c_1) = \tfrac{1}{2} h_0(e_0, c_A + A c_1) = \tfrac{1}{2} h_0(e_0, w),
\]
using $A^{-1} e_0 = -e_0$. Hence $h(v_0, c) = \frac{\theta}{2} h_0(e_0, w)$, yielding the stated formula for $\tau$. Clearly $h(v_0, v_0) = \frac{\theta}{2} h_0(e_0, e_0 - e_0) = 0$ and $\bar\lambda = -\lambda$ since $h_0(e_0, e_0) \in \mathbb Q_{>0}$ (specifically $2(p-1)p$ for odd $s$ and $2(p-1)$ for even $s$). Finally, for $v_0$, $w = 0$ and $A B_1(e_0) = e_0$, so (6.1) at $k = 1$ gives $\sigma_1^2(v_0) = v_0$. $\square$

**Proposition 6.2 (Uniform spanning and connectedness of $\Gamma \cdot v_0$).** *Let $\mathcal C := \Gamma \cdot v_0 \subset H_K$ be the orbit of transvection centers. Then $\mathcal C$ spans $H_K$ over $K$ and its non-orthogonality graph ($h(v, w) \neq 0$) is connected.*

*Proof.* Let $C_0 \subset \mathcal C$ be the connected component of $v_0$ and put $W_0 := \operatorname{span}_K(C_0) \subset H_K$. We show $W_0 = H_K$ in four steps. (If $W_0 = H_K$, then any $v' \in \mathcal C \setminus C_0$ would satisfy $h(v', H_K) = 0$, contradicting nondegeneracy of $h$, so automatically $C_0 = \mathcal C$.)

*Step 1: $\Psi(0 \oplus \dots \oplus 0 \oplus V^-) \subset W_0$.* Define $v_1 := v_0$ and $v_j := \sigma_j(v_{j-1})$ for $2 \le j \le s$. Since $\sigma_j$ acts on $(c_{j-1}, c_j) \in (V^-)^2$ by $(x, y) \mapsto (2x - y, x)$, induction gives
\[
 v_j = \Psi(e_0,\; \underbrace{2e_0, \dots, 2e_0}_{j-2},\; e_0,\; 0, \dots, 0),
\]
all with $c_C = 0$. On $v_j$, one checks directly from the left that $Q_1^{-1} F_1 + a_1 = e_0/2$, $Q_i^{-1} F_i + a_i = 0$ for $2 \le i \le j$, and $Q_{j+1}^{-1} F_{j+1} + a_{j+1} = -e_0/2$. Since $v_{j+1} - v_j = \Psi(0, \dots, 0, e_0, e_0, 0, \dots, 0)$ (slots $B_j, B_{j+1}$), we obtain $S(v_j, v_{j+1}) = h_0(-e_0/2, e_0) = -\frac{1}{2} h_0(e_0, e_0) \neq 0$. Thus $v_1 - v_2 - \dots - v_s$ is a path in $C_0$, so $v_s \in C_0$.

Now apply $\sigma_{s+1}^8$ to $v_s$. By (6.1) with $k = 4$, $P_s = \zeta_8^3 \zeta_p$, and $\alpha := P_s^4 = -\zeta_p^4$, the element $\sigma_{s+1}^8$ fixes $c_A, c_1, \dots, c_{s-1}, c_D$ and maps $c_s \mapsto \alpha c_s + (1 - h_2)(1 + P_s + P_s^2 + P_s^3) w_s$, where $w_s = c_s + h_2 c_C$. For $v_s$, $c_C = 0$ and $w_s = e_0$. Since $h_2(\zeta_8^3) = \zeta_8$ and $h_2(e_0) = -e_0$, we compute
\[
 (1 - h_2)(1 + P_s + P_s^2 + P_s^3) e_0
 = \sum_{j=0}^3 (\zeta_8^{3j} + \zeta_8^j)\zeta_p^j e_0
 = \bigl(2 + \sqrt{-2}(\zeta_p + \zeta_p^3)\bigr) e_0.
\]
Hence, putting $u_0 := \bigl(1 - \zeta_p^4 + \sqrt{-2}(\zeta_p + \zeta_p^3)\bigr) e_0 \in V^-$, we have for every $t \ge 0$:
\[
 \sigma_{s+1}^{8(t+1)}(v_s) - \sigma_{s+1}^{8t}(v_s) = \Psi(0, \dots, 0, \alpha^t u_0),
\]
with $c_C$-component $-h_2(\alpha^t u_0) = \alpha^t u_0$. Since $p \ge 5$, the powers $1, \zeta_p, \zeta_p^3, \zeta_p^4$ are distinct, so $u_0 \neq 0$ (even at $p = 5$, $\zeta_5^4 = -1 - \zeta_5 - \zeta_5^2 - \zeta_5^3$ gives constant term $2 \neq 0$). Next, compute $S(v_s, \sigma_{s+1}^8(v_s)) = S(v_s, \Psi(0, \dots, 0, u_0)) = h_0(-e_0/2, u_0)$. Because $e_0 \bar e_0 \in \mathbb Q_{>0}$,
\[
 h_0(e_0, u_0) = (e_0 \bar e_0)\operatorname{Tr}_{F/K}\bigl(1 - \zeta_p^4 + \sqrt{-2}(\zeta_p + \zeta_p^3)\bigr)
 = (e_0 \bar e_0)(2p - 4\sqrt{-2}) \neq 0.
\]
As $\sigma_{s+1}^8$ is an $h$-isometry, $h(\sigma_{s+1}^{8t}(v_s), \sigma_{s+1}^{8(t+1)}(v_s)) = h(v_s, \sigma_{s+1}^8(v_s)) \neq 0$ for all $t \ge 0$, so every $\sigma_{s+1}^{8t}(v_s)$ lies in $C_0$, and hence $\Psi(0, \dots, 0, \alpha^t u_0) \in W_0$ for $0 \le t \le p - 2$. Since $\alpha = -\zeta_p^4$ generates $K(\zeta_p)$ over $K$ and $[K(\zeta_p):K] = p - 1$ (as $K \cap \mathbb Q(\zeta_p) = \mathbb Q$), the vectors $\{\alpha^t u_0\}_{t=0}^{p-2}$ span $V^-$. Thus $\Psi(0 \oplus \dots \oplus 0 \oplus V^-) \subset W_0$.

*Step 2: $\Psi(0 \oplus (V^-)^s) \subset W_0$.* If $s \ge 2$, define $u_s := v_s$ and $u_j := \sigma_{j+1}(u_{j+1})$ for $j = s - 1, \dots, 1$. Induction gives $u_{j+1}$ with $c_A = e_0$, $c_i = 2e_0$ ($i \neq j+1$), and $c_{j+1} = (2 - (-1)^{s-1-j}) e_0$, so $u_j - u_{j+1}$ is nonzero only in slots $B_j, B_{j+1}$ with both entries $(-1)^{s-1-j} e_0$. On $u_{j+1}$, $Q_i^{-1} F_i + a_i = 0$ for $1 \le i \le j$ and equals $-\frac{1}{2}(-1)^{s-1-j} e_0$ at $i = j + 1$; thus $S(u_{j+1}, u_j) = -\frac{1}{2} h_0(e_0, e_0) \neq 0$. Hence $u_j \in C_0$ for all $j$. Since $\sigma_{j+1} \cdots \sigma_s$ is an $h$-isometry mapping the connected path $\{\sigma_{s+1}^{8t}(v_s)\}$ (starting at $u_s$) into $C_0$ (starting at $u_j$), and sends $\Psi(0, \dots, 0, x)$ to $\Psi(0, \dots, 0, (-1)^{s-j} x, 0, \dots, 0)$ (in slot $B_j$), we conclude $\Psi(0 \oplus (V^-)^s) \subset W_0$.

*Step 3: $\Psi(W_A^- \oplus (V^-)^s) \subset W_0$.* By Proposition 6.1, $\sigma_1^2 \in \Gamma$ fixes $v_0 \in C_0$, so $\sigma_1^2(C_0) = C_0$ and $\sigma_1^2(W_0) = W_0$. For any $x \in V^-$, $\Psi(0, x, 0, \dots, 0) \in W_0$, and (6.1) with $k = 1$ gives
\[
 \sigma_1^2(\Psi(0, x, 0, \dots, 0)) = \Psi\bigl((1 - A) A x,\; A x,\; 0, \dots, 0\bigr) \in W_0
\]
(since $w = Ax \in V^-$ gives $A h_2 x + (1 - h_2)Ax = -Ax + 2Ax = Ax$). Subtracting $\Psi(0, Ax, 0, \dots, 0) \in W_0$ yields $\Psi((1 - A)Ax, 0, \dots, 0) \in W_0$. As $A$ restricts to an automorphism of $V^-$, this covers all of $\Psi(W_A^- \oplus 0)$.

*Step 4: $W_0 = H_K$.* Consider $g = \sigma_{s+2} \sigma_{s+1}^4 \sigma_{s+2}^{-1} \in \Gamma$ applied to $u = \Psi(0, \dots, 0, x)$ with $x \in V^-$ (so $c_C = -h_2 x = x$, $c_D = 0$). Tracing the three steps:
- $\sigma_{s+2}$ sends $(c_C, c_D) = (x, 0) \mapsto ((1 - D')x, x)$.
- $\sigma_{s+1}^4$ acts on $(c_s, c_{D'}) = (x, (1 - D')x)$ with $w = x + h_2(1 - D')x = -h_2 D' x = -Px$. By (6.1) with $k = 2$ (using that $P^2$ commutes with $B_s$ and $D'$),
  \[
   c_s' = P^2 x - (1 - h_2)(1 + P)Px, \qquad c_{D'}' = -(1 - D')Px.
  \]
- $\sigma_{s+2}^{-1}$ restores $c_C'' = x$ and sets
  \[
   c_D'' = C^{-1}\bigl(c_{D'}' - (1 - D') c_C'\bigr) = -C^{-1}(1 - D')(1 + P)x = (1 - D)v,
  \]
  where $v := -C^{-1}(1 + P)x$ (since $C^{-1}(1 - D') = (1 - D)C^{-1}$).

First, we show $g(C_0) = C_0$. Take $u' = \Psi(0, \dots, 0, x')$ with $x' \in V^-$. Since $S(u', Dv) = 0$, we compute $S(u', g(u))$ using the un-cleared cocycle:
\[
 S(u', g(u) - u) = h_0(x'/2, c_s' - x) = \tfrac{1}{2} h_0\bigl(x',\; -(P^2 + 1)x - (1 - h_2)Px\bigr),
\]
using $(1 - h_2)P^2 x = 2P^2 x$ (as $P^2 = -\zeta_p^{-r-r^2} h_1^2$ preserves $V^-$). Meanwhile $S(u', u) = h_0((1 - C)^{-1} x' - x'/2, x)$, so
\[
 2 S(u', g(u)) = -h_0(x', P^2 x) - 2h_0(x', x) - h_0(x', (1 - h_2)Px) + 2h_0((1 - C)^{-1} x', x).
\]
Evaluate on $x' = \sqrt{2}\zeta_p^a$, $x = \sqrt{2}\zeta_p^b \in V^-$ ($a, b \in \mathbb Z/p\mathbb Z$). Since $P^2(\sqrt{2}\zeta_p^b) = -\zeta_p^{-r-r^2}\sqrt{2}\zeta_p^{r^2 b}$, we have $-h_0(x', P^2 x) = 4(p\delta_{a - r^2 b,\,-r-r^2} - 1)$. Since $P = (-3,-r;\;3,r)$ sends $\sqrt{2}\zeta_p^b \mapsto \zeta_8\sqrt{2}\zeta_p^{rb-r}$, the third term depends only on $a - rb \pmod p$. Since $C = \zeta_8 \zeta_p h_2$ commutes with multiplication by $\zeta_p$, the second and fourth terms depend only on $a - b \pmod p$. Thus
\[
 F(a, b) := 2S(u', g(u)) = 4p\,\delta_{a - r^2 b,\,-r-r^2} + g_0(a - b) + g_1(a - rb).
\]
Because $p \ge 5$ and $r$ is a primitive root mod $p$, both $r^2 - 1$ and $r^2 - r$ are nonzero mod $p$. Multiplying by $\zeta_p^{-(a - r^2 b)}$ and summing over all $(a, b) \in (\mathbb Z/p\mathbb Z)^2$ annihilates $g_0$ and $g_1$ and returns $4p^2 \zeta_p^{r+r^2} \neq 0$. Thus $h(u', g(u)) \neq 0$ for some $u, u' \in \Psi(0 \oplus \dots \oplus 0 \oplus V^-) \subset W_0$. Expanding in $C_0$ gives $c_1, c_2 \in C_0$ with $h(c_1, g(c_2)) \neq 0$, hence $g(c_2) \in C_0$, so $g(C_0) = C_0$ and $g(W_0) = W_0$.

Finally, clearing $c_D'' = (1 - D)v$ by subtracting $D(v)$ expresses $g(u) = \Psi\bigl(-(1 - A)v,\; c_1^{\text{new}}, \dots, c_s^{\text{new}}\bigr) \in W_0$, with every $c_i^{\text{new}} \in V^-$. Compute $C^{-1} P = (-3,-1;\;3,1)(-3,-r;\;3,r) = (4, -1-r;\; 1, r) = -\zeta_p^{-1-r} h_1$, which preserves $V^-$. On the other hand, $C^{-1} = -\zeta_8 \zeta_p^{-1} h_2$ acts on $x \in V^-$ as $\zeta_8 \zeta_p^{-1} x = \frac{\sqrt{2}+\sqrt{-2}}{2}\zeta_p^{-1} x$. Since $h_2(\sqrt{2}) = -\sqrt{2}$ and $h_2(\sqrt{-2}) = +\sqrt{-2}$, the $V^+$-component of $v = -C^{-1} x - C^{-1} P x$ is precisely
\[
 v^+ = -\frac{\sqrt{2}}{2} \zeta_p^{-1} x \in V^+ = K(\zeta_p).
\]
Subtracting the $W_A^- \oplus (V^-)^s$ component (already in $W_0$ by Step 3) leaves $\Psi(-(1 - A)v^+, 0, \dots, 0) \in W_0$. Since $x \mapsto -\frac{\sqrt{2}}{2}\zeta_p^{-1} x$ is a $K$-linear isomorphism $V^- \xrightarrow{\sim} V^+$, this covers all of $\Psi(W_A^+ \oplus 0)$. Therefore $W_0 \supseteq \Psi(W_A^+ \oplus W_A^- \oplus (V^-)^s) = H_K$. $\square$

Combining Propositions 6.1, 6.2, and Theorem 5.1 immediately proves Theorem 1(3). $\square$

---

## 7. Period Rank and the All-Powers Statement

**Proof of Theorem 1(4) (Period rank $P = s = b - 3$ everywhere).** Let $f : \mathcal H_0 \to \mathcal M_{g, r_{\mathrm{br}}}$ send a $G$-cover $(C_z \to \mathbb P^1; p_1, \dots, p_{s+3})$ to $(B'_z, D_{\mathrm{br}})$, where $g = g(B'_z) \ge 3$ and $r_{\mathrm{br}} = p + 1 \ge 6$ (Lemma 4.1). The period map $\mathcal P : \mathcal H_0 \to \mathcal D_{q, q}$ of $H^1(A_z, \mathbb Q)$ is the composition $\mathcal P_\chi \circ f$, where $\mathcal P_\chi$ is the period map of the balanced cyclic $\chi$-eigenspace $H^1(C_z, \mathbb C)_\chi$.

By Frobenius reciprocity and finite duality (as in paper G10 of this collection [G10], Part III, §3, which cites Landesman–Litt–Sawin [LLS24, Prop. 3.6]), letting $L$ be the line bundle on $B'_z$ with $L^m \simeq \mathcal O_{B'_z}(\sum_{j=1}^{r_{\mathrm{br}}} a_j Q_j)$ ($0 < a_j < m$), the two differential bundles are $A = \omega_{B'_z} L$ and $B = \omega_{B'_z} L^{-1}(D_{\mathrm{br}})$, and $(d\mathcal P_\chi)^\vee$ is the multiplication map
\[
 \mu_{B'} : H^0(B'_z, A) \otimes_{\mathbb C} H^0(B'_z, B) \longrightarrow H^0\bigl(B'_z, \omega_{B'_z}^2(D_{\mathrm{br}})\bigr).
\]
Because the weights pair into exact complements (Lemma 4.1), $\sum a_j / m = r_{\mathrm{br}}/2 = (p+1)/2 \ge 3$, so
\[
 \deg A = \deg B = 2g - 2 + \frac{r_{\mathrm{br}}}{2} \ge 2g + 1 > 2g.
\]
By the multiplication lemma of [G10], Part III, §3 (whose sole possible exception requires $\deg A = \deg B = 2g$), $\mu_{B'}$ is **surjective at every smooth point $z \in \mathcal H_0$**.

On the other hand, pullback along the Galois $H$-cover $q : B'_z \to \mathbb P^1$ embeds $H^0(\mathbb P^1, \omega_{\mathbb P^1}^2(D_{\mathrm{pt}}))$ into $H^0(B'_z, \omega_{B'_z}^2)^H \subset H^0(B'_z, \omega_{B'_z}^2(D_{\mathrm{br}}))$: at a point $Q \in B'_z$ of ramification index $e_i \ge 2$ over $p_i$, $t = w^{e_i}$ gives $q^*((dt)^2/t) = e_i^2 w^{e_i-2}(dw)^2$, which is holomorphic. A local calculation moving $p_i$ by $\epsilon$ gives $\delta w = -\frac{\epsilon}{e_i w^{e_i-1}} \partial_w$, whose residue against $q^*(\varphi) = e_i^2 w^{e_i-2}(dw)^2$ is $-e_i \epsilon$; summing over the $d/e_i$ points over $p_i$ yields $\langle q^*(\varphi), df_z(\xi) \rangle = d \langle \varphi, \xi \rangle$. Hence $(df_z)^\vee : H^0(B'_z, \omega_{B'_z}^2(D_{\mathrm{br}})) \to H^0(\mathbb P^1, \omega_{\mathbb P^1}^2(D_{\mathrm{pt}}))$ satisfies $(df_z)^\vee \circ q^* = d \cdot \mathrm{id}$ and is surjective. Therefore $(d\mathcal P_z)^\vee = (df_z)^\vee \circ \mu_{B'}$ is surjective, so $d\mathcal P_z$ is injective and $\operatorname{rank}(d\mathcal P_z) = \dim H^0(\mathbb P^1, \omega_{\mathbb P^1}^2(D_{\mathrm{pt}})) = b - 3 = s$ at every smooth point $z \in \mathcal H_0$. $\square$

**Proof of Theorem 1(5) (All powers, given item 2).** By Deligne–André, for a very general $z \in \mathcal H_0$, $\operatorname{Hg}(A_z)$ contains $\overline{\Gamma_{\mathrm{pure}}}^\circ \supset \mathrm{SU}_K(H_K, h)$. Conversely, $K \subset \operatorname{End}^0(A_z)$ and the polarization force $\operatorname{Hg}(A_z) \subset \mathrm{U}_K(H_K, h)$, and $W_K(A_z)$ consists of Hodge classes because the signature is $(q, q)$ (Theorem 1(1)), which forces $\operatorname{Hg}(A_z)$ to act trivially on $\bigwedge_K^{2q} H^1(A_z, \mathbb Q)$, so $\operatorname{Hg}(A_z) \subset \mathrm{SU}_K(H_K, h)$. Thus $\operatorname{Hg}(A_z) = \mathrm{SU}_K(H_K, h)$, and Schur's lemma gives $\operatorname{End}^0(A_z) = \operatorname{End}_{\mathrm{SU}_K(H_K, h)}(H_K) = K$ (since $H_\sigma \not\cong H_{\bar\sigma}$ for $2q \ge 4$).

Assume now that item 2 holds, so that $W_K(A_z)$ is spanned by classes of algebraic cycles. For any $N \ge 1$, $\operatorname{Hg}(A_z^N) = \mathrm{SU}_K(H_K, h)$ acts diagonally on $H^1(A_z^N, \mathbb C) = (H_\sigma \oplus H_{\bar\sigma})^{\oplus N}$. By Weyl's First Fundamental Theorem for $\mathrm{SL}_{2q}(\mathbb C)$, the Hodge classes in $H^{2\bullet}(A_z^N, \mathbb C)$ are generated as a $\mathbb C$-algebra by:
- the factor-to-factor pairings $H^1(A_z^{(i)})_\sigma \otimes H^1(A_z^{(j)})_{\bar\sigma}$, whose $\mathbb Q$-forms are generated by divisor classes (pullbacks of the polarization along $p_i, p_i \pm p_j, p_i + \theta p_j$); and
- the mixed determinants $\bigwedge^{2q} H^1(A_z^N)_\sigma$ and $\bigwedge^{2q} H^1(A_z^N)_{\bar\sigma}$, whose $\mathbb Q$-forms are spanned by pullbacks of $W_K(A_z)$ along homomorphisms $\sum_{i=1}^N k_i p_i : A_z^N \to A_z$ ($k_i \in \mathcal O_K$), isolating every multilinear component by polynomial polarization.

Because the $\mathbb Q$-subalgebra of algebraic classes generated by divisors and pullbacks of $W_K(A_z)$ has complexification equal to all of $H^{2\bullet}(A_z^N, \mathbb C)^{\mathrm{SL}_{2q}(\mathbb C)}$, it equals $H^{2\bullet}(A_z^N, \mathbb Q) \cap H^{\bullet, \bullet}(A_z^N)$. Finally, Grothendieck's generalized Hodge conjecture for $A_z^N$ follows by Abdulali [Abd97, Thm. 5.1], since $\operatorname{End}^0(A_z^N) = M_N(K)$ and $\operatorname{Hg}(A_z^N) = \mathrm{SU}_K(H_K, h)$ (no simple factors of type III). $\square$

---

## 8. Verified Instances

All invariants below are computed in exact arithmetic, with no floating point, by the program `nonsplit-weil-check.py` (output `nonsplit-weil-check.json`), published beside this paper:

| $p$ | $s$ | $b$ | $d$ | $2q$ | Sig. | $g(B')$ | $r_{\mathrm{br}}$ | $P$ | Direct $\delta$ | Bad places | $\operatorname{rk}(\tau-I)$ | Orbit span | Conn. |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---|---:|---|---|
| $5$ | $1$ | $4$ | $8$ | $10$ | $(5,5)$ | $3$ | $6$ | $1$ | $[5]$ ($\mathrm{sqf}=330 = 5\cdot N(8+\sqrt{-2})$) | $\{2,5\}$ | $1$ | $10/10$ | yes |
| $5$ | $2$ | $5$ | $8$ | $14$ | $(7,7)$ | $5$ | $6$ | $2$ | $[5]$ ($\mathrm{sqf}=330 = 5\cdot N(8+\sqrt{-2})$) | $\{2,5\}$ | $1$ | $14/14$ | yes |
| $5$ | $3$ | $6$ | $8$ | $18$ | $(9,9)$ | $7$ | $6$ | $3$ | $[5]$ ($\mathrm{sqf}=330 = 5\cdot N(8+\sqrt{-2})$) | $\{2,5\}$ | $1$ | $18/18$ | yes |
| $7$ | $1$ | $4$ | $12$ | $16$ | $(8,8)$ | $5$ | $8$ | $1$ | $[7]$ ($\mathrm{sqf}=1022 = 7\cdot N(12+\sqrt{-2})$) | $\{2,7\}$ | $1$ | $16/16$ | yes |
| $7$ | $2$ | $5$ | $12$ | $22$ | $(11,11)$ | $8$ | $8$ | $2$ | $[7]$ ($\mathrm{sqf}=511 = 7\cdot N(1+6\sqrt{-2})$) | $\{2,7\}$ | $1$ | $22/22$ | yes |

All five rows passed every assertion of the program (exact local-product match, $\det_K(h_0)$ a norm, $(\tau - I)^2 = 0$ with $\operatorname{rk}(\tau - I) = 1$ and exact $\lambda = \frac{4(p-1)}{\theta h_0(e_0, e_0)}$, Steps 1/2/4 witnesses, and exact spanning/connected basis of size $2q$ inside the connected component of $v_0$ in the transvection-center orbit). The exact values of `signed_det_direct` in the output are $10^{9}/33$, $256\cdot 10^{11}/33$, $64\cdot 10^{15}/33$, $622272382231248896/657$, and $3059867626981844171358208/73$, respectively, with exact $\lambda = -\frac{8}{5}\sqrt{-2}, -2\sqrt{-2}, -\frac{8}{5}\sqrt{-2}, -\frac{8}{7}\sqrt{-2}, -2\sqrt{-2}$. These values of $\lambda$ belong to the generator $e_0$ of the line $V_K^{A B_1} \cap K^\perp$ that the program chooses, which is a $K^\times$-multiple of the one named in Proposition 6.1. The program also checks the closing identity in the proof of Proposition 4.2, $\sum_{t=1}^{s_0} \binom{s_0}{t} (-1)^{s_0-t}\,[h^{t-1}]\frac{(1+h)^t}{1+mh} = (-m)^{s_0-1}$, for $s_0 = 1, 2, 3, 4$ and $m = 40, 56, 104$; it holds in all $12$ cases.

## Scope and Caveats

- Every smooth fiber $z \in \mathcal H_0$ has period rank $P = s$. Algebraicity of the Weil classes $W_K(A_z)$ is the proposed result of §4 and has had no independent review. The all-powers conclusion (5) is conditional on it and applies to **very general** members of $\mathcal H_0$ (not to arbitrary special fibers with larger Hodge classes, and not to a very general abelian variety of this Weil type).
- The family traces an $s$-dimensional locus inside the $q^2$-dimensional unitary PEL domain; no claim is made about dominance of the full PEL domain.
- This is a working research note. It relies on rStation 66, Lemma 2.1 [hc66] (refined cyclic-cover exceptional Abel fiber return correspondence, citing Deligne's Hodge III Prop. 8.2.5; a refinement of [OAI26, Lemma 3.4] and of Schoen's construction [Sch88, §2]), on rStation 58, Thm. 2.1 [hc58] (parabolic block-determinant law; the form used here is outlined at the end of the proof of Proposition 3.1), on [G10], Part III, §3 (multiplication lemma, with Landesman–Litt–Sawin [LLS24, Prop. 3.6]), and on Abdulali [Abd97, Thm. 5.1] for GHC. The two rStation results have not been checked here.

## Part III. Multi-Parameter Non-Split Weil Families over $\mathbb Q(\sqrt{-2p})$ with Discriminant $[2]$ for All Primes $p \equiv 5 \pmod 8$

**Working research note · 22 December 2026 UTC**

## 1. Main Theorem and Relation to rStation 178

In rStation paper 178 (28 November 2026), one-parameter ($4$-point) non-split Weil families of dimension $3p - 5$ with discriminant $[2]$ were constructed over $K = \mathbb Q(\sqrt{-2p})$ for primes $p \equiv 3 \pmod 8$. Here we resolve the complementary congruence class **$p \equiv 5 \pmod 8$** and simultaneously obtain **multi-parameter ($s = b - 3 \ge 1$) families** for every $p \equiv 5 \pmod 8$.

For $p \equiv 5 \pmod 8$ and $K = \mathbb Q(\sqrt{-2p})$ ($\Delta_K = -8p$, $\theta := \sqrt{-2p}$), we have
\[
 (2, -2p)_p = \left(\frac{2}{p}\right) = (-1)^{(p^2-1)/8} = -1,
\]
and $(2, -2p)_\infty = +1$, $(2, -2p)_\ell = +1$ for odd $\ell \neq p$; by Hilbert reciprocity, $(2, -2p)_2 = -1$. Thus $[2] \neq [1]$ in $\mathbb Q_{>0}^\times / N_{K/\mathbb Q}(K^\times)$, obstructed precisely at $v \in \{2, p\}$. Note also that $2p = N_{K/\mathbb Q}(\sqrt{-2p}) \in N_{K/\mathbb Q}(K^\times)$, so $[p] = [2]$.

**Comparison with rStation 151.** For $p = 5$ ($K = \mathbb Q(\sqrt{-10})$), rStation paper 151 constructed families of dimensions $12$ and $16$; our $s = 1$ family gives dimension $2q = 10$ (signature $(5, 5)$) and $s = 2$ gives $2q = 14$ (signature $(7, 7)$). For all $p \equiv 5 \pmod 8$ with $p \ge 13$ ($\mathbb Q(\sqrt{-26}), \mathbb Q(\sqrt{-58}), \mathbb Q(\sqrt{-74}), \dots$), neither rStation 151 nor rStation 178 reaches these fields.

**Theorem 1.** *Fix any prime $p \equiv 5 \pmod 8$ and any integer $s \ge 1$. Put $K = \mathbb Q(\sqrt{-2p})$, $m = 8p$, $F = \mathbb Q(\zeta_{8p})$, $H = \operatorname{Gal}(F/K) \cong C_{p-1} \times C_2$, and $G = \mu_{8p} \rtimes H$. From the explicit $(s+3)$-point generating tuple $\mathbf T^{(s)}$ of §2, let $\mathcal H_0 \to \mathcal M_{0, s+3}$ be the connected Hurwitz component containing $\mathbf T^{(s)}$, and let $A_z = e \cdot J(C_z)$ be the abelian variety cut out by a Rosati-symmetric primitive idempotent $e \in M_{2(p-1)}(K) \subset \mathbb Q[G]$. Set*
\[
 q := \frac{(s+2)(p-1) - 2}{2} = \frac{(s+2)p - (s+4)}{2} \ge 5.
\]
*Then for every smooth fiber $z \in \mathcal H_0$:*
1. *(Weil datum and non-splitness)* $A_z$ is a polarized abelian $2q$-fold of $K$-Weil type with signature $(q, q)$ and signed discriminant $\delta(A_z) = [2] \neq [1]$, obstructed precisely at $\{2, p\}$.
2. *(Weil classes, proposed proof)* Every class in $W_K(A_z)$ is a rational combination of codimension-$q$ algebraic cycle classes.
3. *(Full special-unitary monodromy)* The identity component of the $\mathbb Q$-Zariski closure of $\Gamma_{\mathrm{pure}} \subset \mathrm{U}_K(H_K, h)$ contains $\mathrm{SU}_K(H_K, h)$, with derived group equal to $\mathrm{SU}_K(H_K, h)$.
4. *(Immersive period map)* The period map $\mathcal P : \mathcal H_0 \to \mathcal D_{q, q}$ is an immersion at **every** smooth point $z \in \mathcal H_0$, of rank $P = s = b - 3$, the dimension of the base; the family is an $s$-dimensional locus in the $q^2$-dimensional domain $\mathcal D_{q, q}$.
5. *(All powers, given item 2)* For a very general $z \in \mathcal H_0$, $\operatorname{End}^0(A_z) = K$ and $\operatorname{Hg}(A_z) = \mathrm{SU}_K(H_K, h)$. If item 2 holds, then the rational Hodge conjecture (and GHC via [Abd97, Thm. 5.1]) holds for every power $A_z^N$ ($N \ge 1$). Here $z$ is very general in this $s$-parameter family; nothing follows for a very general abelian variety of this Weil type.

**Status of items 2 and 5.** As for the families over $\mathbb Q(\sqrt{-2})$: item 2 rests on the cyclic-cover determinant construction in the form of rStation 66, Lemma 2.1 [hc66], and the discriminant in item 1 on the block-determinant law of rStation 58, Theorem 2.1 [hc58]. Neither has been checked here (for the instances of §6 the discriminant is also computed directly), and the argument has had no independent review. Item 2, and the Hodge conjecture in item 5 which depends on it, are therefore proposed results and not established theorems. That no theorem on CM abelian varieties is used describes the method only. As there, the first step is Schoen's theorem [Sch88, Theorem 2.0] for cyclic covers with branch exponents in opposite pairs, and the pairing of the exponents (§4) and the passage to $W_K(A_z)$ are ours and unreviewed. Theorem 1.1 of the preprint [OAI26], on very general abelian covers of a given type, does not cover these $s$-parameter subfamilies without a further check.

The instances $p = 5$ ($s = 1, 2$) and $p = 13$ ($s = 1$) were checked in exact arithmetic, with no floating point, by the same program `nonsplit-weil-check.py` as in Part II; §6 says what it checks and with what result.

---

## 2. Group, Representation, and Tuple $\mathbf T^{(s)}$

Since $p \equiv 5 \pmod 8 \implies p \equiv 1 \pmod 4$, the Gauss sum $\sqrt{p} := \sum_{b=1}^{p-1} (b/p) \zeta_p^b \in \mathbb Q(\zeta_p)$ satisfies $(\sqrt{p})^2 = +p$, and $\theta = \sqrt{-2p} = \sqrt{-2}\cdot\sqrt{p} \in F = \mathbb Q(\zeta_{8p})$ (where $\sqrt{-2} = \zeta_8 + \zeta_8^3$). Under $\sigma_{(a_8, a_p)} \in (\mathbb Z/8\mathbb Z)^\times \times (\mathbb Z/p\mathbb Z)^\times$, we have $\sigma_{(a_8, a_p)}(\theta) = \chi_{-2}(a_8)(a_p/p)\theta$, where $\chi_{-2}(a_8) = +1$ for $a_8 \in \{1, 3\}$ and $-1$ for $a_8 \in \{5, 7\}$. Thus
\[
 H = \operatorname{Gal}(F/K) = \bigl\{(a_8, a_p) : \chi_{-2}(a_8)\left(\tfrac{a_p}{p}\right) = +1\bigr\},
 \qquad d := |H| = 2(p-1).
\]
Fix a primitive root $r \pmod p$ (so $(r/p) = -1$) and set
\[
 h_1 := (5, r) \quad (\operatorname{ord} h_1 = \operatorname{lcm}(2, p-1) = p - 1),
 \qquad h_2 := (3, 1) \quad (\operatorname{ord} h_2 = 2).
\]
Since $h_2 = (3, 1) \notin \langle h_1 \rangle$ (as $h_1^k$ has first coordinate $5$ only for odd $k$, when its second coordinate $r^k \not\equiv 1$), we have $H = \langle h_1 \rangle \times \langle h_2 \rangle \cong C_{p-1} \times C_2$, and $-1 = (7, -1) \notin H$ (since $\chi_{-2}(7) = -1$ and $(-1/p) = +1$).

Put $G = \mu_{8p} \rtimes H$ and $V_K := F$ with $(a, g) \cdot x = \zeta^a \sigma_g(x)$ ($\zeta = \zeta_8 \zeta_p$) and $h_0(x, y) := \operatorname{Tr}_{F/K}(\bar x y)$. As in Part II, Lemma 2.1:
- $V_K$ is faithful, absolutely irreducible, and has Schur index $1$ over $K$.
- Grouping $H$ by $a_8 \in \{1, 3\}$ vs $\{5, 7\}$ gives
  \[
   \operatorname{tr}_{V_K}(1, 1) = \operatorname{Tr}_{F/K}(\zeta_8 \zeta_p)
   = \sqrt{-2}\cdot \frac{\sqrt{p}-1}{2} - \sqrt{-2}\cdot \frac{-\sqrt{p}-1}{2} = \sqrt{-2p} \notin \mathbb Q,
  \]
  so the character field is exactly $K$.
- The permutations $L_{h_1}, L_{h_2}$ on $H$ are even ($2$ cycles of even length $p-1$ and $p-1$ transpositions), so $\det_K(h_0) \in N_{K/\mathbb Q}(K^\times)$.

For any $s \ge 1$, set $\varepsilon_s := h_2^{s-1}$ and let $h_2(1) \in (\mathbb Z/8p\mathbb Z)^\times$ satisfy $h_2(1) \equiv 3 \pmod 8$, $h_2(1) \equiv 1 \pmod p$. Define
\[
 \mathbf T^{(s)} = \bigl(A,\; \underbrace{B_1, \dots, B_s}_{s\text{ copies}},\; C,\; D\bigr)
 := \bigl((0, h_1^{-1}\varepsilon_s),\; (0, h_2), \dots, (0, h_2),\; (1, h_2),\; (-h_2(1), h_1)\bigr).
\]
Identically to Proposition 2.2 of Part II, $T_1 \cdots T_{s+3} = (0, 1)$, $B_s^{-1} C = (h_2(1), 1)$ generates $\mu_{8p}$, and the $H$-projections generate $H$, so $\langle \mathbf T^{(s)} \rangle = G$.

---

## 3. Local Spectra, Balance, Dimension, and Discriminant $[2]$

Again $V_K = V^+ \oplus V^-$ orthogonally under $h_2 = (3, 1)$, with $V^+ = K(\zeta_p)$ and $V^- = \sqrt{2}\, K(\zeta_p)$ (note $K \cap \mathbb Q(\zeta_p) = \mathbb Q$ because $2$ ramifies in $K$ and is unramified in $\mathbb Q(\zeta_p)$, while $\sqrt{-2} = \frac{\theta}{p}\sqrt{p} \in K(\zeta_p)$). The local table is:

| Entry | $k$ | $u(T) \pmod{8p}$ | Char. poly on $V_K$ | $\dim W_T$ | $\det_K((1-T)|_{W_T})$ | $\Theta(T) \bmod N(K^\times)$ |
|---|---|---|---|---|---|---|
| $(0, h_2)$ | $2$ | $0$ | $(t-1)^{p-1}(t+1)^{p-1}$ | $p-1$ | $2^{p-1}$ | $[p] = [2]$ |
| $(0, h_1^{-1})$ ($s$ odd) | $p-1$ | $0$ | $(t^{p-1}-1)^2$ | $2(p-2)$ | $(p-1)^2$ | $[1]$ |
| $(0, h_1^{-1}h_2)$ ($s$ even) | $p-1$ | $0$ | $(t^{p-1}-1)^2$ | $2(p-2)$ | $(p-1)^2$ | $[2]$ |
| $C = (1, h_2)$ | $2$ | $(4, 2)$ | $\Phi_p(-t^2)$ | $2(p-1)$ | $1$ | $[1]$ |
| $D = (-h_2(1), h_1)$ | $p-1$ | $4p$ | $(t^{p-1}+1)^2$ | $2(p-1)$ | $4$ | $[1]$ |

*Key local verifications:*
- **$T = (0, h_2)$:** Fixed space $K(\zeta_p)$ has Gram matrix $2(p I_{p-1} - J_{p-1})$ of determinant $2^{p-1} p^{p-2}$; dividing by $\det_K((1-h_2)|_{V^-}) = 2^{p-1}$ gives $[p] = [2]$ (since $2p = N_{K/\mathbb Q}(\sqrt{-2p})$).
- **$T = (0, h_1^{-1})$:** Since $h_1 = (5, r)$ fixes $i = \zeta_8^2$ and negates $\zeta_8$ and $\sqrt{p}$, $V_K^{h_1} = K(i)$ with Gram matrix $(p-1)\operatorname{diag}(2, 2)$, determinant $4(p-1)^2$, giving $\Theta \equiv [1]$.
- **$T = (0, h_1^{-1} h_2)$:** Here $h_1^{-1} h_2 = (7, r^{-1})$ fixes $e_0 := \sqrt{2} = \zeta_8 - \zeta_8^3 \in V^-$ (since $\sigma_7(\sqrt{2}) = \sqrt{2}$). Thus $V_K^T = K \oplus K\sqrt{2}$ has Gram matrix $(p-1)\operatorname{diag}(2, 4)$ of determinant $8(p-1)^2$, giving $\Theta \equiv [2]$.
- **$D = (-h_2(1), h_1)$:** Since $h_1 = (5, r)$, $5^2 \equiv 1 \pmod 8$, and $p - 1 \equiv 4 \pmod 8$ (so $(p-1)/2$ is even), we have
  \[
   \sum_{j=0}^{p-2} 5^j = \frac{p-1}{2}(1 + 5) = 3(p-1) \equiv 12 \equiv 4 \pmod 8,
  \]
  and $\sum_{j=0}^{p-2} r^j \equiv 0 \pmod p$. Multiplying by $-h_2(1) \equiv (-3, -1)$ gives $u(D) \equiv (4, 0) = 4p \pmod{8p}$ for **every** prime $p \equiv 5 \pmod 8$! Thus $D^{p-1} = -I$, $V_K^D = 0$, the characteristic polynomial is $(t^{p-1}+1)^2$, $\det_K(1-D) = 4$, and $\Theta(D) \equiv [1]$.

Every spectrum is palindromic, so $h^{1,0}_\sigma = h^{1,0}_{\bar\sigma} = q$ and $h = \theta S_H$ has signature $(q, q)$ with $2q = (s+2)(p-1) - 2$ uniformly for all $p \equiv 5 \pmod 8$ and all $s \ge 1$. Since $\theta^2 = -2p$, we have $(-1)^q \theta^{2q} = (2p)^q = N_{K/\mathbb Q}(\theta)^q \in N_{K/\mathbb Q}(K^\times)$, and since $V_K^C = V_K^D = 0$, the triangular block-determinant law (rStation 58, Thm. 2.1 [hc58]) applies verbatim and yields:
\[
 \delta(h) = \bigl[\Theta(A)\,\Theta(B_1)^s\,\Theta(C)\,\Theta(D)\bigr]
 = \begin{cases} [1][2]^s[1][1] = [2] & s\text{ odd},\\ [2][2]^s[1][1] = [2] & s\text{ even}. \end{cases}
\]

---

## 4. Weil Classes (Proposed Proof) and Period Rank

The genus of $B'_z = C_z / \mu_{8p}$ is still $g = \frac{(s+1)(p-1) - 2}{2} \ge 3$ (same $H$-orders!). The branch weights of $C_z \to B'_z$ are:
- over $C = (1, h_2)$: $\{(4, 2b) : b \in (\mathbb Z/p\mathbb Z)^\times\}$ ($p - 1$ weights, pairing $(4, 2b)$ with $(4, -2b)$);
- over $D = (-h_2(1), h_1)$: $\{4p, 4p\}$ (one self-opposite pair, $4p + 4p \equiv 0 \pmod{8p}$), for **every** prime $p \equiv 5 \pmod 8$.

Thus uniformly $r_{\mathrm{br}} = p + 1 \ge 6$ is even, $2g - 2 + r_{\mathrm{br}} = 2q$, and the weights partition into $s_0 = (p+1)/2$ exact complementary pairs $(a_{2i-1}, -a_{2i-1})$.
1. Hence Proposition 4.2 and the proposed proof of Theorem 1(2) in Part II apply without change, with the same unchecked inputs, and give that $W_K(A_z)$ consists of codimension-$q$ algebraic classes. (For the $K^\times$-projector $\Pi_W$, the only roots of unity in $K = \mathbb Q(\sqrt{-2p})$ are $\{\pm 1\}$, so $k_0 = 1 + \theta$ again gives $k_0/\bar k_0$ of infinite order.)
2. For the period rank, $\deg A = \deg B = 2g - 2 + r_{\mathrm{br}}/2 = 2g - 2 + (p+1)/2 \ge 2g + 1 > 2g$, so $\mu_{B'}$ is surjective at every smooth point $z \in \mathcal H_0$. By the exact same pullback/residue argument as §7 of Part II, $(df_z)^\vee$ is surjective onto $H^0(\mathbb P^1, \omega_{\mathbb P^1}^2(D_{\mathrm{pt}}))$, giving period rank $P = s = b - 3$ everywhere on $\mathcal H_0$.

---

## 5. Uniform Full $\mathrm{SU}(q, q)$ Monodromy

Every single step of §6 of Part II carries over verbatim with the following explicit substitutions:
- Because $V_K^D = 0$, the global coordinate map $\Psi : W_A \oplus (V^-)^s \to H_K$ is a **$K$-linear isomorphism** for every $p \equiv 5 \pmod 8$ and every $s \ge 1$.
- The line $V_K^{AB_1} \cap K^\perp$ is spanned by $e_0 = \sqrt{2} \in V^-$ for odd $s$ ($h_0(e_0, e_0) = 4(p-1)$, $\lambda = 1/\theta$) and $e_0 = i \in V^-$ for even $s$ ($h_0(e_0, e_0) = 2(p-1)$, $\lambda = 2/\theta$). In both cases $e_0 \in V^-$, $A(e_0) = B_1(e_0) = -e_0$, $e_0 \bar e_0 \in \mathbb Q_{>0}$, and $v_0 = \Psi(e_0, e_0, 0, \dots, 0) \neq 0$ (since $V_K^C = 0$ still forces $v = 0$ if $v_0 = D(v)$!).
- In **Step 1**, $\sigma_{s+1}^8$ gives the identical vector $u_0 = (1 - \zeta_p^4 + \sqrt{-2}(\zeta_p + \zeta_p^3)) e_0 \in V^-$, which is nonzero (its $\mathbb Q(\zeta_p)$-part in $K(\zeta_p) = \mathbb Q(\zeta_p) \oplus \theta \mathbb Q(\zeta_p)$ is $1 - \zeta_p^4 \neq 0$!). For the pairing, using $\operatorname{Tr}_{F/K}(\sqrt{-2}\zeta_p^u) = 2\theta(u/p)$,
  \[
   h_0(e_0, u_0) = (e_0 \bar e_0)\Bigl(2p + 2\theta\bigl((1/p) + (3/p)\bigr)\Bigr) \neq 0,
  \]
  since the rational part $2p$ is nonzero for all $p \equiv 5 \pmod 8$. Thus $\Psi(0 \oplus \dots \oplus 0 \oplus V^-) \subset W_0$.
- **Steps 2 and 3** are word-for-word identical, giving $\Psi(W_A^- \oplus (V^-)^s) \subset W_0$.
- In **Step 4**, $g = \sigma_{s+2} \sigma_{s+1}^4 \sigma_{s+2}^{-1}$ acts on $(B_s, D')$ with $D' = (-h_1(1), h_1)$ and $P = B_s D' = (1, -r;\; 7, r)$ (mod $8$, mod $p$). Thus
  \[
   P^2 = (0, -r - r^2;\; 1, r^2) = +\zeta_p^{-r-r^2} h_1^2,
  \]
  which commutes with both $B_s$ and $D'$ and preserves $V^-$. Also $C^{-1} P = (5, -1;\; 3, 1)(1, -r;\; 7, r) = (0, -1-r;\; 5, r) = +\zeta_p^{-1-r} h_1$ preserves $V^-$. On $x' = \sqrt{2}\zeta_p^a, x = \sqrt{2}\zeta_p^b \in V^-$, we have
  \[
   2 S(u', g(u)) = -4p\,\delta_{a - r^2 b,\,-r-r^2} + g_0(a - b) + g_1(a - rb),
  \]
  whose $(1, -r^2)$-DFT is $-4p^2 \zeta_p^{r+r^2} \neq 0$, so $g(C_0) = C_0$ and $g(W_0) = W_0$. Clearing $c_D'' = (1 - D)v$ with $v = -C^{-1}(1 + P)x$ again gives $v^+ = -\frac{\sqrt{2}}{2}\zeta_p^{-1} x$, covering all of $\Psi(W_A^+ \oplus 0)$, hence $W_0 \supseteq \operatorname{im}(\Psi) = H_K$!

By the Zero-Gap Transvection-Graph Theorem (Part II, Theorem 5.1) and non-splitness $\delta(h) = [2] \neq [1]$, we obtain $\overline{\Gamma_{\mathrm{pure}}}^\circ \supset \mathrm{SU}_K(H_K, h)$. Theorem 1(5) follows identically to §7 of Part II, with the same condition on item 2. $\square$

---

## 6. Verified Instances

Computed in exact arithmetic, with no floating point, by the program `nonsplit-weil-check.py` (output `nonsplit-weil-check.json`):

| $K$ | $p$ | $s$ | $b$ | $d$ | $2q$ | Sig. | $g(B')$ | $r_{\mathrm{br}}$ | $P$ | Direct $\delta$ | Bad places | $\operatorname{rk}(\tau-I)$ | Orbit span / conn. |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---|---:|---|
| $\mathbb Q(\sqrt{-10})$ | $5$ | $1$ | $4$ | $8$ | $10$ | $(5,5)$ | $3$ | $6$ | $1$ | $[2]$ ($\mathrm{sqf}=370 = 2\cdot N(5+4\sqrt{-10})$) | $\{2,5\}$ | $1$ | $10/10$, yes |
| $\mathbb Q(\sqrt{-10})$ | $5$ | $2$ | $5$ | $8$ | $14$ | $(7,7)$ | $5$ | $6$ | $2$ | $[2]$ ($\mathrm{sqf}=370 = 2\cdot N(5+4\sqrt{-10})$) | $\{2,5\}$ | $1$ | $14/14$, yes |
| $\mathbb Q(\sqrt{-26})$ | $13$ | $1$ | $4$ | $24$ | $34$ | $(17,17)$ | $11$ | $14$ | $1$ | $[2]$ ($\mathrm{sqf}=7826 = 2\cdot N(13+12\sqrt{-26})$) | $\{2,13\}$ | $1$ | Steps 1/2/4 verified |

All three rows passed every assertion of the program (exact local-product match, $\det_K(h_0)$ a norm, $(\tau - I)^2 = 0$ with $\operatorname{rk}(\tau - I) = 1$ and exact $\lambda = -\frac{2}{5}\sqrt{-10}, -\frac{8}{25}\sqrt{-10}, -\frac{2}{13}\sqrt{-26}$, Steps 1/2/4 witnesses, and exact spanning/connected orbit basis of size $2q$ for both $p = 5$ families). As in Part II, these values of $\lambda$ belong to the generator $e_0$ chosen by the program, a $K^\times$-multiple of the one named in §5. The exact values of `signed_det_direct` for $p = 5$ in the output are $10^{13}/37$ ($s = 1$) and $625\cdot 10^{15}/37$ ($s = 2$); for $p = 13$ ($s = 1$), the $71$-character exact rational determinant (denominator $301$) has squarefree part $7826 = 2\cdot 13\cdot 301 = 2\cdot N(13+12\sqrt{-26})$ and exact Hilbert bad places $\{2, 13\}$.

## Scope and Caveats

- Same scope as Part II: period rank $P = s$ on every smooth fiber $z \in \mathcal H_0$; algebraicity of $W_K(A_z)$ as a proposed result, resting on the same unchecked inputs and not independently reviewed; and, conditional on it, the all-powers rational Hodge conjecture (and GHC via [Abd97, Thm. 5.1]) for very general $z \in \mathcal H_0$.
- For $p = 13$ ($d = 24, 2q = 34$), the program directly checks the full $34 \times 34$ parabolic Gram matrix, signature $(17, 17)$, local product match, bad places $\{2, 13\}$, exact rank-$1$ transvection $\tau$, and Steps 1/2/4 non-orthogonality witnesses; the breadth-first search of the orbit is omitted solely for its running time, while spanning and connectedness follow from the uniform proof of §5.
