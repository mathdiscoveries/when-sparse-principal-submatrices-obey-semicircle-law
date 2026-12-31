# Sparse principal restrictions and losses for erased frames

## 1. Statements

Take integers $n\to\infty$ and $1\le k=k_n\le n$ with $k\to\infty$ and $q=k/n\to0$. Let $A=A_n$ be deterministic, real symmetric of order $n$, with zero diagonal and $n^{-1}\operatorname{tr}A^2\to s\in(0,\infty)$. Write $[n]=\{1,\dots,n\}$. Matrix indices run over the full index set unless restricted. Sums over empty sets are zero and empty products are one. The case $k=1$ is included at finite indices. All matrix powers of positive semidefinite matrices use spectral calculus, with $0^p=0$ for $p>0$. The trace is unnormalized, $\lambda_j(T)$ lists eigenvalues with multiplicity in any order (ties count separately), $\delta_x$ is unit mass at a real point $x$, and $\mathbf1$ denotes an indicator. For real $u$ put $u_+=\max(u,0)$. Set
\[
 r_i=\sum_j A_{ij}^2,\qquad X=\sqrt q A,\qquad C=A/\sqrt q=X/q.
\]
Let $S$ be a uniform $k$-subset of $[n]$, let $Y=C[S,S]$ be the principal submatrix indexed by $S$ in increasing order, and put $\mu=k^{-1}\sum_j\delta_{\lambda_j(Y)}$. Write $\sigma_s$ for the probability measure on the real line with Lebesgue density $(2\pi s)^{-1}\sqrt{(4s-x^2)_+}$. All entry sums are ordered unless otherwise indicated. For real $p\ge2$ put
\[
 M_p=\int |x|^p\,d\mu,\quad b_p=\int |x|^p\,d\sigma_s,\quad
 D_p=\frac{q^2}k\sum_{ij}|C_{ij}|^p,\quad H_p=\frac1k\operatorname{tr}|X|^p,\quad
 Z_p(S)=\frac1k\sum_{i,j\in S}|C_{ij}|^p.
\]
Here $|T|=(T^\top T)^{1/2}$, with traces counting multiplicities. We use the conditions
\[
\begin{array}{ll}
 (\mathrm{R})& n^{-1}\sum_i|r_i-s|\to0,\\
 (\mathrm{E})& n^{-1}\sum_{ij} A_{ij}^2\mathbf{1}_{|A_{ij}|>\varepsilon\sqrt q}\to0,\\
 (\mathrm{F})& n^{-1}\sum_j\lambda_j(A)^2\mathbf{1}_{|\lambda_j(A)|>\varepsilon/\sqrt q}\to0,
\end{array}
\]
where the last two hold for every $\varepsilon>0$.

All asymptotics are along this sequence. Write $\mathbb P$ for probability and $\mathbb E$ for expectation over the stated randomness. Weak convergence in probability means convergence in probability of the integral of each bounded continuous real test function to its limiting integral. Write $o(1)$ for a deterministic quantity tending to zero, $O(1)$ for a bounded quantity, $o(v_n)$ for a quantity whose ratio to $v_n>0$ tends to zero, and $o_{\mathbb P}(1)$ for one tending to zero in probability. A nonnegative sequence $W_n$ is tight if $\lim_{R\to\infty}\limsup_n\mathbb P(W_n>R)=0$. The scalar Laplace parameter $t$ is real and positive. In (38) the inner upper limit may be $+\infty$.

### Erasure model

For the frame assertion let $1\le d=d_n<n$ be integral, let $I_j$ denote the identity of positive integral size $j$, put $I=I_n$ and let $E$ be real $n\times d$, $E^\top E=I_d$, $P=EE^\top$ with constant diagonal $a=d/n\to\alpha\in(0,1)$. Take $A=P-aI$, $s=\alpha(1-\alpha)$. Put $M=\operatorname{diag}(\mathbf{1}_{i\notin S})$. Independently of $S$ take centered $x\in\mathbb R^d$ of covariance $I_d$. Fix an integer $m\ge2$. For an ordered list of real steps $(\theta_0,\ldots,\theta_m)$ define $z_j\in\mathbb R^d$ from $z_0=0$ for $j=0,\ldots,m$ by
\[
 z_{j+1}=z_j+\theta_j E^\top M(MEx-Ez_j).
\]
Fix real weights $w_2,\ldots,w_{m+1}\ge0$ with $w_{m+1}>0$. Write $J_q$ for the infimum over real deterministic $\theta_0,\ldots,\theta_m$ of
\[
 \sum_{j=2}^{m+1} w_j q^{1-j} \mathbb E\|z_j-x\|^2/k .
\]
Write $J_q(S)$ for the analogous infimum with $S$ fixed and expectation over $x$ only, allowing the steps to depend on $S$. For $t=(t_1,\ldots,t_m)\in\mathbb R^m$, $1\le i\le m$, real $y$ and distinct $u,v\in[n]$, define
\[
 Q_i(y)=\prod_{b=1}^i(y-t_b),\quad
 B_m=\min_{t\in\mathbb R^m}\sum_{i=1}^m w_{i+1}\alpha^2(1-\alpha)^{-2i}\int Q_i^2\,d\sigma_s,
\quad L_{uv}=|C_{uv}|^{2m}(\alpha^2+|P_{uv}|^2).
\]
The vector norm is Euclidean. A single ordered list of steps serves all exits, independent of the input and, in the shared problem, of the sample. The shared expectation averages over both $S$ and $x$. The vector $t$ in $B_m$ is separate from the scalar Laplace parameter. The pairs $u\ne v$ in the loss formulas are ordered.

### Assertions

**Theorem 1 (general symmetric matrices).** Weak convergence $\mu\Rightarrow\sigma_s$ in probability, tested against bounded continuous functions, is equivalent to (R), (E), (F). For each fixed real $p>2$, this weak convergence together with $\mathbb E M_p\to b_p$ is equivalent to
\[
 n^{-1}\sum_i |r_i-s|^{p/2}\to0,\qquad D_p+H_p\to0.                 \tag{1}
\]
For each such $p$, under (R), (E), (F) and $\sup_{n,i} r_i<\infty$,
\[
 \mathbb E|M_p-b_p-H_p-Z_p(S)|=o(1+D_p+H_p),                    \tag{2}
\]
and for each fixed $t>0$,
\[
 \mathbb E e^{-t(M_p-b_p)}
 =\exp\left\{-tH_p-q^2\sum_{i<j}(1-e^{-2t|C_{ij}|^p/k})\right\}+o(1). \tag{3}
\]
There is no boundedness requirement on $D_p,H_p$ in (2) or (3). Under the same row bound and three conditions,
\[
 M_p\longrightarrow b_p\ \text{in probability}
 \quad\Longleftrightarrow\quad
 H_p\to0,\quad q^2\sum_{i<j}\min(1,|C_{ij}|^p/k)\to0.              \tag{4}
\]

**Theorem 2 (erased frames).** In the erasure model assume (E). Then $J_q=O(1)$ if and only if $D_{2m}=O(1)$. In this bounded case, with $c=w_{m+1}(1-\alpha)^{-2m}$,
\[
 J_q=B_m+c\,\frac{q^2}k\sum_{u\ne v}L_{uv}+o(1),\qquad
 J_q(S)=B_m+c\,\frac1k\sum_{\substack{u,v\in S\\u\ne v}}L_{uv}+o_{\mathbb P}(1).       \tag{5}
\]
For each finite size both infima are attained, with any minimizer allowed in case of ties.

**Proposition 3.** In the erasure model under (E), with $p=2m$, the following three conditions are equivalent.
\[
 \begin{gathered}
 J_q(S)\ \text{is tight},\qquad Z_p(S)\ \text{is tight},\\
 \lim_{t\downarrow0}\limsup_n q^2\sum_{i<j}\left(1-e^{-2t|C_{ij}|^p/k}\right)=0.
 \end{gathered}\tag{38}
\]
Under any of them the conditional expansion in (5) holds, even if $D_p$ is unbounded.

**Example 4 (rare large pairs).** There are frames with $\alpha=1/2$ that satisfy (E) for which, with $m=3$, $w_2=w_3=0$ and $w_4=1$, $J_q(S)\to1/4$ in probability while $J_q\to\infty$. This holds for all input laws that are centered with covariance $I_d$.

## 2. Elementary estimates

The key to the converse is to clip the sample **before** averaging it back into the original dimension. This gives a matrix with bounded row, entry and spectral scales to which a fourth moment identity applies. For sufficiency we construct a matrix with the same bounds by two separate truncations. We first analyze its walks and then restore the discarded parts on nearly disjoint subspaces. In the frame problem the loss weights the two eigenvalues of a large isolated pair differently.

Constants denoted by $C$ may change from line to line. In finite inequalities their subscripts indicate dependencies, with absolute constants when there are none. In asymptotic estimates constants may depend on the fixed $s$, the uniform bounds in force, the indicated fixed powers, walk lengths, functions, thresholds and tolerances, and for frames on $\alpha,m$ and the weights. The index from which an estimate holds may depend on the sequences. Errors asserted uniformly over subsets or parameter boxes use the same bounds for all choices in the indicated family. We may take $n,k$ sufficiently large for every fixed inclusion order in a limit argument.

We recall elementary scalar and linear algebra arguments to specify conventions. Jensen's inequality for a convex function and finite probability weights follows by iterating the two-point definition. For conjugate exponents $a,b>1$ and $x,y\ge0$, $xy\le x^a/a+y^b/b$ by minimizing the right side minus $xy$ in $x$. Apply this to absolute values divided by their respective $L^a,L^b$ norms and sum with the given positive weights to obtain Hölder, with zero norms immediate. This includes Cauchy–Schwarz. Interpolation of powers follows by applying Hölder to $|x|^{\theta u}|x|^{(1-\theta)v}$ with $0<\theta<1$. Convexity gives the triangle inequality for $L^p$, $p\ge1$, by taking a convex combination of the normalized functions with coefficients proportional to their norms. All sampling of indices is over finite sets. The input $x$ enters only through its second moments. Probability bounds by moments follow by integrating $\mathbf{1}_{|x|>t}\le |x/t|^a$ for $t,a>0$.

A real symmetric matrix has an orthonormal eigenbasis by maximizing its quadratic form on the unit sphere (the derivative in tangent directions vanishes) and repeating on the invariant orthogonal complement. A rectangular matrix has a singular value decomposition by taking an eigenbasis of its squared absolute value and normalizing the nonzero images, which are orthogonal. Matrix powers and spectral cuts below are taken in these bases unless defined entrywise.

Use $\tau=\operatorname{tr}/k$ even on matrices of order $n$ and on samples of variable size. Write $\|T\|_p=(\tau |T|^p)^{1/p}$, $\|T\|_\infty$ for operator norm, and $\|T\|_{\mathrm{F}}^2=\operatorname{tr}T^\top T$. Zero padding preserves these quantities. For matrices whose dimensions differ from the ambient $n$, $I$ in a sum or product denotes the identity of the required size. Empty sampled matrices have zero trace and norm. We write $o_{L^1}(1)$ for a random error tending to zero in expected absolute value and $\sim$ for a ratio tending to one.

**Lemma 1 (matrix inequalities).** For $p\ge2$, $\|\cdot\|_p$ is a norm, contractive under multiplication by contractions. For compatible factors,
\[
 \|UV\|_p\le\|U\|_{2p}\|V\|_{2p},\qquad
 \|(U+V)/2\|_p^p+\|(U-V)/2\|_p^p\le(\|U\|_p^p+\|V\|_p^p)/2.       \tag{6}
\]
For positive semidefinite $B,D$,
\[
 \|\sqrt B-\sqrt D\|_{2p}^{2p}\le\|B-D\|_p^p.                     \tag{7}
\]
For a symmetric $V$,
\[
 \sum_{ij}|V_{ij}|^p\le\sum_i ((V^2)_{ii})^{p/2}\le\operatorname{tr}|V|^p.          \tag{8}
\]

*Proof.* For convex $f$ on the spectral interval, $f(v^\top T v)\le v^\top f(T)v$ for any symmetric $T$ and unit $v$, by the eigenbasis expansion. Thus $\operatorname{tr} f(T)$ is convex by taking the eigenbasis of a convex combination. The same inequality for contractions of vectors holds when $0$ belongs to the interval and $f(0)=0$, by adding the missing mass at zero. This proves (8) with scalar $\ell_p$ monotonicity. Applying trace convexity to the symmetric dilation with off-diagonal blocks $T,T^\top$ gives convexity of $\operatorname{tr}|T|^p$ for rectangular matrices, hence the norm assertion by homogeneity of the unit ball. Contraction on the left follows from the order of the squared matrices and monotonicity of ordered eigenvalues, and on the right by transposition. For this monotonicity, the number of eigenvalues above $u$ is the maximal dimension on which the form exceeds $u$ times squared length strictly off zero, as seen by intersecting with the span for eigenvalues at most $u$.

For singular vector pairs $x_i,y_i$ of $UV$, the corresponding singular values are bounded by $\|U^\top x_i\|\|Vy_i\|$. Raise to $p$, sum, and use Cauchy–Schwarz and the vector convexity inequality on the two squared matrices. This proves the product bound. For $A,B\ge0$, $D=A+B$, $a\ge1$, we have $\operatorname{tr}A^a+\operatorname{tr}B^a\le\operatorname{tr}D^a$. Indeed on the support of $D$ take $R=D^{-1/2}A^{1/2}$ and $T=D^{-1/2}B^{1/2}$. They are contractions with $RR^\top+TT^\top=I$ and $R^\top D R=A$, $T^\top D T=B$. Apply vector convexity on eigenbases of $A,B$ and add. Apply this superadditivity to the squared absolute values of $(U\pm V)/2$, whose sum is $(U^\top U+V^\top V)/2$, then trace convexity with $a=p/2$. This gives (6).

For a unit eigenvector $v$ of $W=\sqrt B-\sqrt D$ of eigenvalue $w$, the identity $B-D=\sqrt B W+W\sqrt D$ yields $|v^\top(B-D)v|=|w|v^\top(\sqrt B+\sqrt D)v\ge w^2$. Sum after taking the $p$th power and apply vector convexity. $\square$

**Lemma 2 (comparison).** Symmetric $T,V$ of the same size have a coupling of their counting measures with quadratic cost $\|T-V\|_{\mathrm{F}}^2$. Also, for $p\ge2$ and $f\in C^1(\mathbb R)$ with $|f'(x)|\le K|x|^{p-1}$,
\[
 |\tau f(T)-\tau f(V)|\le K\|T-V\|_p(\|T\|_p+\|V\|_p)^{p-1}.          \tag{9}
\]

*Proof.* Pair eigenvalues with weights equal to squared overlaps of their unit eigenvectors in orthonormal eigenbases. Row and column sums are one, and expansion of the square gives the cost. On the segment $B(u)=V+u(T-V)$, the trace derivative equals $\tau[f'(B(u))(T-V)]$. This follows by cyclicity for polynomials and uniform approximation of $f'$ on a common compact interval by polynomials, integrating to approximate $f$. For completeness, continuous functions on $[0,1]$ are approximated uniformly by $\mathbb E f(N/l)$ with $N$ binomial of parameters $l,x$, by uniform continuity and $\mathbb E|N/l-x|^2\le 1/(4l)$, and one can rescale any compact interval. In the eigenbasis of $B(u)$ use scalar Hölder and the diagonal convexity bound of Lemma 1, then integrate. $\square$

For zero-diagonal symmetric $Z$ put
\[
 T_S(Z)=R_S Z R_S^\top/q,\quad
 e_i(Z)=q^{-1}\sum_j Z_{ij}^2,\quad
 \mathcal H_p(Z)=\tau|Z|^p,\quad \mathcal D_p(Z)=\frac{q^2}k\sum_{ij}|Z_{ij}/q|^p,
 \quad\mathcal R_p(Z)=\frac1n\sum_i e_i(Z)^{p/2},
\]
where $R_S$ restricts coordinates. At $Z=X$ these are the sample, row energies and three corresponding powers. At $p=2$ the last three quantities coincide with $\|Z\|_2^2$. Write $\pi_j=(k)_j/(n)_j$ for inclusion probabilities, where $(h)_j=h(h-1)\cdots(h-j+1)$, $(h)_0=1$, $0\le j\le n$, and $\rho=q^2/\pi_2\to1$ for $k\ge2$. In fact $\rho=(1-1/n)/(1-1/k)\in[1,2]$. For independent selectors of mean $q$ we instead use $\pi_j=q^j$ and $\rho=1$. Unless stated otherwise the sample has size $k$.

**Lemma 3 (inverse).** For $k\ge2$, in either sampling law, for a symmetric sample matrix $W=W(S)$ let
\[
 \mathcal L W=\frac q{\pi_2}\operatorname{off}\big(\mathbb E[R_S^\top W R_S]\big),
\]
where $\operatorname{off}$ zeros the diagonal. Then $\mathcal L T_S(Z)=Z$. For each $p\ge2$,
\[
 \mathcal H_p(\mathcal L W)+\mathcal D_p(\mathcal L W)+\mathcal R_p(\mathcal L W)
 \le C_p\mathbb E\tau|W|^p.                                           \tag{10}
\]
If $\|W\|_\infty\le K$, then
\[
 \|\mathcal L W\|_\infty\le2\rho K,\quad
 \max_{ij}|(\mathcal L W)_{ij}|/q\le K,\quad
 \max_i e_i(\mathcal L W)\le\rho K^2.
\]

*Proof.* Off the diagonal, $(\mathcal L W)_{ij}/q=\mathbb E[W_{ij}\mid i,j\in S]$, indexing matrices by their labels. This gives the inverse and the entry assertions with constant $\rho$ in (10), by Jensen and (8). Likewise
\[
 e_i(\mathcal L W)\le q\sum_{j\ne i}\mathbb E[W_{ij}^2\mid i,j\in S]
 =\rho\,\mathbb E\!\left[\sum_{j\in S\setminus\{i\}} W_{ij}^2\mid i\in S\right]
 \le \rho\,\mathbb E[(W^2)_{ii}\mid i\in S].
\]
Jensen and (8) give the row assertion with constant $\rho^{p/2}$. The quadratic form of $\mathbb E R_S^\top W R_S$ on a unit vector is at most $qK$ in absolute value. Deleting its diagonal costs at most a factor two in operator norm.

For the spectral part at $p=2$ the entry bound gives $\|\mathcal L W\|_{\mathrm{F}}^2\le\rho\,\mathbb E\|W\|_{\mathrm{F}}^2$. For $p>2$ split $W$ spectrally at level $u/(4\rho)$ and denote the part strictly above this level in absolute value by $W_>$. The other part lifts to operator norm at most $u/2$. On every unit eigenvector of $\mathcal L W$ with eigenvalue of magnitude above $u$, $\mathcal L(W_>)$ therefore has image of length at least $u/2$. The count is at most $4\rho u^{-2}\mathbb E\operatorname{tr}|W_>|^2$. Integrating against $p u^{p-1}du$ gives the spectral estimate with constant $4\rho p(4\rho)^{p-2}/(p-2)$. Explicitly, if $N(u)$ is this count and $w_j$ are the eigenvalues of $W$, then
\[
 \frac1k\int_0^\infty p u^{p-1}N(u)\,du
 \le\frac{4\rho p}{k}\mathbb E\sum_j |w_j|^2
       \int_0^{4\rho |w_j|}u^{p-3}\,du .
\]
The left side is $\tau|\mathcal L W|^p$. The same $k$ divides both sides even though the lift has size $n$. $\square$

## 3. Restriction in real orders

**Lemma 4 (positive sums).** Let $v_i$ be deterministic real vectors of the same dimension, $\delta_i$ independent Bernoulli variables of common mean $u$, $G=\sum_i\delta_i v_iv_i^\top$, $B=\mathbb E G$. For $a>1$ and $\eta>0$,
\[
 \mathbb E\operatorname{tr}G^a\le(1+\eta)\operatorname{tr}B^a+
 C_{a,\eta}\,u\sum_i\|v_i\|^{2a}.                                      \tag{11}
\]
The same bound with $u=q$ holds for the uniform $k$-subset for all sufficiently large $n$. At $a=1$ there is equality with the first term alone and coefficient one.

*Proof.* Put $b=a-1$. For $D\ge0$, $f(t)=v^\top(D+tvv^\top)^b v$ satisfies for each $\delta>0$
\[
 f(0)\le f(1)\le(1+\delta) f(0)+C_{b,\delta}\|v\|^{2b+2}.             \tag{12}
\]
For $v\ne0$, dividing $D$ by $\|v\|^2$ and $v$ by $\|v\|$ divides $f$ by $\|v\|^{2b+2}$. Thus we may take $v$ unit, the zero case being immediate. For $0<b<1$, $x^b$ is a positive constant times $\int_0^\infty x(x+t)^{-1}t^{b-1}dt$ by substitution. The integrand is increasing in positive matrix order since inversion reverses order on positive definite matrices (conjugate by a square root and diagonalize). Thus the two endpoint powers are ordered and the larger is at most $(D+I)^b\le D^b+I$.

For $b\ge1$, in an eigenbasis of $D+tvv^\top$ with eigenvalues $x_j$ and coordinates $v_j$, the derivative is
\[
 f'(t)=\sum_{j,l} v_j^2v_l^2\,\frac{x_j^b-x_l^b}{x_j-x_l},
\]
with the derivative on equal arguments. Indeed differentiating a polynomial gives its divided difference by summing the possible locations of the derivative factor. Approximation of the scalar derivative as in Lemma 2 gives uniform convergence of the divided differences and hence of the displayed derivatives on $[0,1]$. Each quotient is nonnegative and at most $b(x_j^{b-1}+x_l^{b-1})$ (use $x^0=1$). Therefore $0\le f'\le2b f^{1-1/b}$ by scalar Hölder. Integrating for $(f+\epsilon)^{1/b}$ and letting $\epsilon\downarrow0$ gives $f(1)^{1/b}\le f(0)^{1/b}+2$, implying (12). Indeed for $b\ge1$ and $z=f(0)^{1/b}$ put $R=2/((1+\delta)^{1/b}-1)$. For $z\ge R$ use $(z+2)^b\le(1+\delta)z^b$, and for $z<R$ use $(R+2)^b$ as the additive constant. For $0<b<1$ the additive constant is one, by scalar subadditivity, which follows by differentiating $(x+1)^b-x^b$ on $x>0$. Rescaling restores the power $\|v\|^{2b+2}$.

Write $G_i=G-\delta_i v_i v_i^\top$. Expand the trace using $G G^b$. In the summand with index $i$ we have
\[
 \mathbb E[\delta_i v_i^\top G^b v_i]
 =u\,\mathbb E[v_i^\top(G_i+v_iv_i^\top)^b v_i],\qquad
 v_i^\top G_i^b v_i\le v_i^\top G^b v_i .
\]
The latter is a comparison in the direction of the update. Independence, (12) for $D=G_i$, and the lower inequality in (12) give, with $L=\mathbb E\operatorname{tr}G^a$,
\[
 L\le (1+\delta)\mathbb E\operatorname{tr}(B G^b)+C_{b,\delta}u\sum_i\|v_i\|^{2a}
 \le (1+\delta)(\operatorname{tr}B^a)^{1/a}L^{1-1/a}+C_{b,\delta}u\sum_i\|v_i\|^{2a}.
\]
The second inequality uses the eigenbasis of $G$, diagonal convexity and scalar Hölder including expectation. Young's inequality bounds the mixed term by $(1+\delta)^a\operatorname{tr}B^a/a+(1-1/a)L$. Choose $(1+\delta)^a\le1+\eta$.

For the fixed size, use a uniform permutation with independent $\mathrm{Bin}(n,(1+k^{-1/4})q)$ length of mean $(1+k^{-1/4})k$. The prefix gives independent selectors of mean $u=(1+k^{-1/4})q$, eventually below one. Indeed a specified set of size $j$ has probability $u^j(1-u)^{n-j}$. With probability $1-O(k^{-1/2})$ its length is at least $k$ by the variance bound. On this event the sum dominates that on the first $k$ positions, whose distribution is unchanged by conditioning on the length. Trace powers are increasing in this order. Thus divide the independent bound by the event probability and use $u/q\to1$, starting with a smaller $\eta$. $\square$

**Lemma 5 (two-sided restriction).** For $p\ge2$ and zero-diagonal symmetric $Z$, under either fixed size or independent selectors of mean $q$,
\[
 \mathbb E\|T_S(Z)\|_p^p\le C_p(\mathcal H_p(Z)+\mathcal R_p(Z)+\mathcal D_p(Z)).        \tag{13}
\]
At $p=2$ the left side is exactly $\rho^{-1}\mathcal H_2(Z)$ for fixed size and $\mathcal H_2(Z)$ for independent selectors.

*Proof.* The quadratic identities follow by pair inclusion. For $k=1$ in the fixed-size law interpret $\rho^{-1}=0$, since $T_S(Z)=0$. For $p>2$, take a rectangular matrix $B$ with rows $b_i$ and columns $c_j$. Select rows and columns independently with mean $u$ by diagonal masks $D_1,D_2$. Conditional on $D_2$, apply (11) at $a=p/2$ to outer products of the transposed rows of $BD_2$. With unnormalized traces this bounds $\mathbb E\operatorname{tr}|D_1BD_2|^p$ by a constant times
\[
 u^{p/2}\mathbb E\operatorname{tr}|BD_2|^p+u\sum_i\mathbb E\|b_iD_2\|^p .
\]
Apply (11) to the columns in the first term and to the scalars $B_{ij}^2$ as squared lengths in the second. The bound becomes a constant times
\[
 u^p\operatorname{tr}|B|^p+u^{1+p/2}\left(\sum_i\|b_i\|^p+\sum_j\|c_j\|^p\right)
 +u^2\sum_{ij}|B_{ij}|^p.                                           \tag{14}
\]
Independently color all indices with two fair colors. In the masked $Z/q$ retain just the two blocks crossing colors. Their conditional mean together is half the masked matrix by the zero diagonal. Convexity costs a factor $2^p$, and the symmetric matrix of crossing blocks has twice the trace power of one rectangular block. Conditional on colors, apply (14) to that block of $Z/q$ with independent selectors. Its three contributions are bounded by their full-matrix counterparts by contraction and summing nonnegative terms. Divide by $k$ to get (13) at $u=q$. For fixed size use the permutation argument of Lemma 4, now by contraction to a smaller principal submatrix. For a bound valid at all sizes take $u=\min(1,4q)$ in that argument. If $u<1$ the length has mean $4k$ and variance at most $4k$, so the chance of length below $k$ is at most $4/(9k)$. If $u=1$ the length is $n$. Thus we lose only an absolute factor from conditioning and factors bounded in terms of $p$ from $u/q\le4$. $\square$

## 4. Necessity and reduction to bounded matrices

We use two elementary transfer facts. If $\|X-X'\|_2=o(1)$ and $\|X\|_2=O(1)$ then
\[
 n^{-1}\sum_i |e_i(X)-e_i(X')|\le\|X-X'\|_2(\|X\|_2+\|X'\|_2).
\]
The entry tail (E) is the squared tail of $X_{ij}/q$ with masses $q^2/k$ and (F) is that of the eigenvalues of $X$ with masses $1/k$. With these masses the cost of matching entries, or coupling eigenvalues by Lemma 2, is $\|X-X'\|_2^2$. Both conditions transfer in either direction by
\[
 x^2\mathbf{1}_{|x|>\varepsilon}\le 4(x-y)^2+4y^2\mathbf{1}_{|y|>\varepsilon/2}.
\]
Also the fixed-size samples have expected normalized squared distance $o(1)$ by Lemma 5 for zero-diagonal inputs. By Lemma 2 their integrals of bounded Lipschitz functions differ by $o(1)$ in $L^1$. This suffices for transfer of weak convergence here, since bounded expected second moments control mass outside large intervals and piecewise linear functions approximate continuous functions on a compact interval.

**Lemma 6 (fourth moment).** For $A$ as above and $n\ge4$,
\[
 \mathbb E M_4=
 \frac{\pi_4\operatorname{tr} A^4+2(\pi_3-\pi_4)\sum_i r_i^2+
 (\pi_2-2\pi_3+\pi_4)\sum_{ij} A_{ij}^4}{kq^2}.                       \tag{15}
\]
The multipliers of $H_4,n^{-1}\sum_i r_i^2,D_4$ are respectively
$\pi_4/q^4,2(\pi_3-\pi_4)/q^3,(\pi_2-2\pi_3+\pi_4)/q^2$. They tend respectively to $1,2,1$ and are eventually positive.

*Proof.* Among closed walks of four steps, two distinct vertices give $\sum A_{ij}^4$. Exactly three give $2\sum_i(r_i^2-\sum_j A_{ij}^4)$ by the two choices of the repeated opposite positions. Adjacent indices in cyclic order must differ for a nonzero product. Four give the remainder of $\operatorname{tr}A^4$. Weight by inclusion probabilities and use $\pi_j/q^j\to1$ for fixed $j$. $\square$

**Lemma 7 (clipped inverse).** Suppose $\mu\Rightarrow\sigma_s$ in probability. Fix $K>2\sqrt s$. Clip the eigenvalues of $Y$ to $[-K,K]$, obtaining $W$, and put $Z=\mathcal L W$. Then $\|X-Z\|_2\to0$,
\[
 \|Z\|_\infty+\max_{ij}|Z_{ij}|/q+\max_i e_i(Z)=O(1),               \tag{16}
\]
and
\[
 n^{-1}\sum_i(e_i(Z)-s)^2+\mathcal D_4(Z)+\mathcal H_4(Z)\to0.       \tag{17}
\]
In particular (R), (E), (F) hold for $A$.

*Proof.* The expected measures converge weakly by boundedness of the tests, and $\mathbb E M_2=\rho^{-1}\|X\|_2^2\to s$. Subtract the integral of $\min(x^2,K^2)$ to obtain $\mathbb E\|Y-W\|_2^2\to0$. Indeed $(|x|-K)_+^2\le x^2-\min(x^2,K^2)$. Here $\sigma_s$ has second and fourth moments $s,2s^2$, also computed below. Lemma 3 gives the distance and (16). The sample of $Z$ has the same weak limit by transfer. Its expected normalized powers of all fixed orders at least two are bounded by (13), since $\|Z\|_2=O(1)$ and (16) hold. Truncation using the sixth moment therefore gives $\mathbb E\|T_S(Z)\|_4^4\to 2s^2$. Apply (15) to $Z/\sqrt q$. The mean of $e_i(Z)$ tends to $s$, so its mean square is at least $s^2+o(1)$. Subtract twice the square of the mean in the limit. The variance has multiplier tending to two and the two other terms have multipliers tending to one. All three are nonnegative, so each tends to zero, giving (17). Fourth powers control squared tails at every fixed positive threshold, so the transfer facts give all three conditions. $\square$

**Lemma 8 (reduction for sufficiency).** Under (R), (E), (F) one can approximate $X$ within $o(1)$ in $\|\cdot\|_2$ by a zero-diagonal symmetric $Z$ satisfying (16), (17).

*Proof.* Zero the rows and columns with $r_i>2s$. Their total energy divided by $n$ tends to zero since $r_i\le2|r_i-s|$ there, and the lost squared norm is at most twice this quantity. All three conditions persist by transfer. Denote the resulting input again by $X$ and its row energies by $r_i\le K$. If rows are already uniformly bounded this preliminary operation may be omitted. Put
\[
 H=X\mathbf{1}_{|X|>1}\quad\text{by spectral calculus},\qquad
 L_{ij}=X_{ij}\mathbf{1}_{|X_{ij}|>q},\qquad Z=X-\operatorname{off}H-L.       \tag{18}
\]
Then $\|H\|_2^2+\|L\|_2^2=o(1)$. Since $|H|\le X^2$ and $H^2\le X^2$, $|H_{ij}|\le\sqrt{|H|_{ii}|H|_{jj}}\le Kq$ and $\sum_jH_{ij}^2\le Kq$. Also $\sum_j|L_{ij}|\le q^{-1}\sum_j X_{ij}^2\le K$, bounding its operator norm by symmetry (use the largest coordinate of an eigenvector). Now $\|X-H\|_\infty\le1$ and $|X_{ij}-L_{ij}|\le q$, proving (16) including the row bound by triangle inequality. Transfer gives (R), (E), (F) for $Z/\sqrt q$. The row bound and (R) give convergence in mean square. For either of the two other scales, split fourth powers at $\varepsilon$ and bound them by $\varepsilon^2$ times squares below it and a fixed constant times squares above it. This gives (17). $\square$

## 5. The semicircle limit for the reduced matrix

Take $Z$ satisfying (16), (17), symmetric with zero diagonal. Let $B=Z/q$ and for now use a Bernoulli sample $S$ of mean size $k$, with independent selectors of mean $q$. Put $V=B[S,S]$. The deterministic bounds used below are
\[
 \begin{split}
 &\|qB\|_\infty=O(1),\quad \max_{ij}|B_{ij}|=O(1),\quad
 d_i=q\sum_j B_{ij}^2=O(1)\ \text{uniformly},\quad n^{-1}\sum_i|d_i-s|^2=o(1),\\
 &\frac qn\sum_{ij} B_{ij}^4=o(1),\qquad
 \frac qn\|qB^2\|_{\mathrm{F}}^2=o(1).
 \end{split}                                                        \tag{19}
\]
Indeed the last expression equals $\mathcal H_4(Z)$. Lemma 5 gives $\mathbb E\tau |V|^a=O_a(1)$ for all fixed $a\ge2$.

Write $\mathbb E_i,\mathbb E_{ij}$ for expectations with the listed labels forced present, leaving the other selectors independent. For vertex functions on a sample set
\[
 \langle f\rangle=\frac1k\mathbb E\sum_{i\in S}f_i=\frac1n\sum_i\mathbb E_i f_i .
\]
This is a probability average. For distinct ordered pairs the corresponding average is
\[
 [g]=\frac1k\mathbb E\sum_{i\ne j\in S}g_{ij}
     =\frac qn\sum_{i\ne j}\mathbb E_{ij} g_{ij}.
\]
It need not have bounded total mass. Put $|N|_*^2=(q/n)\sum_{i\ne j}|N_{ij}|^2$ for deterministic matrices. The notation $i\ne j\in S$ requires both indices in $S$.

**Lemma 9 (tree sums).** For each fixed nonnegative integer $u$, the diagonal of $V^u$ and the row sums of $K^{(u)}_{ij}=|(V^u)_{ij}|^2$ are bounded in every fixed finite $L^a(\langle\cdot\rangle)$, $a\ge1$. Given a fixed finite tree, assign each edge such a kernel, and each vertex a nonnegative sample function bounded in all these spaces. The expected sum of the products over all maps from its vertices to $S$, divided by $k$, is bounded. It is $o(1)$ if one vertex factor tends to zero in all these spaces.

*Proof.* Row sums are $(V^{2u})_{ii}$ and the bounds follow by diagonal convexity, using sufficiently high even powers and $\langle 1\rangle=1$. For one kernel $K$ with row sum $D_i$, and $f\ge0$, Jensen gives
\[
 \langle (Kf)^a\rangle
 \le\frac1k\mathbb E\sum_{i,j\in S} K_{ij}D_i^{a-1} f_j^a
 \le\langle D^{2a-1}\rangle^{1/2}\langle D f^{2a}\rangle^{1/2}.
\]
The last step uses Cauchy–Schwarz with weights $K_{ij}$ and symmetry. Hölder proves preservation of the bounds and of convergence to zero. Eliminate leaves, multiplying the neighbor's factor by the transform of each leaf factor. Products preserve the stated properties by Hölder. Maps need not be injective. $\square$

For any function $U$ of the free Bernoulli selectors with some labels forced, let $\Delta_l U$ be its value with $l$ present minus its value with $l$ removed, evaluated when $l$ is present. With expectations and variances in this conditional law,
\[
 \operatorname{Var}(U)\le (1-q)\mathbb E\sum_{l\in S\ {\rm free}}|\Delta_l U|^2 .      \tag{20}
\]
Indeed reveal free selectors successively. The increments of the successive conditional expectations are orthogonal since each has conditional mean zero given its predecessors. Given the past, each increment has variance $q(1-q)$ times the square of the difference averaged over future selectors. Jensen and independence give (20).

**Lemma 10 (conditional fluctuation).** Suppose $h\ge2$ and
\[
 [|(V^u)_{ij}|^4]=o(1)\qquad(1\le u<h).
\]
For $U_{ij}=(V^h)_{ij}$ one has
\[
 \frac1n\sum_i\operatorname{Var}_i U_{ii}=o(1),\qquad
 \frac qn\sum_{i\ne j}\big((\operatorname{Var}_{ij}U_{ij})^2+
                         \operatorname{Var}_{ij}(U_{ij}^2)\big)=o(1).       \tag{21}
\]

*Proof.* For $1\le u<h$, $m_i^{(u)}=\max_{j\in S,\ j\ne i}K^{(u)}_{ij}$ (zero on an empty set) satisfies $\langle (m^{(u)})^2\rangle=o(1)$, and is bounded by the row sum. By Hölder interpolation and Lemma 9 it tends to zero in every fixed finite averaged $L^a$.

For a free label $l$ distinct from the endpoints, expand $U_{ij}$ as a walk sum. Deletion retains the walks avoiding $l$. Inclusion-exclusion on the internal positions occupied by $l$ expresses the difference as a signed sum of terms
\[
 (V^a)_{il}(V^b)_{lj}\prod_{\nu}(V^{c_\nu})_{ll},\qquad
 a,b\ge1,\quad a+b+\sum_\nu c_\nu=h,
\]
one per nonempty subset of positions, with positive gaps. This also holds for $i=j$. Consequently $|\Delta_l U_{ij}|^2$ is bounded by a finite sum with constant coefficients depending on $h$ of
\[
 K^{(a)}_{il}K^{(b)}_{lj}\,D_l,
\]
where $D_l$ is a product of squared diagonal powers. Every such vertex factor has the bounds of Lemma 9.

For $i=j$ replace the first edge by $m_i^{(a)}$ and keep the second. Summing (20) with the vertex average now gives a vanishing tree sum. For $i\ne j$ first square (20) and apply Jensen inside each conditional law. This bounds $(\operatorname{Var}_{ij}U_{ij})^2$ by
\[
 \mathbb E_{ij}\left(\sum_{l\in S\setminus\{i,j\}}|\Delta_l U_{ij}|^2\right)^2 .
\]
There is a single sample in this expression. After the pair average the kernels run around $i,l,j,l',i$. Bound the first edge by its row maximum, then drop label restrictions. For example with exponents $a,b,a',b'$ the remaining sum is at most
\[
 \frac1k\mathbb E\sum_{i,l,j,l'\in S}
 m_i^{(a)} K^{(b)}_{lj} K^{(b')}_{jl'} K^{(a')}_{l'i} D_l D'_{l'} .
\]
Here $D,D'$ are the corresponding diagonal factors. The remaining three edges form a tree on the four formal vertices. This upper bound already includes maps with $l=l'$, so no extra factor of $q$ or $q^{-1}$ arises.

Finally
\[
 |\Delta_l(U_{ij}^2)|^2\le8|U_{ij}|^2|\Delta_l U_{ij}|^2+2|\Delta_l U_{ij}|^4 .
\]
In the first term remove the $il$ edge by its lower-power maximum, keeping $K^{(h)}_{ij}$ and the $lj$ edge. The row sums of $K^{(h)}$ are bounded in every required space independently of the induction. For the fourth power of the deletion difference use $(\sum_{r=1}^d|x_r|)^4\le d^3\sum_{r=1}^d |x_r|^4$ on its finitely many terms. Keep one edge on each of $il,lj$ and bound the other copies by their off-diagonal maxima. All the pair averages in (20) thus vanish by Lemma 9. $\square$

**Lemma 11 (power recursion).** Define $c_0=1$, $c_1=0$ and, for $h\ge1$,
\[
 \beta_h=\sum_{u=0}^{h-1} c_u c_{h-1-u},\qquad c_{h+1}=s\beta_h.
\]
Let $N_h(i,j)=\mathbb E_{ij}(V^h)_{ij}$ for $i\ne j$, zero on the diagonal, including $N_0=0$. Then
\[
 \left\langle |(V^h)_{ii}-c_h|^2\right\rangle=o(1),\qquad
 |N_h-\beta_h B|_*=o(1),\qquad [|(V^h)_{ij}|^4]=o(1)                 \tag{22}
\]
for $h\ge1$.

*Proof.* At $h=1$ this follows from (19) and the zero diagonal. The diagonal claim holds also at zero since $V^0$ is the identity on the selected vertices. We describe the induction with the diagonal of order $h$ obtained from the means at order $h-1$. For $h\ge2$, Lemma 10 controls its variance and
\[
 \mathbb E_i(V^h)_{ii}=q\sum_{j\ne i} B_{ij}N_{h-1}(j,i).
\]
Replacing $N_{h-1}$ by $\beta_{h-1} B$ has mean squared error at most $\max_i d_i\, |N_{h-1}-\beta_{h-1} B|_*^2$ by Cauchy–Schwarz. The result tends in mean square to $s\beta_{h-1}=c_h$ by (19).

For $i\ne j$ let $F_v(i,j)$ be the sum of length-$v$ walks in $V$ from $i$ to $j$ that never revisit $i$ after departure, and put $F_v(i,i)=0$ for $v\ge1$. In every sample,
\[
 (V^h)_{ij}=\sum_{u=0}^{h-1}(V^u)_{ii}F_{h-u}(i,j),\qquad i\ne j,     \tag{23}
\]
by the last visit to $i$. Solving (23) for $F_h$ gives bounded moments of every fixed order of $\sum_j|F_h(i,j)|^2$ under $\langle\cdot\rangle$, recursively by the squared triangle inequality for a finite sum, Lemma 9 and Hölder.

Write $\overline F_v(i,j)=\mathbb E_{ij}F_v(i,j)$ off the diagonal and zero on it. For $v\ge1$ the exact identity off the diagonal is
\[
 (1-q)\overline F_v(i,j)+qN_v(i,j)
 =B_{ij}\mathbb E_j(V^{v-1})_{jj}+q(BN_{v-1})_{ij}.                   \tag{24}
\]
Indeed, force just $j$ and average $\sum_{l\in S} B_{il}(V^{v-1})_{lj}$. Conditioning on $i$ gives the two cases on the left, since $B_{ii}=0$. Specifically with $i$ absent this is the first step from $i$ followed by $v-1$ steps in the matrix with $i$ deleted, with all other selectors distributed exactly as in $F_v$ under the two forced labels. With $i$ present the sum is the full power. Separating $l=j$ and forcing each other $l$ gives the right side.

For $1\le v\le h$ the first term on the right differs from $c_{v-1}B$ by $o(1)$ in $|\cdot|_*$ by the diagonal estimate and bounded $d_j$. Indeed the squared error is $n^{-1}\sum_j d_j|\mathbb E_j(V^{v-1})_{jj}-c_{v-1}|^2$. For $v\ge2$ the last term is $o(1)$ in this seminorm because
\[
 |qBN_{v-1}|_*\le
 \|qB\|_\infty |N_{v-1}-\beta_{v-1}B|_*+
 |\beta_{v-1}|\sqrt{q/n}\,\|qB^2\|_{\mathrm{F}},
\]
where the error matrix has zero diagonal. For $v=1$ the term is zero. Also $|N_v|_*^2\le\mathbb E\tau |V|^{2v}=O(1)$. Thus $\overline F_v=c_{v-1}B+o(1)$ in this seminorm. In the conditional mean of (23) one can replace each $(V^u)_{ii}$ by $c_u$ with error $o(1)$ in the same seminorm. Indeed Jensen bounds its squared size by
\[
 \left\langle |(V^u)_{ii}-c_u|^2\sum_j |F_{h-u}(i,j)|^2\right\rangle=o(1)
\]
by the diagonal assertion interpolated to fourth order and the row bounds for $F$. This proves the mean recursion.

For the final assertion, $N_h$ has bounded sixth-power pair sum by Jensen and (8) with $V^h$, and $B$ has the same bound by (19). Cauchy–Schwarz between second and sixth powers of the error and the fourth-power bound for $B$ give $(q/n)\sum_{i\ne j}|N_h(i,j)|^4=o(1)$. Use
\[
 \mathbb E_{ij} U_{ij}^4
 =\operatorname{Var}_{ij}(U_{ij}^2)+
   \left(\operatorname{Var}_{ij} U_{ij}+N_h(i,j)^2\right)^2
\]
and Lemma 10. This closes the induction. $\square$

**Lemma 12 (bulk limit).** For the uniform $k$-sample of any $Z$ satisfying (16), (17) as above, the empirical measure of $T_S(Z)$ converges weakly in probability to $\sigma_s$, and its absolute moment of every fixed order $p\ge2$ tends to $b_p$ in $L^1$.

*Proof.* The recurrence in Lemma 11 gives odd moments zero and even moments $s^j\binom{2j}j/(j+1)$, as follows. Each odd index uses a sum with an odd factor of smaller index, starting with $c_1=0$. For $F=\sum_{j\ge0}c_{2j}z^j$ the even recurrence gives $F=1+s z F^2$. The formal solution with constant one is $(1-\sqrt{1-4sz})/(2sz)$, whose coefficient of $z^j$ is $-(-4s)^{j+1}\binom{1/2}{j+1}/(2s)=s^j\binom{2j}j/(j+1)$. These moments agree with the density in Section 1 by $x=2\sqrt s\cos\theta$ and integration by parts. In fact $I_j=\int_0^\pi\cos^{2j}\theta\,d\theta$ satisfies $I_0=\pi$, $I_j=(2j-1)I_{j-1}/(2j)$, and the even moment is $2(4s)^j(I_j-I_{j+1})/\pi$. For the Bernoulli sample Lemma 11 and $\mathbb E\big| |S|/k-1\big|\le k^{-1/2}$ give $\tau V^h\to c_h$ in $L^1$ for every integer $h\ge0$ (the zeroth trace is $|S|/k$). For any fixed $R>2\sqrt s$ the expected mass weighted by $|x|^d$ outside $[-R,R]$ has limsup at most $R^{d-2l}c_{2l}$ for every $2l>d\ge0$. This tends to zero as $l\to\infty$. Approximate a bounded continuous test on that interval by polynomials as in Lemma 2 and control their tails by this observation. This gives the weak limit in $L^1$ for each test.

Couple the two sizes as prefixes of a uniform permutation, one of independent binomial length and the other of length $k$. Eigenvalue counts above any level change by at most the length discrepancy by the dimension argument in Lemma 1 restricted to a coordinate subspace. After division by $k$ the expected discrepancy is $O(k^{-1/2})$. Thus the same limit holds for the fixed-size sample by approximating compactly supported continuous tests by step functions and controlling the tails by second moments. Higher expected powers are bounded by Lemma 5, so truncation gives the asserted absolute moments. $\square$

Lemmas 8 and 12 and the transfer facts prove sufficiency in Theorem 1. Lemma 7 gives the converse.
## 6. Separation of the two exceptional parts

Assume (R), (E), (F), $r_i\le K$ and use (18) with **no** preliminary removal of rows. Fix $p>2$ and use fixed-size samples. Denote $V=T_S(Z)$. Choose $T=T_n\to\infty$ so slowly that
\[
 T^{p-2}\frac{q^2}k\sum_{|C_{ij}|>1}|C_{ij}|^2=o(1),                 \tag{25}
\]
possible by (E). Let $\mathcal G$ be the simple graph of edges with $|C_{ij}|>T$, and $P_0$ the diagonal projection on all vertices incident to edges of $\mathcal G[S]$ within the sample. Write $Q_0=I-P_0$.

**Lemma 13 (entry part).** The matrix of entries $1<|C_{ij}|\le T$ restricted to $S$ has expected normalized Schatten $p$th power $o(1)$. The entry contribution $\mathcal D_p$ from all $|C_{ij}|\le T$, in the units of $X$, is $o(1)$. Moreover
\[
 \max_i\mathbb P((P_0)_{ii}=1\mid i\in S)=O(T^{-2}),\qquad
 \mathbb E\operatorname{rank}P_0=o(k).                                \tag{26}
\]
For any deterministic subset $\mathcal A\subseteq\mathcal G$ of edges write
\[
 D(\mathcal A)=\frac{2q^2}k\sum_{\{i,j\}\in\mathcal A}|C_{ij}|^p,\qquad
 Z(\mathcal A,S)=\frac2k\sum_{\{i,j\}\in\mathcal A[S]}|C_{ij}|^p .
\]
Let $W_{\mathcal A}$ be the symmetric matrix of retained sampled edges with weights $C_{ij}$, and $I_{\mathcal A}$ its part on isolated edges (components of two vertices). Uniformly in the choice of the retained edges,
\[
 \mathbb E\|W_{\mathcal A}-I_{\mathcal A}\|_p^p+
 \mathbb E\left|Z(\mathcal A,S)-\|I_{\mathcal A}\|_p^p\right|
 \le o(1)D(\mathcal A).                                               \tag{27}
\]

*Proof.* For $|C_{ij}|\le1$ split at $\varepsilon$ as in Lemma 8 with exponent $p-2$. For the intermediate part (25) gives the entry bound. Its matrix in $X$ units has bounded absolute row sums by the estimate for $L$, and bounded row energies of vanishing mean by (E). Thus its spectral $p$th power and row term are $o(1)$ and Lemma 5 proves the sample bound.

The maximum degree $\Delta$ of $\mathcal G$ is at most $K/(qT^2)$ since $q\sum_j C_{ij}^2\le K$. This gives (26) by a union bound. Given both endpoints of one retained edge, the number $N$ of sampled other neighbors in the union of their neighborhoods has factorial moments of each fixed positive integral order $l$ at most $(2\Delta)^l (k-2)_l/(n-2)_l\le(2q\Delta)^l$. Consequently $\mathbb E[N^a\mid i,j\in S]=o(1)$ for each fixed $a>0$, by using an integer power at least $a$ and expanding in falling factorials. This includes the event of any other neighbor since $N$ is integer.

For a symmetric weighted graph matrix $W$ with degrees $d_i$,
\[
 \operatorname{tr}|W|^p\le\sum_{\substack{i,j\\ W_{ij}\ne0}}
 d_i^{p/2}d_j^{p/2-1}|W_{ij}|^p.                                   \tag{28}
\]
For a unit eigenvector $v$, $\|Wv\|^2\le\sum_j v_j^2\sum_i d_i |W_{ij}|^2$ by row Cauchy–Schwarz. Raise to $p/2$, use Jensen first with the weights $v_j^2$ and then on each incident-edge sum, and sum over the eigenbasis. On nonisolated components each edge in (28) requires $N\ge1$ and the degree product is at most $(1+N)^{p-1}$. The conditional bound just proved and $\pi_2\le q^2$ give (27), since isolated edges have eigenvalues $\pm |C_{ij}|$ and the remaining entry sum obeys the same bound. $\square$

**Lemma 14 (spectral part).** Let $D=|H|$, $J=\operatorname{sign}H$ (zero on the kernel), $U=D^{1/2}R_S^\top/\sqrt q$, $B_1=U^\top J U$, $B_0=Q_0 B_1 Q_0$. Then $\operatorname{rank} B_j=o(k)$ uniformly in the sample,
\[
 \mathbb E\left|\|B_j\|_p^p-H_p\right|=o(1+H_p)\quad(j=0,1),\qquad
 \mathbb E\|B_1-B_0\|_p^p=o(1+H_p).                                \tag{29}
\]
The sampled diagonal $T_S(\operatorname{diag}H)$, using the same restriction formula on diagonal inputs, has expected normalized $p$th power $o(1)$.

*Proof.* We have $\tau D\le\tau H^2=o(1)$, $\operatorname{rank}H\le\operatorname{tr}H^2=o(k)$, and $D_{ii}\le Kq$. This gives both rank bounds and
\[
 \mathbb E\|T_S(\operatorname{diag}H)\|_p^p\le K^{p-1}\tau D=o(1).
\]
Also $\tau D^p=H_p+o(1)$ by (F) applied on $|\lambda(X)|\le1$ with a split at $\varepsilon$.

Set $G_1=UU^\top$, $G_0=UQ_0U^\top$. The column vectors $u_i=D^{1/2}e_i/\sqrt q$ (here $e_i$ is a coordinate vector) obey
\[
 \|u_i\|^2\le K,\quad \frac qk\sum_i\|u_i\|^{2p}\le K^{p-1}\tau D=o(1),\qquad
 \mathbb E G_1=D.
\]
For each fixed $\eta>0$ Lemma 4 gives $\mathbb E\tau G_1^p\le(1+\eta)\tau D^p+o_\eta(1)$. We have $0\le G_0\le G_1$. By (26) and $\mathbb E G_0=q\sum_i\mathbb P((P_0)_{ii}=0\mid i\in S)u_i u_i^\top$ we get
\[
 (1-O(T^{-2}))D\le\mathbb E G_0\le D.
\]
Convexity and monotonicity of trace powers imply
\[
 \mathbb E\tau G_j^p=\tau D^p+o(1+H_p),\qquad
 \mathbb E\tau ((G_j+D)/2)^p\ge\tau D^p-o(1+H_p).
\]
Indeed one first divides the errors by $1+H_p$ and then lets $\eta$ decrease. To see the lower estimates, apply Jensen to $G_j$ or $(G_j+D)/2$ and bound the resulting trace below by $(1-O(T^{-2}))^p\tau D^p$ using eigenvalue monotonicity. In (6) the midpoint lower estimate cancels the main term of the upper estimate, yielding $\mathbb E\|G_j-D\|_p^p=o(1+H_p)$.

Put $K_j=G_j^{1/2}JG_j^{1/2}$. A singular value decomposition of $U$ or $UQ_0$ identifies the nonzero eigenvalues of $K_j$ with those of $B_j$ including signs and multiplicities. In detail, if the positive singular values form the diagonal matrix $\Sigma$ and the corresponding left and right bases are the columns of $L,R$, both matrices are embeddings of $\Sigma L^\top J L\Sigma$, by $L$ and $R$ respectively. By (6), (7) and $H=D^{1/2}JD^{1/2}$,
\[
 \|K_j-H\|_p
 \le \|G_j-D\|_p^{1/2}
       (\|G_j\|_p^{1/2}+\|D\|_p^{1/2}).
\]
Raising to $p$ and using expectation Cauchy–Schwarz gives $o(1+H_p)$ in expected $p$th power. The scalar bound
\[
 |\|R\|_p^p-\|T\|_p^p|\le p\|R-T\|_p(\|R\|_p+\|T\|_p)^{p-1}        \tag{30}
\]
and expectation Hölder now give the first part of (29). To compare the two matrices on the actual sample, compress $(B_1+B_0)/2$ by $Q_0$ to get $B_0$. By contraction and (6),
\[
 2^{-p}\|B_1-B_0\|_p^p\le(\|B_1\|_p^p-\|B_0\|_p^p)/2 .
\]
Taking expectations proves the remaining assertion. No independence between $P_0$ and $U$ was used. $\square$

**Lemma 15 (direct sum).** For $\mathcal A\subseteq\mathcal G$ deterministic let $Y_{\mathcal A}$ equal $Y$ with entries on $\mathcal G\setminus\mathcal A$ set to zero. There is an orthogonal projection $Q$ within the sample, independent of the choice of $\mathcal A$, with $\mathbb E\operatorname{rank}(I-Q)=o(k)$ such that
\[
 V'=QVQ,\quad B_0,\quad I_{\mathcal A}
\]
act on mutually orthogonal subspaces and
\[
 \begin{split}
 &\mathbb E\|V'-V\|_p^p=o(1),\\
 &\mathbb E\|Y_{\mathcal A}-(V'+B_0+I_{\mathcal A})\|_p^p
        =o(1+H_p+D(\mathcal A)),\\
 &\mathbb E\left|\|Y_{\mathcal A}\|_p^p-b_p-H_p-Z(\mathcal A,S)\right|
        =o(1+H_p+D(\mathcal A)).
 \end{split}\tag{31}
\]
In addition $\mathbb E\|Q_0 Y Q_0-(V'+B_0)\|_p^p=o(1)$.

*Proof.* Take $I-Q$ to project onto the orthogonal sum of the range of $P_0$ and the range of $B_0$. Apply (26) and Lemma 14. By (6),
\[
 \mathbb E\|(I-Q)V\|_p^p\le
 (\mathbb E\tau(I-Q))^{1/2}(\mathbb E\tau |V|^{2p})^{1/2}=o(1).
\]
The same bound holds with the projection on the right and gives the first line. It holds for $Q_0$ in place of $Q$ as well. In $Y_{\mathcal A}$ the four parts from (18) are $V$, $B_1-T_S(\operatorname{diag}H)$, the intermediate entries, and $W_{\mathcal A}$. Lemmas 13 and 14 give the second line. Under $Q_0$ compression the last part vanishes and $B_1$ compresses exactly to $B_0$, giving the additional assertion with error $o(1)$ in expected $p$th power even if the defects diverge.

The three trace powers in the direct sum add exactly. Their expectations sum to $O(1+H_p+D(\mathcal A))$ by Lemmas 12–14 and contraction. Thus the same bound holds for $Y_{\mathcal A}$, and (30) with expectation Hölder gives the last line using (27), (29) and $\|V'\|_p^p\to b_p$ in $L^1$. $\square$

Take $\mathcal A=\mathcal G$. The omitted entry sum in (31) has mean $o(1)$ by Lemma 13 and pair inclusion. This proves (2), including when either or both defects diverge.

## 7. Expected absolute moments without a row bound

Suppose weak convergence in probability and $\mathbb E M_p\to b_p$ hold. In Lemma 7 the same clipping satisfies $\mathbb E\|Y-W\|_p^p\to0$ by subtracting the bounded test $\min(|x|^p,K^p)$ from $|x|^p$. Lemma 3 makes all three powers of $X-Z$ tend to zero. For $Z$ the bounded scales (16) and (17) give $\mathcal H_p(Z)+\mathcal D_p(Z)\to0$ by splitting at $\varepsilon$ as in Lemma 8. The row energies of $Z$ converge to $s$ in every finite averaged power by (16), (17). Hence the triangle inequalities give $H_p+D_p\to0$ and
\[
 \frac1n\sum_i|\sqrt{r_i}-\sqrt s|^p\to0
\]
using $|\sqrt{r_i}-\sqrt{e_i(Z)}|\le\sqrt{e_i(X-Z)}$. Factor $|r_i-s|$ into the difference and sum of the square roots and apply Cauchy–Schwarz to obtain (1).

Conversely (1) implies (R), (E), (F) by Hölder and the bound of squared tails by $\varepsilon^{2-p}$ times $p$th powers. Form $X'$ by zeroing rows and columns with $r_i>2s$. As in Lemma 8 this costs $o(1)$ in normalized squared norm. Also $\mathcal D_p(X-X')\le D_p$ and $\|X-X'\|_p\le2\|X\|_p=o(1)$ by compression. On discarded rows $e_i(X-X')=r_i\le2|r_i-s|$ and elsewhere $e_i(X-X')\le2s$ with vanishing mean. More explicitly, for $U=\{i:r_i>2s\}$,
\[
 \mathcal R_p(X-X')\le
 \frac{2^{p/2}}n\sum_{i\in U}|r_i-s|^{p/2}
 +(2s)^{p/2-1}\|X-X'\|_2^2=o(1).
\]
By (13) the sample difference tends to zero in expected normalized $p$th power. The retained matrix has all three weak conditions, bounded rows and vanishing $\mathcal D_p,\mathcal H_p$. Formula (2) for it gives expected moment convergence since $\mathbb E Z_p=\rho^{-1}D_p$ for any input. Transfer by (30) proves the assertion for the original sample, and the weak limit already follows from Section 5.

## 8. Laplace transforms

**Lemma 16 (sampled marked edges).** For simple graphs of maximum degree $\Delta$ with $q\Delta\to0$, mark edges independently, independently of $S$, with probabilities $z_e\in[0,1]$. For $\lambda=q^2\sum_e z_e$ the probability of no marked edge inside $S$ is $e^{-\lambda}+o(1)$, allowing unbounded $\lambda$.

*Proof.* First suppose $\lambda$ bounded. For fixed $j\ge1$, the $j$th falling factorial moment of the count is a sum over ordered distinct edges with inclusion weight $\pi_v$ for their $v$ different vertices and mark weight $\prod z_e$. There are finitely many incidence patterns for this $j$. Use $\pi_v\le q^v$. A connected component on $w\ge2$ vertices costs at most
\[
 C_j \lambda(q\Delta)^{w-2}
\]
in the sum with weights $q^w$. Choosing one oriented edge and keeping its mark probability costs $2\lambda$ including the first two vertex factors. Grow along a spanning tree, with at most $\Delta$ choices at each new vertex, ignoring all remaining mark factors and constraints. Bounds multiply when we drop cross-component distinctness. A nondisjoint tuple of distinct edges has some $w\ge3$, so all such terms are $o(1)$. For disjoint tuples $\pi_{2j}/q^{2j}\to1$ and their sum with weight $q^{2j}$ is $\lambda^j+o(1)$. Indeed in the unrestricted product, distinct overlapping edges are covered by the previous estimate and a repeated edge in two fixed positions costs at most $q^4\sum z_e^2\le q^2\lambda$, times $\lambda^{j-2}$ for other positions when $j\ge2$.

Thus the factorial moments are $\lambda^j+o(1)$. Alternating inclusion-exclusion truncated at consecutive even and odd lengths bounds the no-edge probability on both sides, since for a count $l>0$ the partial sum through $j$ equals $(-1)^j\binom{l-1}j$, and for count zero equals one. The exponential series converges uniformly on bounded intervals. If $\lambda\to\infty$, thin marks independently by a factor $L/\lambda$ for any fixed $L>0$ eventually. The original no-edge probability has limsup at most $e^{-L}$. Let $L\to\infty$. These cases suffice by taking further subsequences. $\square$

Apply Lemma 16 to $\mathcal G$ with $z_e=1-e^{-t a_e}$, $a_e=2|C_{ij}|^p/k$ for $e=\{i,j\}$. Given $S$ the conditional no-edge probability is $e^{-t Z(\mathcal G,S)}$. The exponent from all other edges is $o(1)$ by $1-e^{-x}\le x$ for $x\ge0$ and Lemma 13. Thus
\[
 \mathbb E e^{-t Z_p(S)}
   =\exp\left\{-q^2\sum_{i<j}(1-e^{-t a_e})\right\}+o(1).            \tag{32}
\]

To prove (3) take further subsequences so each of $H_p$ and
$\Lambda=q^2\sum_{i<j}\min(1,|C_{ij}|^p/k)$ is bounded or tends to infinity. If $H_p\to\infty$, (29) gives $\|B_0\|_p^p/H_p\to1$ in probability. Lemma 15 and orthogonality imply $\|Q_0 Y Q_0\|_p\to\infty$ in probability. By contraction $M_p\to\infty$ in probability. If $\Lambda\to\infty$, comparability of $1-e^{-2t x}$ to $\min(1,x)$ for $x\ge0$ and (32) give $\mathbb E e^{-tZ_p(S)}\to0$, and $M_p\ge Z_p(S)$ by (8). In either case both sides of (3) tend to zero, using the bound $e^{tb_p}$ on the left integrand.

Suppose now both quantities are bounded. For fixed $L>2$ retain in $\mathcal A$ the edges in $\mathcal G$ with $a_e\le L$. Then $D(\mathcal A)\le L\Lambda$. By (31) and the Lipschitz bound of the exponential on $[-b_p,\infty)$ for the argument of $x\mapsto e^{-tx}$,
\[
 \mathbb E\left|e^{-t(\|Y_{\mathcal A}\|_p^p-b_p)}
                    -e^{-t(H_p+Z(\mathcal A,S))}\right|=o(1).
\]
On the event no deleted edge is sampled we may use $Y$ and $Z(\mathcal G,S)$ here. On the complementary event the two **original** exponentials have sum at most $(e^{tb_p}+1)e^{-tL}$ by (8). This controls their difference without requiring any small probability of deletion. Restore the $o(1)$ expected entry sum outside $\mathcal G$, then let $L\to\infty$ and use (32). This proves (3).

Weak convergence tested with $\min(|x|^p,K^p)$ for $K>2\sqrt s$ gives $(b_p-M_p)_+\to0$ in probability. Thus $\mathbb E e^{-t(M_p-b_p)}\to1$ is equivalent to $M_p\to b_p$ in probability. Indeed the positive excess of the exponential above one is bounded and tends to zero in probability, and a fixed excess of the moment above $b_p$ forces a fixed shortfall below one. Comparison of the nonnegative terms of the exponent gives (4).

## 9. Erased frames

The identity $P^2=P$ gives $r_i=a-a^2$ for every $i$, and $\|A\|_\infty\le1$. Thus (R), (F) hold, $H_p\le q^{(p-2)/2}\tau X^2=o(1)$ for $p>2$, and (E) gives the weak limit. In (18) the spectral part $H$ vanishes eventually.

**Lemma 17 (weighted top moment).** With $p=2m$,
\[
 \mathbb E\left|\int (a+\sqrt q\, y)^2 y^{2m}\,d\mu
       -\alpha^2 b_{2m}-\frac1k\sum_{\substack{u,v\in S\\u\ne v}}L_{uv}\right|
       =o(1+D_{2m}).                                                 \tag{33}
\]
If $D_{2m}=O(1)$, for integers $0\le l<2m$ the analogous weighted integral of $y^l$ tends in $L^1$ to $\alpha^2\int y^l\,d\sigma_s$.

*Proof.* Let $g$ be bounded $C^1$ with bounded derivative, equal to $x^2$ on $[0,1]$ and zero outside $[-1,2]$ (multiply by a cutoff using cubic interpolation with zero endpoint derivatives). For $f(y)=g(a+\sqrt q\,y)|y|^p$ one has $|f'(y)|\le C_p |y|^{p-1}$ uniformly since $|\sqrt q\,y|$ is bounded where $g'$ is nonzero. The eigenvalues $a+\sqrt q\,\lambda(Y)$ belong to $[0,1]$ by compression of $P$. Use (9) and (31) with all large edges retained and $B_0=0$, applying expectation Hölder as for (30). This replaces $\tau f(Y)$ by $\tau f(V')+\tau f(I_{\mathcal G})$ with $L^1$ error $o(1+D_p)$. The first term tends in $L^1$ to $\alpha^2 b_p$ by Lemmas 12, 15 and the bound
\[
 |g(a+\sqrt q\,y)-\alpha^2|\le C(|a-\alpha|+\sqrt q\,|y|),
\]
using higher moments of $V'$ by contraction. On an isolated pair the arguments $a\pm |P_{uv}|$ lie in $[0,1]$ by two-coordinate compression. The mean of their squares is $a^2+|P_{uv}|^2$. Restore the nonisolated and smaller entries by (27) and Lemma 13 with bounded multipliers, then replace $a^2$ by $\alpha^2$ at cost $o(1)D_p$ in expectation. This proves (33). When $D_p=O(1)$, (2) gives $\mathbb E M_p=O(1)$, so all smaller powers have uniformly negligible expected tails. Weak convergence and uniform convergence of the multiplier on compacts give the last assertion. $\square$

For $1\le j\le m+1$ put $R_j(\lambda)=\prod_{b=0}^{j-1}(1-\theta_b(1-\lambda))$. Let $\nu$ denote either $\mu$ or $\mathbb E\mu$. For all large $n$ we have $d\ge k$. With $\lambda=a+\sqrt q\,y$, the corresponding loss equals
\[
 \mathcal J_\nu(\theta)=
 \sum_{j=2}^{m+1} w_j q^{1-j}
 \left\{\frac{d-k}k R_j(0)^2+\int R_j(\lambda)^2\,d\nu(y)\right\}.       \tag{34}
\]
Indeed $M^2=M$ and $E^\top ME=I_d-E^\top(I-M)E$. Thus $x-z_{j+1}=(I_d-\theta_j E^\top ME)(x-z_j)$ and $x-z_j=R_j(E^\top(I-M)E)x$. Taking expectation over $x$ gives the squared Frobenius norm $\operatorname{tr}R_j(E^\top(I-M)E)^2$ by the identity covariance. The erased Gram matrix has the eigenvalues of $P[S,S]$ plus $d-k$ zeros by singular value decomposition. For any finite $n$ both infima are attained. The finitely many possible eigenvalues of the erased Gram matrices lie in $[0,1]$. Clipping all steps to $[0,\max_{\lambda<1}(1-\lambda)^{-1}]$ over these eigenvalues weakly decreases each factor's absolute value (take upper endpoint one for an empty set). For $\lambda<1$ the factor magnitude is $(1-\lambda)$ times distance to $(1-\lambda)^{-1}$ in the box, and for $\lambda=1$ it is constant. The objective is continuous on that compact box, including when $k>d$ if we use the $d$-dimensional trace directly.

**Lemma 18 (bounded loss).** Choose a continuous compactly supported $\chi$ with $0\le\chi\le1$, equal to one on the semicircle support. Suppose the matrix
\[
 \left(\int \chi(y)y^{u+v}\,d\nu\right)_{0\le u,v\le m+1}
\]
has least eigenvalue at least $\delta>0$. For any fixed $K$ and all large $n$, every schedule with $\mathcal J_\nu\le K$ has $m+1$ nonconstant final factors. Its roots consist of one $\xi=O(q^{(m+1)/2})$ and $m$ roots $a+\sqrt q\,t_b$ with the $t_b$ bounded. Every positively weighted prefix contains the $\xi$ factor. Moving it first preserves the loss. Moreover $\int\lambda^2 y^{2m}\,d\nu=O(1)$. Bounds are uniform for fixed $K,\delta$.

*Proof.* Since $(d-k)/k\sim\alpha/q$ and the final weight is positive,
\[
 R_{m+1}(0)=O(q^{(m+1)/2}),\qquad
 F(y):=q^{-m/2}R_{m+1}(a+\sqrt q\,y),
\]
where the endpoint estimate follows from (34). For the coefficient vector $f$ of $F$ the Gram lower bound gives
\[
 \delta\|f\|^2\le\int \chi F^2\,d\nu\le\int F^2\,d\nu\le K/w_{m+1}.
\]
There is a polynomial $L$ of degree at most $m$ with
\[
 F(y)=q^{-m/2}R_{m+1}(0)+(a+\sqrt q\,y)L(y).
\]
Evaluation at $m+1$ fixed distinct real points and inversion of their Vandermonde matrix bound the coefficients of $L$, since $a\to\alpha>0$. Evaluating the unscaled polynomial at $1$ gives
\[
 1=R_{m+1}(0)+q^{m/2}L((1-a)/\sqrt q).
\]
Hence the coefficient of $y^m$ in $L$ tends uniformly to $(1-\alpha)^{-m}$. In particular for all sufficiently large $n$, $F$ has degree $m+1$, its coefficient at $m$ tends to $\alpha(1-\alpha)^{-m}$ and that at $m+1$ is asymptotic to $\sqrt q(1-\alpha)^{-m}$. All roots are real by the product representation.

For detail on root localization, on any subsequence pass to one where all coefficients and all ordered roots in the extended real line converge. The limiting polynomial has degree $m$. Choose a finite point $y_*$ avoiding its zeros and all finite root limits. In $F(y)/F(y_*)$ each root escaping to infinity gives a factor tending to one and each finite root limit gives a linear factor. Comparing degrees yields exactly $m$ finite limits. Thus the $m$ smallest roots in absolute $y$-value are uniformly bounded, since failure would give a contrary subsequence. Write their original roots as $\lambda_b=a+\sqrt q\,t_b$. Each normalized factor is $(\lambda-\lambda_b)/(1-\lambda_b)$ and its absolute value at zero is bounded away from zero. The remaining factor at zero is $-\xi/(1-\xi)$, so the endpoint estimate forces $\xi=O(q^{(m+1)/2})$. Every $j$ with $w_j>0$ satisfies
$|R_j(0)|^2\le K q^j/(w_j(a-q))$ by (34). A prefix of this length omitting the exceptional factor would have absolute value at zero bounded below, a contradiction. Moving this factor to the beginning without changing the relative order of the others leaves every such prefix product unchanged.

Finally $\int F^2\,d\nu$ is bounded, so $\int\lambda^2 L(y)^2\,d\nu$ is bounded. Outside a fixed interval $|L(y)|\ge c|y|^m$ by the coefficient bounds. Inside, $0\le\lambda\le1$ on the support. This proves the weighted moment bound. $\square$

*Proof of Theorem 2.* The Gram bound in Lemma 18 holds for some fixed $\delta>0$ eventually for $\nu=\mathbb E\mu$, and with probability tending to one for $\nu=\mu$. Indeed each entry converges by weak convergence and the limiting form is positive on every nonzero polynomial of degree at most $m+1$, since the density is positive on an interval. If $J_q$ stays bounded, Lemma 18 gives a bounded expected weighted top moment. By (33) this moment equals
\[
 \alpha^2 b_{2m}+\rho^{-1}\frac{q^2}k\sum_{u\ne v} L_{uv}+o(1+D_{2m}).
\]
The second term is at least $\rho^{-1}\alpha^2 D_{2m}$. Any subsequence with $D_{2m}\to\infty$ is therefore impossible.

Assume now $D_{2m}=O(1)$. Write
\[
 \ell_\nu=
 \begin{cases}
 (q^2/k)\sum_{u\ne v}L_{uv},&\nu=\mathbb E\mu\ \text{in the shared problem},\\
 k^{-1}\sum_{\substack{u,v\in S\\u\ne v}}L_{uv},&\nu=\mu\ \text{in the conditional problem}.
 \end{cases}
\]
The first is bounded and the second tight by its expectation. By Lemma 17 and $\rho\to1$, uniformly over every fixed box of $t$'s and $1\le i\le m$,
\[
 \int\lambda^2 Q_i(y)^2\,d\nu
 =\alpha^2\int Q_i^2\,d\sigma_s+\mathbf{1}_{i=m}\ell_\nu+o(1),             \tag{35}
\]
where here and in the following optimization the errors are in probability for the conditional problem. Uniformity follows by expanding bounded coefficients in finitely many moments. The leading coefficient of $Q_m^2$ is one.

For a schedule ordered as in Lemma 18 the scaled residual of prefix $i+1$ is
\[
 q^{-i/2}R_{i+1}(\lambda)=
 \frac{\lambda-\xi}{1-\xi}\,
 \frac{Q_i(y)}{\prod_{b=1}^i(1-a-\sqrt q\, t_b)}.                     \tag{36}
\]
First take $\xi=0$, with arbitrary bounded $t$ and steps the reciprocals of one minus the corresponding roots. All endpoint penalties vanish. Equations (34)–(36) give the objective
\[
 \Phi(t)+c\,\ell_\nu+o(1),\qquad
 \Phi(t)=\sum_{i=1}^m w_{i+1}\alpha^2(1-\alpha)^{-2i}\int Q_i^2\,d\sigma_s.      \tag{37}
\]
The minimum of $\Phi$ exists. The last positive term controls the squared coefficient norm of the monic $Q_m$ by positive definiteness, and a monic polynomial with bounded coefficients has bounded roots by dominance of the leading power for large $|y|$. Thus sublevel sets are compact. Using a minimizer of $\Phi$ gives the upper bounds of (5) and proves boundedness of $J_q$.

For the reverse bounds restrict to loss at most a fixed $K$ on the Gram event of Lemma 18. Move the small root first. In the integral terms of (36), replacing $(\lambda-\xi)/(1-\xi)$ by $\lambda$ changes its value before squaring by $O(|\xi|)$ times the remaining polynomial factor, since $0\le\lambda\le1$. For $|t_b|\le R$ each denominator factor exceeds $(1-\alpha)/2$ eventually. The inverse squared product differs from $(1-\alpha)^{-2i}$ by $O_{R,m,\alpha}(|a-\alpha|+\sqrt q)$ by the mean value theorem. The squared first factor differs from $\lambda^2$ by at most $6|\xi|$ for $|\xi|\le1/2$ and $0\le\lambda\le1$, by factoring the difference of squares. Uniformly on the resulting box, $\int Q_i^2\,d\nu\le C(1+\int |y|^{2m}\,d\nu)$, bounded for the shared problem and tight for the conditional problem by (2). Thus the change in the integrated squares is $o(1)$ in the stated sense. Dropping the nonnegative endpoint penalties now gives (37) as a lower bound up to $o(1)$, hence at least $B_m+c\ell_\nu+o(1)$. In the shared problem we can fix $K$ by the trial bound. In the conditional problem the same trial loss is tight. For any probability tolerance choose $K$ so it is exceeded with at most that limiting tolerance. On the Gram event and the event of trial loss at most $K$ the uniform lower bound applies to the minimizing schedule. Let the tolerance tend to zero. This proves (5). $\square$

## 10. Tight conditional losses

There is a larger domain for the conditional formula in (5) if boundedness is required in probability. Here tightness of nonnegative $W_n$ means $\lim_{L\to\infty}\limsup_n\mathbb P(W_n>L)=0$.

*Proof of Proposition 3.* For $W_n\ge0$ tightness is equivalent to $\lim_{t\downarrow0}\limsup_n\mathbb E(1-e^{-tW_n})=0$. This follows from the lower bound $(1-e^{-1})\mathbf{1}_{W_n>1/t}$ and the upper bound $tL+\mathbf{1}_{W_n>L}$. Thus (32) proves the equivalence for $Z_p$. For the isolated-edge sum $Z^*=\|I_{\mathcal G}\|_p^p$ the same Laplace formula (32) holds. Indeed, for bounded mark intensity on $\mathcal G$, the expected number of marked sampled edges that are nonisolated in $\mathcal G[S]$ is at most $O(q\Delta)$ times the intensity, by the conditional neighbor estimate in Lemma 13. Hence removing such edges changes the no-mark probability by $o(1)$. For diverging intensity, thin the marks to fixed intensity $L$ as in Lemma 16, keeping isolation defined in the full sampled graph. The no-mark probability on isolated edges then has limsup at most $e^{-L}$ for every $L$. Edges outside $\mathcal G$ contribute $o(1)$ to the exponent. This proves the assertion on subsequences and thus in general.

If $J_q(S)$ is tight, the Gram event and Lemma 18 imply tightness of the weighted top moment. Write $Y_+$ for the spectral positive part. For every isolated edge of $\mathcal G[S]$, form the unit vector $(e_i+\operatorname{sign}(C_{ij})e_j)/\sqrt2$ on its endpoints. These vectors are orthonormal and their quadratic forms for the full $Y$ equal $|C_{ij}|$. By vector convexity for $y\mapsto (y_+)^p$,
\[
 \int (a+\sqrt q\,y)^2 |y|^p\,d\mu
 \ge a^2\tau (Y_+)^p \ge (a^2/2)Z^* .
\]
Thus $Z^*$ is tight, giving (38).

Conversely, if (38) holds, the intensity at $t=1$ is bounded since $1-e^{-x}\le t^{-1}(1-e^{-tx})$ for $0<t\le1$. In particular $\Lambda$ of Section 8 is bounded. Use the same deletion of jumps $a_e>L$ within $\mathcal G$. For each fixed $L>2$ the retained defect is bounded. By (31), $\mathbb E\|Y_{\mathcal A}\|_p^p=O_L(1)$. Applying (9) as in Lemma 17 to the extended function $f$ there gives
\[
 \tau f(Y_{\mathcal A})=\alpha^2 b_p+
 \frac2k\sum_{\{i,j\}\in\mathcal A[S]}L_{ij}+o_{L^1}(1).
\]
Indeed only the direct sum needs evaluation, so this statement does not require the truncated matrix to be a frame restriction. The probability that any deletion occurs in the sample is at most $\mathbb P(Z_p(S)>L)$. When no deletion occurs the full and truncated matrices coincide, and entries outside $\mathcal G$ add $o(1)$ in expected weighted entry sum. For clarity, the limsup of $\mathbb P(M_p>R)$ is bounded by $\limsup_n\mathbb P(Z_p(S)>L)+C_L/R$ for fixed $L$, where $C_L$ bounds the truncated expected moment. Send $R$ to infinity first. For the weighted expansion the limsup of the error probability at any fixed positive tolerance is bounded by $\limsup_n\mathbb P(Z_p(S)>L)$, using the truncated $L^1$ estimate. Letting $L\to\infty$ proves tightness of $M_p$ and the weighted expansion inside (33) with absolute error $o_{\mathbb P}(1)$. For integers $0\le l<p$ the absolute tail integral above $R$ is at most $R^{l-p} M_p$, so the lower weighted moment limits follow in probability. These are precisely the inputs to (35)–(37) for the conditional problem, with tight $\ell_\mu$ by tightness of $Z_p$. The same uniform bounds give tightness of the trial loss and the conditional expansion. $\square$

## 11. Frames with rare large pairs

*Proof of Example 4.* Let $N$ run through powers of two, $N\ge4$, put $h=N/2$, let $k$ be an even integer with $k\sim\sqrt N$ and $2\le k\le N$, and put $n=N+k$. Let $T$ be the direct sum of
\[
 \begin{pmatrix}0&U\\ U^\top&0\end{pmatrix},
 \qquad U_{ab}=h^{-1/2}(-1)^{a\cdot b},
\]
and $k/2$ unit swaps $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. The labels of $U$ are binary vectors of length $\log_2h$. Distinct rows of $U$ are orthogonal by pairing terms that differ at a bit where the row labels differ. Thus $T$ is symmetric with $T^2=I$ and zero diagonal, and $P=(I+T)/2$ is a projection with diagonal $1/2$ and rank $d=n/2$. Its range has an orthonormal basis, which gives $E$. Here $A=T/2$ and $s=1/4$.

The nonzero entries of $C$ in the first block have square $1/(4hq)$, which tends to zero since $hq\ge hk/(2N)=k/4$. The swap rows have total energy $k/4$ in $A$, a share $O(q)$ of $n$. So (E) holds.

For $p=6$, the entry sum of the first block inside $S$ is at most $k^{-1}k^2(4hq)^{-3}\le k\,k^{-3}\to0$. The expected number of swaps with both labels in $S$ is $k\pi_2/2\le k^3/(2n^2)\to0$, because $k\sim\sqrt n$. Hence $Z_6(S)\to0$ in probability. In particular $Z_6(S)$ is tight, and Proposition 3 gives the conditional expansion. Its pair sum is at most $(\alpha^2+1)Z_6(S)$, so $J_q(S)\to B_3$ in probability.

For the value of $B_3$, only $i=3$ has a positive weight, and $\alpha^2(1-\alpha)^{-6}=16$. The polynomial $y^3-2sy$ with $s=1/4$ is monic with real roots and orthogonal under $\sigma_s$ to all polynomials of degree below three, by the moments $1,0,s,0,2s^2,0,5s^3$. Its squared norm is $5s^3-8s^3+4s^3=s^3=1/64$. A monic polynomial of degree three differs from it by a polynomial of lower degree, which cannot reduce the norm. Hence $B_3=16/64=1/4$.

If $S$ contains both labels of a swap, then the vector with equal entries on these two labels is an eigenvector of $P[S,S]$ with eigenvalue one. The eigenvectors of different swaps are orthogonal, and every residual polynomial has the value one at one. So the loss of $S$ is at least $q^{-3}/k$ times the number of swaps inside $S$, for every list of steps. Averaging over $S$ gives $J_q\ge q^{-3}\pi_2/2$, and this tends to infinity because $\pi_2\sim q^2$. All losses depend on the law of $x$ only through its mean and covariance. $\square$
