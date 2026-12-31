# Sparse principal restrictions and losses for erased frames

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

## Erasure model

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

## Assertions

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
