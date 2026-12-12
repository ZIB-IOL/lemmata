---
title: A spherical kernel for the logarithmic threshold
---

The [order-three lower bound](index.md#eq-grothendieck-lower-bounds-log-result)
follows from a strict inequality for a polynomial kernel on the sphere.
Write $P=\alpha r$ for its vector score and $M$ for the supremum of its
classical scores. We prove

$$
 \frac{M}{P}<U,\qquad U=0.693141576433<\ln 2 .
$$ (eq-grothendieck-lower-bounds-kernel-goal)

The [certificate archive](certificate-k3-log/verification.zip) contains the
integer inputs, verifier, numerical search and lists of signings by cyclic start.
Every decimal cutoff below denotes an exact rational. Numerical
approximations are identified separately.

First we transfer the kernel to finite matrices. We then bound small first
moments by inequalities on regular polygons. For the other pairs of signs,
averaging around a tilted axis leaves one constraint per latitude. We
reduce the bound for nearly aligned axes to a cone of moments and prove
it by a cyclic search. The [reproduction instructions](#kg3-log-replay)
distinguish the full replay from checks of the archived leaves.

## The kernel and its classical score

Use normalized area measure $\sigma$ on $S^2$. All functions are real and measurable. Let $P_l$ denote the Legendre polynomial with $P_l(1)=1$ and write $g_l$ for the degree-$l$ orthogonal projection. The addition theorem gives the projection kernel $(2l+1)P_l(x\cdot y)$. For a polynomial $T$, write

$$
 (T*g)(x)=\int T(x\cdot y)g(y)\,d\sigma(y).
$$

Its degree-$l$ multiplier is $\int_{-1}^1 T(t)P_l(t)\,dt/2$ by orthogonality.

### Positive filters

Let $r_n$ be the largest zero of $P_n$. Let $T_n$ be the polynomial

$$
 \left(\frac{P_n(t)}{t-r_n}\right)^2
$$

divided by its integral for $dt/2$ on $[-1,1]$. It has degree $2n-2$. Denote its multipliers by $\mu_l(n)$. We have $\mu_1(n)=r_n$ because $(t-r_n)T_n$ integrates to zero by orthogonality of $P_n$ to the quotient. Also

$$
 1-\tfrac12 l(l+1)(1-r_n)\le\mu_l(n)\le1,\qquad |\mu_l(n)|\le1.
$$

Indeed $|P_l|\le1$ and $|P_l'|\le l(l+1)/2$ by the expansion of $P_l'$ as the sum of $(2j+1)P_j$ for $j=l-1,l-3,\ldots\ge0$.

### Coefficients

Put $D=10^{15}$, $r=r_{200}$, $s=r_{70}$, $\rho=0.93$, $\kappa=(1-\rho)/s^2$. Let $K$ be the square of $\sum_{i=0}^{34} a_iP_{2i}$, normalized to integrate to one for $dt/2$, using the integers in `tilt.txt`. Set

$$
 m_2=\int_{-1}^1 t^2K(t)\,dt/2,\qquad \alpha=\rho+\kappa m_2.
$$

Write $\mathcal L=\{3,5,7,9,11,13\}$. The first line of `rows142.txt` gives $35,142$ followed by $Dc_l$ for $l\in\mathcal L$ in order. With $h=T_{200}*g$, put

$$
 F_g=\alpha h_1+\sum_{l\in\mathcal L}c_l h_l,\qquad
 \mathcal B(f,g)=\langle f,F_g\rangle,\qquad M=\sup_{f,g}\mathcal B(f,g)
$$

over odd sign functions. This form is symmetric. The same supremum holds for odd functions bounded by one in absolute value. For either fixed argument the other can be replaced by the sign of its field, choosing ties oddly. In particular $\int|F_g|\,d\sigma\le M$ for every odd sign $g$.

## Finite matrices and rank-three vectors

For even $m\ge8$, use the $m/2$ positive Gauss–Legendre nodes of order $m$ in increasing height and $2m$ longitudes $k\pi/m$ starting at zero. At each resulting point $x_i$ use the ordinary Gauss weight for $dt$ divided by $2m$, denoted by $v_i$. There are $m^2$ points. Adding their antipodes and halving all weights gives a full rule exact through degree $2m-1$ on $S^2$. Indeed, longitude averaging kills all nonzero frequencies in that range and leaves a polynomial in height. The half rule is therefore exact on even polynomials through the same degree.

Put $d_1=\alpha r$ and $d_l=c_l\mu_l(200)$ for $l\in\mathcal L$. Define

$$
 H^{(m)}_{ij}=v_i v_j\!\!\sum_{l\in\{1\}\cup\mathcal L}
 (2l+1)d_l\mu_l(m)^2 P_l(x_i\cdot x_j).
$$ (eq-grothendieck-lower-bounds-log-grid)

### Classical and vector values

For signs $a_i$ form the odd function

$$
 f_a(y)=\tfrac12\sum_i v_i a_i
 \left(T_m(y\cdot x_i)-T_m(-y\cdot x_i)\right).
$$

The sum with all signs positive and a plus between the two terms is one by exactness. Positivity gives $|f_a|\le1$. For any odd degree-$l$ harmonic $Y$,

$$
 \langle f_a,Y\rangle=\mu_l(m)\sum_i v_i a_i Y(x_i).
$$

The addition theorem now yields $a^\top H^{(m)}b=\mathcal B(f_a,f_b)\le M$.

Use the same unit vectors $x_i$ on both sides. Each $P_l(x_i\cdot x_j)(x_i\cdot x_j)$ is even and of degree at most 14 in each argument. The half rule integrates it exactly. Orthogonality gives vector score $\alpha r r_m^2>0$. Thus $H^{(m)}\ne0$ and $M>0$. Also $r_m\to1$. To see this, integrate $t(1+t)^{2m-2}$ and $(1+t)^{2m-2}$ by the one-dimensional Gauss rule. The ratio $1-1/m$ is a weighted average of the nodes, at most $r_m$. Thus

$$
 K_G(3)\ge\alpha r/M.
$$

### A single finite witness

For $m=900$, `cone.py` checks $P_{900}(0.9999964)<0$, so $r_{900}>0.9999964$. At $t=a/b$ it uses $Q_j=j!\,b^j P_j(t)$ with $Q_0=1$, $Q_1=a$ and $Q_{j+1}=(2j+1)aQ_j-j^2b^2Q_{j-1}$. The optional `witness.py` encloses individual entries and vector coordinates.

```{prf:theorem} A finite grid above the logarithmic threshold
:label: thm-grothendieck-lower-bounds-finite-grid

Suppose $P>0$, $M\le UP$, and a finite matrix $H$ has classical score at
most $M$. If two lists of unit vectors in $\mathbb R^3$ have score at
least $P R^2$ for some $R\ge0.9999964$, then
$K_G(3)>1.44269631>1/\ln 2$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-finite-grid)
:nonumber:

Use $UP$ as the positive upper bound for the classical score. The ratio
is at least $0.9999964^2/U>1.44269631$. The last comparison follows from
[](#lem-grothendieck-lower-bounds-log-margin).
```

For the order-900 rule this gives an $810\,000\times810\,000$ matrix
as soon as we have the bound on $M$. For the stronger result one can
either pass to the supremum or use $m=10^{12}$ and
[](#thm-grothendieck-lower-bounds-log-threshold).

## Small first moments

Write $m(g)=\sqrt3\int xg(x)\,d\sigma(x)$, so $g_1(x)=\sqrt3\,x\cdot m(g)$ and $\|g_1\|_2=\|m(g)\|$. For $|g|\le1$ the latter is at most $\sqrt3/2$ by integrating $|x\cdot e|$ for a unit vector $e$ parallel to $m(g)$. For the two odd signs put

$$
 p_+=(f+g)/2,\qquad p_-=(f-g)/2,\qquad t=\|m(p_+)\|.
$$

We will show $\mathcal B(f,g)/(\alpha r)<0.693$ if $t\le0.588$. For the other pairs, symmetry lets us arrange $\|m(g)\|\ge t>0.588$.

### Regular polygons

Each key in `polygons.py` gives a positive integer $j$ after its initial letter. Rotate a regular $2j$-gon on a great circle uniformly. Sample $f$ at its points. Sample $g$ on the same polygon shifted by $\delta\pi/(2j)$ with $\delta=1$ for keys starting with `d` and zero otherwise. Call the strings $a,b$. Antipodality gives $a_{i+j}=-a_i$ and $b_{i+j}=-b_i$. Use the statistics

$$
 A_k=\frac1{2j}\sum_{i=0}^{j-1}(a_i a_{i+k}+b_i b_{i+k}),\qquad
 B_k=\frac1{2j}\sum_{i=0}^{j-1}(a_i b_{i+k}+b_i a_{i+k+\delta}).
$$

Divide each list of weights by $10^8$. Its first $\lfloor(j-1)/2\rfloor$ entries multiply $A_k$ starting at $k=1$. The rest multiply $B_k$ starting at zero. Keys beginning with `s` have only $A$ terms, so a single-string maximum suffices. For the other keys enumerate the two strings up to common rotation and negation. Each pair can be represented with the smallest first word under these operations, encoded by its first $j$ bits. The second word is unrestricted. Adding $5229991/10^8$ to the sum of the individual maxima gives

$$
 C_0=441748986381/800800000000.
$$

### Spectral form

The rotation average of a product at angle $\theta$ is $\sum_l P_l(\cos\theta)\langle f_l,g_l\rangle$ by the addition theorem and $L^2$ approximation. The marginals are uniform, so the approximation error tends to zero by Cauchy–Schwarz. Products of two samples of the same function give squared norms. Starting with the same constant offset, replace $A_k$ by $P_l(\cos(k\pi/j))$ and $B_k$ by $\pm P_l(\cos((k+\delta/2)\pi/j))$ to form $w_l^\pm$. Since $\|p_+\|_2^2+\|p_-\|_2^2=1$, averaging gives

$$
 \sum_{l\ {\rm odd}}\left(w_l^+\|(p_+)_l\|_2^2+w_l^-\|(p_-)_l\|_2^2\right)\le C_0.
$$ (eq-grothendieck-lower-bounds-log-polygon)

## The infinite tail of the polygon inequality

Both $w_l^\pm$ are nonnegative for all odd $l\ge15$. Here are the details of the finite verification and the uniform bound after it.

For each required denominator $j\le26$, the positive cosine nodes other than one have the form $\cos(k\pi/j)$. The code brackets all positive roots of the Chebyshev polynomial of the second kind $U_{j-1}$ by disjoint intervals of width $1/B_0$, $B_0=10^{26}$, using exact signs and the known root count. For a true node $x$ put

$$
 E_x(u,v)=u^2+v^2-2xuv=(1-x^2)v^2+(u-xv)^2.
$$

The recurrence $w=((2l+1)xv-lu)/(l+1)$ gives

$$
 E_x(v,w)=(1-x^2)v^2+\left(\frac{l}{l+1}\right)^2(xv-u)^2\le E_x(u,v).
$$

Use the lower endpoint in the recurrence and round down in units of $1/B_0$. The computed values have absolute value at most two through $N=3601$ by direct check. Each step injects an error of at most $5/B_0$ in the second coordinate. The triangle inequality in $\sqrt{E_x}$ bounds the error in this norm by $5l/B_0$ at degree $l$. Since $1-x^2\ge0.01$, a scalar error of $50l/B_0$ suffices. The resulting lower bounds in [](#eq-grothendieck-lower-bounds-log-polygon) are nonnegative for odd $15\le l\le N$.

For $l>N$ the recurrence gives

$$
 |P_l(x)|^2\le E_x(P_{N-1}(x),P_N(x))/(1-x^2).
$$

The code adds $10^{-14}$ in the numerator for the node and value errors, each below $10^{-18}$, and rounds the square root up. For each sign, the constant terms including $P_l(1)=1$ dominate the sum of the absolute tails.

### Applying the inequality

For $l\in\mathcal L$ define $e_l=c_l\mu_l(200)/(\alpha r)$. Using the filter bounds and $0<\alpha<1$, `cone.py` checks $\pm e_l-w_l^\pm\le\epsilon$ with a common nonnegative $\epsilon<0.009459$, as well as $w_1^->-1$ and $1-w_1^+>\epsilon$. The normalized form has degree-one coefficients $1,-1$ in the two squared norms. Subtracting [](#eq-grothendieck-lower-bounds-log-polygon) term by term gives

$$
 \frac{\mathcal B(f,g)}{\alpha r}
 \le C_0+\epsilon+(1-w_1^+-\epsilon)t^2.
$$

At $t=0.588$ the computed upper bound is below $0.692814$. This proves the claimed small-moment estimate.

## Choosing the axis for large moments

Now assume $\|m(g)\|>0.588$. Then $m(h)=r\,m(g)$. Choose the unit vector $e$ parallel to $m(h)$ in the same direction. Draw $u\in S^2$ with density $K(e\cdot u)$ relative to $\sigma$. Write $\xi=|e\cdot u|$. By rotation symmetry,

$$
 \mathbb E_u[uu^\top]m(h)=m_2\,m(h).
$$

Define the field

$$
 J_u(x)=\sqrt3\big(\rho\,x\cdot m(h)+\kappa(x\cdot u)(u\cdot m(h))\big),
 \qquad S_u=J_u+\sum_{l\in\mathcal L}c_l h_l .
$$

Thus $\mathbb E_u J_u=\alpha h_1$ and $\mathbb E_u S_u=F_g$. The coefficient $\alpha$ in our kernel accounts for the second moment of the chosen density exactly.

### A quadrature identity even for signs

Let $Q_u$ be the order-70 Gauss–Legendre rule for height $u\cdot x$ with uniform longitude, normalized to total mass one. It integrates polynomials in $x$ through degree 139. For $fS_u$, even in $x$, we can use just the 35 positive nodes $t_j$ with their ordinary Gauss weights $w_j$ for $dt$ on the full interval. We claim

$$
 \mathcal B(f,g)=\mathbb E_u Q_u[f S_u].
$$ (eq-grothendieck-lower-bounds-log-axis)

The integrand contains the arbitrary sign $f$, so polynomial exactness in $x$ alone would be insufficient.

Start with uniform $u$ and include $K(e\cdot u)$ in the integrand. At any fixed dot product $t$ the law of the uniform pair $(u,x)$ with $u\cdot x=t$ is exchangeable. Integrate first over $x$ as the outer variable. At fixed $x$, the factor $K(e\cdot u)S_u(x)$ is polynomial in $u$ of degree at most $136+2=138$. Its average around the circle $u\cdot x=t$ is polynomial in $t$ of at most that degree. Indeed substitute $u=tx+\sqrt{1-t^2}\,v$ with $v$ uniform on the perpendicular unit circle. Odd powers of $v$ vanish.

The full order-70 Gauss rule therefore gives the integral in $t$ for $dt/2$ exactly. This is equivalent to integrating $u$ uniformly before applying the density. The result is $\int f(x)F_g(x)\,d\sigma(x)$, proving [](#eq-grothendieck-lower-bounds-log-axis).

### The two ranges

For $\xi\ge0.995$ we bound the latitude rule using a cone of first moments. For $\xi<0.995$ we use positivity of a second filter. The bounds hold for each axis separately before averaging.

## Combining the 142 rows

Let $\Psi(x)$ list the 105 orthonormal real harmonic coordinates in the seven odd degrees through 13. At $x=(\sqrt{1-t^2}\cos\phi,\sqrt{1-t^2}\sin\phi,t)$ use the zonal coordinate $\sqrt{2l+1}P_l(t)$ and, for $k>0$, the cosine and sine of $k\phi$ multiplied by

$$
 (-1)^k\sqrt{2(2l+1)\frac{(l-k)!}{(l+k)!}}\,(1-t^2)^{k/2}\,P_l^{(k)}(t).
$$

The superscript denotes differentiation. The order is all zonal and cosine coordinates by increasing degree and order, followed by all sine coordinates in the same order. Degree one has indices $0,1,56$, corresponding to $\sqrt3$ times $(z,-x,-y)$ in Cartesian coordinates.

For fixed $u$, take $R$ uniformly among rotations sending the north pole to $u$. Put

$$
 b_R=\int\Psi(y)h(Ry)\,d\sigma(y),\qquad p_j=(\sqrt{1-t_j^2},0,t_j).
$$

By orthogonality $\|b_R\|_2\le1$. Let $\Lambda$ be diagonal with multipliers $\rho+\kappa,\rho,\rho$ at indices $0,1,56$ and $c_l$ on each higher block. The latitude rule is

$$
 Q_u[f S_u]=\mathbb E_R\sum_j w_j f(Rp_j)\,\Psi(p_j)^\top\Lambda b_R.
$$

### One constraint per latitude

Each remaining line of `rows142.txt` gives a zero-based latitude index $j(i)$ from equator to pole, a triple $(a,b,c)$ with $a^2+b^2=c^2$ and $c>0$, and an integer row $A_i$ of length 105. Take $\cos\phi_i=a/c$, $\sin\phi_i=b/c$. Let $Z_\phi$ rotate about the vertical and set $x_i'=Z_{\phi_i}p_{j(i)}$. Write $\Psi(Z_\phi y)=O_\phi\Psi(y)$. On a cosine and sine pair $O_\phi$ rotates by $k\phi$. The verifier `verify.py` checks

$$
 \sum_j\left\|\sum_{i:j(i)=j}O_{\phi_i}^\top A_i^\top/D
           -w_j\Lambda\Psi(p_j)\right\|_1<10^{-10},
 \qquad \sum_i\|A_i/D\|_2<4.
$$ (eq-grothendieck-lower-bounds-log-meridian)

In the expectation of $f(Rx_i')A_i b_R/D$ change variables to $R'=RZ_{\phi_i}$. It has the same conditional law and $b_R=O_{\phi_i} b_{R'}$ by substitution. The combined coefficient errors in [](#eq-grothendieck-lower-bounds-log-meridian) therefore give

$$
 Q_u[f S_u]\le10^{-10}+\mathbb E_R\sum_i |A_i b_R|/D.
$$ (eq-grothendieck-lower-bounds-log-row-average)

The bounds returned in [](#eq-grothendieck-lower-bounds-log-meridian) are below $1.663\cdot10^{-12}$ and $3.105$, respectively.

## The cone and the exceptional directions

Write $z=(b_R)_0$, $v=((b_R)_1,(b_R)_{56})$ and $C=693\,080\,680\,000\,000$. We use the following computational lemma, proved in the next sections.

**Cone lemma.** For any odd sign $g$ and any rotation $R$, with $h=T_{200}*g$ and $b_R$ as above,

$$
 z\ge0.585,\quad \|v\|_2\le0.101z
 \quad\Longrightarrow\quad\sum_i |A_i b_R|\le C.
$$ (eq-grothendieck-lower-bounds-log-cone)

If $\xi\ge0.995$, then $|z|=r\|m(g)\|\xi>0.585$ and
$\|v\|_2/|z|=\sqrt{1-\xi^2}/\xi<0.101$. Apply [](#eq-grothendieck-lower-bounds-log-cone) to $g$ or $-g$ in [](#eq-grothendieck-lower-bounds-log-row-average) to obtain the bound $G_*=C/D+10^{-10}$.

### Positivity on the exceptional set

For any axis $u$ let $R_s P=T_{70}*P$. Since $T_{70}$ is nonnegative of degree 138 and $Q_u$ is exact through degree 139,

$$
 Q_u |R_s F_g|\le Q_u R_s|F_g|=\int |F_g|\,d\sigma\le M.
$$

Set $\beta=0.982$. By Cauchy–Schwarz and exactness of $Q_u$ on the square of a degree-13 polynomial,

$$
 Q_u[f S_u]\le\beta M+\|S_u-\beta R_s F_g\|_2.
$$

The residual has degree-one multipliers on $h_1$ given by

$$
 A=\rho+\kappa-\alpha\beta s\quad\text{along }u,\qquad
 B=\rho-\alpha\beta s\quad\text{perpendicular to }u.
$$

The scalar checks give $0<A<-B$. For $l\in\mathcal L$ its multiplier on $g_l$ has absolute value $|c_l\mu_l(200)(1-\beta\mu_l(70))|$, at most

$$
 d=\max_{l\in\mathcal L}|c_l|\left(1-\beta+\tfrac12\beta l(l+1)(1-s)\right).
$$

Put $T=\|m(g)\|^2\in[0.588^2,3/4]$. By orthogonality the squared residual is at most

$$
 T r^2\left(A^2+(B^2-A^2)(1-\xi^2)\right)+(1-T)d^2
 \le c_0+c_1(1-\xi^2),
$$

where

$$
 c_0=\max_{T\in\{0.588^2,3/4\}}(T r^2 A^2+(1-T)d^2),\qquad
 c_1=\tfrac34 r^2(B^2-A^2).
$$

## Averaging the two ranges

The density of $\xi$ on $[0,1]$ is $K$ because $K$ is even. Put

$$
 p=\int_0^{0.995} K(t)\,dt,\qquad
 q=\int_0^{0.995} (1-t^2)K(t)\,dt.
$$

Cauchy–Schwarz on the exceptional set bounds its integrated residual by $\sqrt{p(c_0p+c_1q)}$. By [](#eq-grothendieck-lower-bounds-log-axis), for the large-moment pairs we get

$$
 \mathcal B(f,g)\le (1-p)G_*+\beta p M+\sqrt{p(c_0p+c_1q)}.
$$

The small-moment pairs give at most $0.693\alpha r$. Taking the supremum and isolating $M$ in the second alternative gives

$$
 \frac{M}{\alpha r}\le
 \max\left\{0.693,\
 \frac{(1-p)G_*+\sqrt{p(c_0p+c_1q)}}{(1-\beta p)\alpha r}\right\}<U.
$$ (eq-grothendieck-lower-bounds-log-average)

This argument does not require the supremum to be attained.

### Checking the scalar comparison

The table gives approximations to the quantities in the proof. The program `cone.py` uses rational enclosures throughout the comparisons.

| Quantity | Approximation | Quantity | Approximation |
|:---|---:|:---|---:|
| $r$ | 0.99992807128507 | $s$ | 0.99941828597358 |
| $m_2$ | 0.99870721806143 | $\alpha$ | 0.99999091096926 |
| $p$ | 0.00063115489637 | $q$ | 0.00003127520498 |
| $c_0$ | 0.00031392783756 | $c_1$ | 0.00172155843940 |
| Residual integral bound | 0.00001261102281 | Second term | 0.69314157643268 |

The program expands the unnormalized square for $K$ using integer coefficients after scaling its square root by $2^{68}$. Direct integration of each monomial gives $m_2,p,q$ exactly. The normalization is cross-checked by Legendre orthogonality. Brackets for $r,s$ give outward bounds on $\alpha,A,B,d,c_0,c_1$. The last square root is bounded above by a rational in units of $10^{-35}$ and checked by squaring.

```{prf:lemma} Eliminating the exceptional contribution
:label: lem-grothendieck-lower-bounds-kernel-endpoint

Let $P,M,p,e$ be real numbers with

$$
\begin{gathered}
 P\ge0.99991898290808,\qquad e\le0.00001261102281,\\
 0.00063115489637\le p\le0.00063115489638.
\end{gathered}
$$

If $M\le\max\{0.693P,(1-p)G_*+0.982pM+e\}$, then $M<UP$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-kernel-endpoint)
:nonumber:

Write $p_-,p_+$ for the two endpoints of the interval for $p$ and
$P_-,e_+$ for the displayed lower and upper bounds. The first term
is strictly below $UP$. If $M\ge UP$, the second would imply

$$
 (1-0.982p_+)UP_-\le(1-p_-)G_*+e_+.
$$

Direct rational comparison gives the reverse strict inequality.
```

The calculation in `cone.py` checks all four enclosures with
$P=\alpha r$ and $e$ the rounded upper bound for $\sqrt{p(c_0p+c_1q)}$.

Finally let $L=2\sum_{j=0}^{23}3^{-2j-1}/(2j+1)$. The positive series for $2\operatorname{arctanh}(1/3)$ gives $L<\ln2$. The code verifies

$$
 U<\frac1{1.44270670523}<L,\qquad 1.44270670523-1/L>0.00001166434.
$$

Together with [](#eq-grothendieck-lower-bounds-log-grid), this proves the claimed lower bound once [](#eq-grothendieck-lower-bounds-log-cone) is established.

## Two representations of the same moment vector

We turn to the cone lemma. For $m\in\{80,206\}$ use the half rule with $m^2$ points $y_j$ and weights $v_j$ defined before [](#eq-grothendieck-lower-bounds-log-grid). Set

$$
 \gamma_j^{(m)}=(T_{m-6}*g)(Ry_j),\qquad
 V_{jk}^{(m)}=v_j\Psi_k(y_j)
 \frac{\mu_{l(k)}(200)}{\mu_{l(k)}(m-6)},
$$

where $l(k)$ is the degree of coordinate $k$. The multipliers in the denominators are positive by the verified brackets. Then

$$
 b_R=(V^{(m)})^\top\gamma^{(m)},\qquad |\gamma_j^{(m)}|\le1.
$$ (eq-grothendieck-lower-bounds-log-moments)

In fact the rotated filtered function is odd, bounded by one and of degree at most $2m-14$. Multiplying by $\Psi_k$ produces an even polynomial of degree at most $2m-1$, so the rule is exact. The ratio of multipliers converts its coefficient to the one for $T_{200}*g$. Rotation commutes with these convolutions. In particular [](#eq-grothendieck-lower-bounds-log-moments) applies with the same $b_R$ in both rules, although the two lists $\gamma^{(m)}$ may differ.

### Why checking prefixes suffices

The file `order.txt` gives 142 lines in a cyclic order. Each line contains a distinct original row number $i$ in the range $0,\ldots,141$, a positive integer $c_i'$ and an integer row $W_i$ of length 105. The program `table.py` verifies the permutation and

$$
 \sum_i c_i'=C,\qquad \sum_i W_i=0,\qquad
 \max_{i,\pm}\|W_i\pm A_i\|_1\le D.
$$

Suppose [](#eq-grothendieck-lower-bounds-log-cone) fails at $b_R$. Choose signs $a_i$ realizing $\sum_i|A_i b_R|$. The numbers

$$
 (W_i+a_i A_i)b_R-c_i'
$$

have strictly positive total. The following lemma applies to this sequence.

```{prf:lemma} A cyclic start with strictly positive prefixes
:label: lem-grothendieck-lower-bounds-cyclic-prefix

If $n>0$ and $\sum_{j=0}^{n-1}x_j>0$, there is an $s\in\{0,\ldots,n-1\}$
such that for every $1\le k\le n$,

$$
  \sum_{j=0}^{k-1}x_{(s+j)\bmod n}>0 .
$$

```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-cyclic-prefix)
:nonumber:

Take the last minimum of the running sums, including the initial zero and
excluding the total. Start immediately after that minimum. Each subsequent
running sum up to the total is strictly larger. After wrapping around,
the partial sum is the positive total plus a nonnegative difference.
```

For each of 142 possible starts we therefore branch over the two signs at each row. At a prefix of length $k$, write $I_k$ for its set of rows. A necessary condition for this start to witness a violation is

$$
 \sum_{i\in I_k}(W_i+a_i A_i)b_R>\sum_{i\in I_k}c_i'.
$$ (eq-grothendieck-lower-bounds-log-prefix)

A failed necessary condition eliminates every extension of that prefix for this start. The next section gives exact integer tests of [](#eq-grothendieck-lower-bounds-log-prefix).

## Eliminating prefixes on 6,400 points

Use $V=V^{(80)}$, $\gamma=\gamma^{(80)}$, $S=2^{36}$ and $L_*=4096$. Construct a rational approximation $\widehat V$ with denominator $D$ and coordinate errors at most $4/D$. Permuting all search tables in the same point order preserves each norm. Round the following rows coordinatewise to nearest integers, resolving ties upwards.

$$
 R_i^\pm=\operatorname{round}\big((S/D)(W_i\pm A_i)\widehat V^\top\big),
 \qquad
 P_j=\operatorname{round}\big((S/L_*)\widehat V_{:,j}^\top\big),\quad j=0,1,56.
$$

Each rounded row differs in $\ell_1$ from the expression with exact $V$ before rounding by at most

$$
 E=6400/2+4=3204.
$$

Indeed the rounding costs at most half a unit per entry. Using $\|(W_i\pm A_i)/D\|_1\le1$, the input error costs at most $4S\cdot6400/D<4$. The $P_j$ have a smaller input error.

### Integer tests

Let $F=\sum_{i\in I_k}R_i^{a_i}$ and

$$
 c_*=\left\lfloor (S/D)\sum_{i\in I_k} c_i'\right\rfloor-kE.
$$

By [](#eq-grothendieck-lower-bounds-log-moments) and [](#eq-grothendieck-lower-bounds-log-prefix), $F\gamma>c_*$, so $\|F\|_1>c_*$ is necessary. A further test uses integers $h',u',w',q'$ satisfying

$$
 h'\ge q'\ge0,\qquad 10^6(h'-q')^2\ge10201((u')^2+(w')^2).
$$

The same test works for real coefficients.

```{prf:lemma} An inequality for eliminating a prefix
:label: lem-grothendieck-lower-bounds-priced-prefix

Let $z\ge0.585$, $v_1^2+v_2^2\le(0.101z)^2$ and let $h',u',w',q'$ satisfy the
two preceding constraints. Suppose $\|\gamma\|_\infty\le1$, $F\gamma>c$,
and $Z\gamma,X\gamma,Y\gamma$ each approximate $Lz,Lv_1,Lv_2$,
respectively, to absolute error at most $E$, for $L\ge0$. Then

$$
\begin{aligned}
 \|F+h'Z+u'X+w'Y\|_1
 &>c+0.585q'L\\
 &\quad -(h'+|u'|+|w'|)E.
\end{aligned}
$$

```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-priced-prefix)
:nonumber:

Cauchy–Schwarz gives $u'v_1+w'v_2\ge-(h'-q')z$. Add $h'z$,
multiply by $L$, add $F\gamma>c$ and deduct the three rounding
errors. The resulting linear functional at $\gamma$ is bounded
by its row one-norm.
```

Take $Z=P_0$, $X=P_1$, $Y=P_{56}$, $L=S/L_*$ and $c=c_*$. Rounding
the positive term down gives the necessary test

$$
 \begin{aligned}
 \|F+h'P_0+u'P_1+w'P_{56}\|_1
 &>c_*+\lfloor 0.585 q'S/L_*\rfloor\\
 &\quad -(h'+|u'|+|w'|)E .
 \end{aligned}
$$ (eq-grothendieck-lower-bounds-log-price)

Failure of either strict test prunes the prefix. Floating point only proposes multipliers and decides which tests to try. Each pruning decision uses integers and requires a valid multiplier. Skipping a test retains the branch.

The exhaustive search descends on both signs at each surviving internal node with no depth or time cutoff. At depth 142 it records the signing in the original row order. Every possible violation must appear in this list for at least one start.

## Checking the remaining signs on 42,436 points

Use [](#eq-grothendieck-lower-bounds-log-moments) at $m=206$, where the multiplier ratios are one. Take the integer table $Y$ with $|Y_{jk}/D-v_j\Psi_k(y_j)|\le1/D$ and set

$$
 G_{ij}=\left\lfloor A_iY_j^\top/D+1/2\right\rfloor .
$$

For each surviving signing $a$, two successive rounding estimates give

$$
 \sum_i a_i A_i b_R
 \ \le\ \|a^\top G\|_1+(4\cdot11+71)\,42436.
$$ (eq-grothendieck-lower-bounds-log-fine)

Indeed the error in the 105 coordinates of $b_R$ has Euclidean norm at most $\sqrt{105}\cdot42436/D$. Apply [](#eq-grothendieck-lower-bounds-log-meridian) and $\sqrt{105}<11$. Rounding the entries of $G$ costs at most $142/2$ per column. Finally, $|\gamma_j^{(206)}|\le1$ bounds the linear functional by its $\ell_1$ norm.

### Results of the exhaustive check

| Quantity | Value |
|:---|---:|
| Cyclic starts completed | 142 of 142 |
| Internal nodes visited | 2,689,647,213 |
| Surviving leaves with repetitions | 1,304,846 |
| Distinct surviving signings | 30,192 |
| Largest $\lVert a^\top G\rVert_1$ among those signings | 693,080,427,878,012 |
| Allowed integer score | 693,080,670,000,000 |
| Rounding allowance in [](#eq-grothendieck-lower-bounds-log-fine) | 4,880,140 |

The allowed integer score plus the rounding allowance is strictly below $C$. Thus [](#eq-grothendieck-lower-bounds-log-fine) contradicts the assumed violation for every possible surviving signing. This proves [](#eq-grothendieck-lower-bounds-log-cone) and completes the proof of [](#eq-grothendieck-lower-bounds-log-average).

### How the last check works

In each `start` file a record is three little-endian 64-bit words. Bit $i$ is one for a negative sign at original row $i$, and unused bits are zero. The program `end.cpp` sorts the records, removes duplicates and processes the matrix in blocks of 256 columns. It starts with the all-positive column sums and adds or subtracts twice each row whose sign changes. It computes the norm anew for each record and checks the 15 largest scores by direct summation. The magnitude bound $|G_{ij}|\le6\cdot10^9$ gives $142\cdot42436\cdot 6\cdot10^9<2^{63}$.

The second check `independent.py` reproduced the same maximum and maximizing signing using a different summation order. For each block of eight rows it tabulates all signed sums, then indexes them by bytes of each mask. The last group has six rows. This check is independent of the order of the records.

## Directed arithmetic and implementation details

### Generating the tables

Intervals in `basis.py` have integer endpoints in units of $10^{-375}$ and round outwards, including integer square roots. Newton steps propose roots. The proof checks opposite polynomial signs at the two endpoints, disjoint ordered brackets and the required root count. Parity supplies the other Gauss nodes. At a zero $x$ of $P_n$ the ordinary Gauss weight is $2(1-x^2)/(nP_{n-1}(x))^2$.

The interior cosines $\cos(k\pi/m)$ for $0<k<m$ are the descending roots of $U_{m-1}$. The central root is zero. Positive square roots give the sines on this interval, and antipodes complete the rule. Higher frequencies use complex multiplication. The code evaluates differentiated Legendre polynomials from their binomial coefficients.

For both grids each weighted latitude factor and each trigonometric factor is approximated within $10^{-18}$. Both magnitudes are at most $1+2\cdot10^{-18}$ by direct checks. After rounding their product to the nearest $1/D$, the error is less than $1/D$. For $m=80$ we also approximate each multiplier ratio within $1/D$. The ratios lie in $(0,2)$ and the rounded weighted coordinates before rescaling have magnitude below one. Rounding the product once more gives the stated $4/D$ error.

To compute $\mu_l(m-6)$, `table.py` applies the full order-$m$ Gauss rule to the unnormalized filter times $P_l$ and divides by the computed mass. The degree is at most $2m-1$. The quotient at each node has a verified nonzero denominator. The permutation in `columns.bin` is checked to be a bijection. It was generated by `default_rng(550).permutation(6400)` in NumPy.

### Integer ranges

For $G$, `verify.py` splits entries of $A,Y$ into quotient and remainder in base $10^7$. It forms the three powers of the base separately in the dot products, propagating carries by floor division. Each part of a factor has magnitude at most $10^7$ and $3\cdot105\cdot10^{14}<2^{63}$. Since $D=10(10^7)^2$, adding five to the high part and dividing down by ten implements the required rounding even for negative entries.

The coarse rows and multipliers use arbitrary-precision integers before conversion. Costs are positive and total $C$. The prefix threshold multiplies by $S$ in signed 128-bit arithmetic before division by $D$. All subsequent scalar operations in the pruning comparisons fit signed 64 bits, with $q'\le1300$ and $h'+|u'|+|w'|\le3072$. Each of the three integer price rows has $\ell_1$ norm below $2^{25}$, which also bounds the signed sums used to suggest prices.

## Auditing the two computations

### Cyclic search

For each coarse column $j$, let

$$
 b_j^*=\sum_i\max(|R_{i,j}^+|,|R_{i,j}^-|)
 +3072\max_{k\in\{0,1,56\}}|P_{k,j}|.
$$

The optimized program `cover.cpp` checks that every $b_j^*$ is below $2^{31}-1$. This covers all intermediate signed fields, including products and partial sums when adding prices. It accumulates absolute values separately in 128 lanes. The largest sum of $b_j^*$ over a residue class modulo 128 is $3\,454\,569\,241<2^{32}$. Thus the 32-bit modular additions compute the exact unsigned sums. They are widened as unsigned values before the final reduction.

The program `plain.cpp` supplies another implementation with ordinary loops and 64-bit norm sums. It carries the selected mask down the recursion and forms each cost threshold from the current prefix. Both implementations try the zero price first and optionally use prices from signed moment sums. For clarity the search can be summarized as follows.

```text
for each start i in 0..141
    visit(i, length = 0, field = 0, cost = 0, mask = empty)

visit(i, length, field, cost, mask)
    if length == 142
        record mask and return
    for a in [+1, -1]
        new_field = field + row(i,a)
        new_cost = cost + budget(i)
        if zero-price test fails then continue
        if any valid price rules out the prefix then continue
        visit((i+1) mod 142, length+1, new_field, new_cost,
              mask with original row i assigned sign a)
```

### Entry oracle for the finite matrix

The optional `witness.py` brackets individual roots by counting sign variations of the consecutive Legendre or Chebyshev polynomials at rational endpoints. Interlacing gives the number of roots above the endpoint. To evaluate the filter moments, use the identity

$$
 (t-r_n)^2 T_n(t)=(1-r_n^2)P_n(t)^2.
$$

Indeed the Gauss rule of order $n$ integrates the squared quotient exactly, with only the node $r_n$ contributing. Its integral for $dt/2$ is $1/(1-r_n^2)$. Starting with moments $1,r_n$, the displayed identity generates the next moments. Integrals of $t^j P_n(t)^2$ follow by repeated multiplication of $P_n$ by $t$ in the Legendre basis. This gives a second method for the filter multipliers used in [](#eq-grothendieck-lower-bounds-log-grid).

(kg3-log-replay)=
## Reproduction

Extract the [certificate archive](certificate-k3-log/verification.zip) to a writable directory. The verification environment used here was little-endian Linux x86-64, Python 3.12.14, NumPy 2.3.5, GNU C++ 14.2 with OpenMP, and GNU coreutils. Keep assertions enabled. No optimizer, solver or network access is required for verification.

### Complete replay

```bash
bash replay.sh 4
```

The argument selects the number of threads. The script verifies `SHA256SUMS` and performs the following checks.

1. `cone.py` checks the polygon inequality, the infinite tail, tilt integrals, exceptional directions, final rational comparisons and the finite witness root sign.
2. `verify.py` checks [](#eq-grothendieck-lower-bounds-log-meridian) and reconstructs `game142.bin`, a row-major array of signed little-endian 64-bit integers. `table.py` builds `test80.bin` for pruning. The two hashes are in `GENERATED`.
3. The script selects `cover.cpp` on AVX-512F machines or `plain.cpp` otherwise. It recomputes all 142 starts in a fresh directory. `audit.py` checks coverage and file lengths and compares the surviving sign lists with the reference run.
4. `end.cpp` scores every distinct signing in the new output on the fine grid. The script stops on any unresolved signing.

The optimized search took about 35 minutes using four threads on an AMD EPYC 9V74 processor. Hardware and floating-point proposals can affect run time and the list of leaves. The logical requirement is that all starts finish and all resulting leaves pass.

### Additional checks

```bash
bash replay.sh 4 quick
python3 -B independent.py reference
python3 -B extras.py
python3 -B witness.py 0 809999
```

The quick mode regenerates both tables and scores the archived leaves. **It skips the exhaustive prefix search** and is insufficient on its own. The second command rechecks the archived scores by integer lookup tables. To apply it to a fresh replay, give the printed run directory instead of `reference`. The third command repeats the finite polygon maxima without symmetry reduction and checks the integer tables using arbitrary-precision dot products. The last command prints enclosures for a selected entry of [](#eq-grothendieck-lower-bounds-log-grid) at $m=900$ and its two vectors, with zero-based indices.

Use `bash replay.sh 4 plain` to force the alternative implementation. On the test system this second implementation was cross-checked on start 20, matching the optimized program on 15,594,085 internal nodes and all 6,819 output records. The full search used `cover.cpp`. The numerical discovery scripts and their separate instructions are in `search/`. The [formal scope](index.md#formal-scope) distinguishes the Lean implications from the analytic and computational inputs.
