---
title: 'The Rank of 3×3 Matrix Multiplication over 𝔽₂ and 𝔽₃ Is 23'
---

```{include} ../_generated/provenance/matmul-rank23.md
```

Consider the product $C=AB$ of two $3\times3$ matrices over a field $F$. Number the entries of $A,B,C$ from $1$ to $9$ in row order, so the entry in row $a$, column $b$ has index $3(a-1)+b$. Matrix multiplication is a bilinear map with a $9\times9\times9$ tensor $T$ given by

$$
\begin{equation*}
C_k=\sum_{i,j=1}^9 T_{ijk}A_iB_j.
\end{equation*}
$$

The rank of $T$ over $F$ is the least $r$ for which there are matrices $U,V,W\in F^{r\times9}$ satisfying

$$
\begin{equation*}
T_{ijk}=\sum_{q=1}^r U_{qi}V_{qj}W_{qk}.
\end{equation*}
$$

Row $q$ gives one product $m_q=(\sum_i U_{qi}A_i)(\sum_j V_{qj}B_j)$. The output entries are $C_k=\sum_q W_{qk}m_q$.

We determine the rank for the two smallest fields.

::::{prf:theorem}
:label: thm-binary-matmul-rank23

The rank of $3\times3$ matrix multiplication over $\mathbb{F}_2$ is $23$.

::::

::::{prf:theorem}
:label: thm-ternary-matmul-rank23

The rank of $3\times3$ matrix multiplication over $\mathbb{F}_3$ is $23$.

::::

Let $D$ be the least common denominator of the entries of $U,V,W$ in a rational decomposition. For any prime $p\nmid D$, reduction modulo $p$ gives a decomposition over $\mathbb{F}_p$ with at most as many terms. In particular, [](#thm-binary-matmul-rank23) rules out decompositions of length at most $22$ over $\mathbb{Z}$. For $4\times4$ matrix multiplication, two levels of Strassen's algorithm [@strassen1969gaussian] give the best known upper bound of $49$ over $\mathbb{Z}$. @dumas2025noncommutative found a $48$-term decomposition over $\mathbb{Z}[1/2]$ that also works over $\mathbb{F}_3$. For $3\times3$ matrices, [](#thm-ternary-matmul-rank23) shows that allowing division by $2$ cannot reduce the number of products below $23$.

## Previous bounds

@laderman1976noncommutative gave a bilinear algorithm with $23$ products over the integers.

| Lower bound | Field | Reference |
| ---: | :--- | :--- |
| $17$ | Any | @brockett1978optimal |
| $18$ | Any | @blaser1999lower |
| $19$ | Any | @blaser2003complexity |
| $20$ | $\mathbb{F}_2$ | @wang2026automated |
| $21$ | $\mathbb{F}_2$ | @wang2026lower and, independently, @yang2026structural |
| $21$ | Any | @ivanov2026lower |
| $22$ | $\mathbb{F}_2$ | @rudich2026lower |
| $23$ | $\mathbb{F}_2$ | @tomar2026rank and [this work](#thm-binary-matmul-rank23) |
| $23$ | $\mathbb{F}_3$ | [This work](#thm-ternary-matmul-rank23) |

The first bound in the table is $2n^2-1$ at $n=3$. The bound of $19$ stood for more than two decades. The proofs listed for $\mathbb{F}_2$ share a key observation. If multiplication restricted to a subspace $H$ of first inputs has rank at least $s$, then at most $r-s$ rows of $U$ can vanish on $H$. @wang2026automated organized these restrictions into $496$ equivalence classes. @tomar2026rank used the resulting constraints to list the possible first factors of a decomposition of length $22$ up to symmetry and ruled out every completion.

In September 2026, we obtained an analytical proof of the lower bound of 22 over $\mathbb{F}_2$. Here we develop this approach further to establish the sharp lower bound of 23 over $\mathbb{F}_2$ and $\mathbb{F}_3$.

Elaboration and kernel checking of Tomar's Lean proof of the lower bound over $\mathbb{F}_2$ took $529\,504$ CPU-hours [@tomar2026kernel; @tomar2026optimal, Table 3]. With Mathlib precompiled, we estimate that building our Lean proof of [](#thm-binary-matmul-rank23) took $0.33$ CPU-hours. A clean build of our proof of [](#thm-ternary-matmul-rank23) took $0.80$ CPU-hours. The measurements used different hardware and exclude certificate generation and proof development.

## Upper bound

The decomposition of @laderman1976noncommutative over $\mathbb{Z}$ is

$$
\begin{equation*}
\footnotesize\begin{aligned}
U^\mathrm{T}&=\left(\quad\begin{matrix}
 1& 1& 0&\mathllap{-}1& 0& 1&\mathllap{-}1&\mathllap{-}1& 0& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0 \\
 1& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0& 0 \\
 1& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0&\mathllap{-}1& 1& 1& 0&\mathllap{-}1& 1& 0& 0& 0& 0& 0& 0 \\
\mathllap{-}1&\mathllap{-}1& 0& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0 \\
\mathllap{-}1& 0& 1& 1& 1& 0& 0& 0& 0&\mathllap{-}1& 0& 0& 0& 0& 0& 1& 0& 1& 0& 0& 0& 0& 0 \\
 0& 0& 0& 0& 0& 0& 0& 0& 0&\mathllap{-}1& 0& 0& 0& 0& 0& 1&\mathllap{-}1& 1& 0& 1& 0& 0& 0 \\
 0& 0& 0& 0& 0& 0& 1& 1& 1&\mathllap{-}1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0 \\
\mathllap{-}1& 0& 0& 0& 0& 0& 1& 0& 1&\mathllap{-}1& 1& 1& 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 0 \\
\mathllap{-}1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1&\mathllap{-}1& 0& 1& 0& 0& 0& 0& 0& 0& 0& 1
\end{matrix}\,\right), \\[16pt]
V^\mathrm{T}&=\left(\quad\begin{matrix}
 0& 0&\mathllap{-}1& 1&\mathllap{-}1& 1& 1& 0&\mathllap{-}1& 0&\mathllap{-}1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0 \\
 0&\mathllap{-}1& 1&\mathllap{-}1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0 \\
 0& 0& 0& 0& 0& 0&\mathllap{-}1& 1& 1& 0& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0 \\
 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0& 0 \\
 1& 1&\mathllap{-}1& 1& 0& 0& 0& 0& 0& 0&\mathllap{-}1& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0 \\
 0& 0&\mathllap{-}1& 0& 0& 0& 1&\mathllap{-}1& 0& 1&\mathllap{-}1& 0& 0& 0& 0& 1& 1& 0& 0& 0& 0& 0& 0 \\
 0& 0&\mathllap{-}1& 0& 0& 0& 0& 0& 0& 0&\mathllap{-}1& 1& 0& 1&\mathllap{-}1& 1& 0&\mathllap{-}1& 0& 0& 0& 0& 0 \\
 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1&\mathllap{-}1&\mathllap{-}1& 0& 1& 0& 0& 0& 0& 1& 0& 0& 0 \\
 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0&\mathllap{-}1&\mathllap{-}1& 1& 0& 0& 0& 0& 1
\end{matrix}\,\right), \\[16pt]
W^\mathrm{T}&=\left(\quad\begin{matrix}
 0& 0& 0& 0& 0& 1& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0& 0& 1& 0& 0& 0& 0 \\
 1& 0& 0& 1& 1& 1& 0& 0& 0& 0& 0& 1& 0& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0 \\
 0& 0& 0& 0& 0& 1& 1& 0& 1& 1& 0& 0& 0& 1& 0& 1& 0& 1& 0& 0& 0& 0& 0 \\
 0& 1& 1& 1& 0& 1& 0& 0& 0& 0& 0& 0& 0& 1& 0& 1& 1& 0& 0& 0& 0& 0& 0 \\
 0& 1& 0& 1& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 0& 0 \\
 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 0& 1& 1& 1& 0& 0& 1& 0& 0 \\
 0& 0& 0& 0& 0& 1& 1& 1& 0& 0& 1& 1& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0 \\
 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1& 1& 1& 1& 0& 0& 0& 0& 0& 0& 1& 0 \\
 0& 0& 0& 0& 0& 1& 1& 1& 1& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 0& 1
\end{matrix}\,\right).
\end{aligned}
\end{equation*}
$$

This decomposition gives an upper bound of $23$ over any field. Each entry $-1$ becomes $1$ in $\mathbb{F}_2$ and $2$ in $\mathbb{F}_3$.

(lower-bound-f2)=
## Lower bound over $\mathbb{F}_2$

::::{prf:proof} of [](#thm-binary-matmul-rank23)
:nonumber:

Suppose that $22$ products suffice over $\mathbb{F}_2$, padding a shorter decomposition with zero terms if necessary. We outline the support reductions and give the argument that excludes the last case.

**Counting supports.** Write $U_q,V_q,W_q$ as $3\times3$ matrices and put $\alpha_q(X)=\sum_i U_{qi}X_i$, with $\beta_q$ defined similarly from $V_q$. As $X$ varies, the words $(\alpha_q(X))_{q=1}^{22}$ form a binary linear code. Write $S(X)=\{q:\alpha_q(X)=1\}$ for the support of the word corresponding to $X$. Then

$$
\begin{equation*}
XB=\sum_{q\in S(X)}\beta_q(B)W_q.
\end{equation*}
$$

The map $B\mapsto XB$ has rank $3\operatorname{rank}X$ since it acts independently on the three columns of $B$. If the selected $V_q$ and $W_q$ span spaces of dimensions $b$ and $c$, Sylvester's rank inequality gives

$$
\begin{equation*}
b,c\ge 3\operatorname{rank}X,\qquad
b+c\le |S(X)|+3\operatorname{rank}X.
\end{equation*}
$$

To find a test of small support, take a $d$-dimensional space $H$ of matrices and write $S(H)=\bigcup_{X\in H}S(X)$. Each nonzero linear form on $H$ takes the value $1$ exactly $2^{d-1}$ times, so

$$
\begin{equation*}
\sum_{X\in H}|S(X)|=2^{d-1}|S(H)|.
\end{equation*}
$$

For $H=\{uv^\mathrm{T}:v\in\mathbb F_2^3\}$ with $u\ne0$, the seven nonzero tests have total weight at most $4\cdot22=88$. Hence one rank-one test selects at most $12$ positions. If it selects $m$ positions, one of the other factors has $m$ rows in a space of dimension at most $\lfloor(m+3)/2\rfloor$.

**The support reductions.** The same counts apply to all three factors. A *block* is the six-dimensional space of matrices satisfying $Xu=0$ for a fixed $u\ne0$, or the transpose of such a space. Minimize $|S(H)|$ over four-dimensional subspaces $H$ of blocks in any factor. The key reduction gives a minimum of exactly $13$. In one direction, the ranks of the restrictions exclude supports of size at most $12$. In the other, a minimum of at least $15$ contradicts the counts for rank-one tests. In the case of $14$, the equality conditions produce four test matrices $X_i$ and a common vector $v$ for which the four $X_i v$ must be distinct, yet at most two distinct nonzero values are possible.

Consider a four-dimensional test space attaining $13$. The nine unused rows of $U$ lie in its five-dimensional annihilator. On the thirteen selected positions the output matrices span a space of dimension either $7$ or $9$. Analyzing these two cases gives the second structural step. By permuting the factors, transposing matrices as needed and changing bases, we can arrange that exactly ten of the forms $\beta_q$ vanish on every matrix $e_1v^\mathrm{T}$. Here $e_1,e_2,e_3$ are the coordinate vectors. Writing $x_q=V_q^\mathrm{T}e_1$, we have

$$
\begin{equation*}
E=\{q:x_q\ne0\},\qquad |E|=12.
\end{equation*}
$$

**Separating the outputs.** On the twelve positions in $E$ consider the two codes

$$
\begin{equation*}
\begin{aligned}
D&=\{(\alpha_q(X))_{q\in E}:Xe_1=0\},\\
K&=\{w\in\mathbb F_2^E:\ \sum_{q\in E}w_qW_q=0\}.
\end{aligned}
\end{equation*}
$$

The bound of $13$ gives $\dim D\ge3$. Otherwise four independent tests would be supported on the ten positions outside $E$. Substitution of $A=ye_1^\mathrm{T}$ and $B=e_1v^\mathrm{T}$ gives

$$
\begin{equation*}
yv^\mathrm{T}=\sum_{q\in E}(y^\mathrm{T}U_qe_1)(v^\mathrm{T}x_q)W_q.
\end{equation*}
$$

Hence the $W_q$ on $E$ span all nine output coordinates and $\dim K=12-9=3$.

When $Xe_1=0$ the product $X(e_1v^\mathrm{T})$ vanishes. Thus coordinatewise multiplication by $(v^\mathrm{T}x_q)_{q\in E}$ maps $D$ into $K$. Over $\mathbb F_2(t)$ take $v=(1,t,t^2)^\mathrm{T}$ and denote this diagonal map by $L$. Every diagonal entry is nonzero, so $\dim D=3$ and $LD=K$. Replacing $t$ by $t^2$ gives $L^2D=K$ as well. It follows that $LK=K$.

Two entries of $L$ coincide precisely when their vectors $x_q$ agree. The projection onto each group $x_q=x$ is a polynomial in $L$ by interpolation. It preserves $K$, so each relation splits into relations within the groups. Consequently the spaces

$$
\begin{equation*}
P_x=\operatorname{span}\{W_q:q\in E,\ x_q=x\}
\end{equation*}
$$

form a direct sum. The component in $P_x$ of any matrix $M$ depends only on $Mx$. Indeed, extending the formula for $yv^\mathrm{T}$ by linearity gives this component as

$$
\begin{equation*}
\sum_{q\in E:\,x_q=x} ((U_qe_1)^\mathrm{T}Mx)W_q.
\end{equation*}
$$

In particular, $M\mapsto Mx$ is injective on $P_x$, and the images at $x$ of $P_x$ and of $\sum_{y\ne x}P_y$ intersect only in zero.

**The final contradiction.** The remaining support argument uses the ten positions outside $E$. The kernel of $X\mapsto(\alpha_q(X))_{q\in E}$ on the block $Xe_1=0$ has dimension three. After a change of bases it is spanned by $e_i a_i^\mathrm{T}$ for $i=1,2,3$, where the $a_i$ are the three nonzero vectors in $e_1^\perp$. For each such test the product $e_i a_i^\mathrm{T}B$ can have an arbitrary $i$-th row and zeros elsewhere. Hence the ten output matrices outside $E$ span all nine dimensions and have a unique nonzero relation $g$.

Let $b_i$ be the nonzero vector in $e_1^\perp$ perpendicular to $a_i$. Since $(e_i a_i^\mathrm{T})(b_i t^\mathrm{T})=0$, the vector

$$
\begin{equation*}
\bigl(\alpha_q(e_i a_i^\mathrm{T})\beta_q(b_i t^\mathrm{T})\bigr)_{q\notin E}
\end{equation*}
$$

is either $0$ or $g$ for every $t\in\mathbb F_2^3$. The last support reduction shows that exactly one of the three tests can give $g$. With $V$ fixed, choose a decomposition minimizing the support of this exceptional test. Comparing the contributions from the ten positions outside $E$ with those from the twelve in $E$ gives distinct groups $x,y$ with the following properties, up to a permutation of the output rows.

- $P_x$ contains a two-dimensional space of matrices whose rows sum to zero.
- For some $z\ne0$, the matrices $(e_1+e_3)z^\mathrm{T}$ and $(e_2+e_3)z^\mathrm{T}$ belong to $P_x$ and $P_y$, respectively.

Under $M\mapsto Mx$, the two-dimensional space in $P_x$ maps injectively onto the plane $w_1+w_2+w_3=0$. Since $(e_1+e_3)z^\mathrm{T}\in P_x$ is nonzero, we have $z^\mathrm{T}x=1$. But then $(e_2+e_3)z^\mathrm{T}\in P_y$ maps to $e_2+e_3$, a nonzero vector in the same plane. This contradicts separation and proves the lower bound.

::::

(lower-bound-f3)=
## Lower bound over $\mathbb{F}_3$

::::{prf:proof} of [](#thm-ternary-matmul-rank23)
:nonumber:

Suppose that $22$ products suffice over $\mathbb{F}_3$, again allowing zero terms. We outline the reductions to a four-dimensional code and give the counting argument that excludes it.

**Counting supports.** As in the binary case, write $XY=\sum_{q=1}^{22}\alpha_q(X)\beta_q(Y)W_q$. To make the symmetry between the three factors explicit, multiply the $(a,c)$ entry by $Z_{ca}$ and sum over $a,c$. This gives

$$
\begin{equation*}
\sum_{a,b,c=1}^3 X_{ab}Y_{bc}Z_{ca}
=\sum_{q=1}^{22}\alpha_q(X)\beta_q(Y)\gamma_q(Z),
\end{equation*}
$$

where $\gamma_q(Z)=\sum_{a,c=1}^3 (W_q)_{ac}Z_{ca}$. The left-hand side is unchanged by cycling the three matrices or by reversing their order and transposing each one. Taking $Y=I$ and $Z$ a matrix unit recovers any entry of $X$. Thus $X\mapsto(\alpha_q(X))_q$ is injective, and by symmetry each of the three codes has dimension nine.

Write $S(X)=\{q:\alpha_q(X)\ne0\}$ and $w(X)=|S(X)|$. On a $d$-dimensional space $H$ we count nonzero tests up to sign. Each position in $S(H)$ contributes $3^{d-1}$ times, so

$$
\begin{equation*}
\sum_{[X]\in\mathbb P H}w(X)=3^{d-1}|S(H)|.
\end{equation*}
$$

A *pencil* is a two-dimensional space of tests. A *ruling* consists of all $uv^\mathrm{T}$ with one of $u,v$ fixed and nonzero. They have four and thirteen projective tests, respectively.

**Small weights.** For a rank-one test $X=uv^\mathrm{T}$ of weight $w$ we again have $b,c\ge3$ and $b+c\le w+3$. The selected spans of $V_q,W_q$ contain the rulings $\{vt^\mathrm{T}\}$ and $\{ut^\mathrm{T}\}$, respectively. Their annihilators therefore lie in blocks and use at most $22-w$ positions.

The main support estimates say that $3,4,5,6$ independent tests in a block need at least $11,15,17,19$ positions, respectively. They follow by bounding the rank of restricted multiplication and counting relations. For example, on the block $y^\mathrm{T}X=0$, the words $(\alpha_q(X)\gamma_q(zy^\mathrm{T}))_q$ are relations among the $V_q$ for every $z$. On the $n$ positions used by the block, the $V_q$ span all nine dimensions, so the space of relations has dimension $n-9$.

At $w=6$ each annihilator uses at most $16$ positions, so has dimension at most four. Thus $b,c\ge5$, contradicting $b+c\le9$. Similarly $w=4$ forces $b,c\ge4$ and $w=8$ forces $b,c\ge6$. This leaves $3,5,7$ below nine. We exclude them in order, each time for all decompositions of length $22$.

**Weight three.** Call a rank-one test of weight three an atom. Its selected rows on either side form a basis of a ruling. If atoms exist, comparing their supports lets us arrange that a third-factor atom $xy^\mathrm{T}$ has support meeting every first-factor atom and containing one position common to all second-factor atoms.

On the remaining nineteen positions, group the nonzero forms $z\mapsto\gamma_q(zy^\mathrm{T})$ up to scalar. They vanish at $x$, so there are at most four groups. Analyzing the relations above leaves sizes $6,5,5,3$. For the group $G$ of size six we obtain a fixed $X$ and a line $L$ such that

$$
\begin{equation*}
Y\longmapsto\sum_{q\in G}\alpha_q(X)\beta_q(Y)W_q
\end{equation*}
$$

has rank at most one after projecting columns modulo $L$. Yet two rank-one second inputs whose words on the nineteen positions are confined to $G$ force nonzero matrices with distinct one-dimensional row spaces in the projected image.

**Weight five.** Now $b=c=4$ at weight five. Each annihilator is a hyperplane of a block and uses seventeen positions. Comparing these hyperplanes yields one, say $H$ in the first factor, whose defining equation in $2\times3$ coordinates has rank two. The relations force three independent rank-one tests $X_1,X_2,X_3$ of weight five in $H$ on twelve positions. Each test uses three positions alone and shares one with each other test.

Let $P_i$ be the span of the three outputs used by $X_i$ alone and $K_i$ the common kernel line of the other two tests. The hyperplanes

$$
\begin{equation*}
D_i=\{A\in H:AK_i\subseteq\operatorname{im} X_i\}
\end{equation*}
$$

are not all equal. Comparing the twelve positions with the other five shows that the output shared by $X_i,X_j$ cannot belong to both $P_i$ and $P_j$. But for at least two indices $j$ it belongs to $P_i$ whenever $D_i\ne D_j$. These two indices must therefore have equal hyperplanes. For the third index $i$ both shared outputs then lie in $P_i$, contradicting $c=4$.

**Weight seven.** With all rank-one weights at least seven, a pencil in a ruling needs at least twelve positions. A test of weight seven forces a ruling on seventeen positions, including three disjoint sets of five, each missed by a pencil. Write $E$ for the five positions outside the ruling. In another factor, each set together with $E$ supports two rank-one tests of weight seven whose supports cover $E$. Writing this factor first, each test marks the two positions of $E$ where the output has the same column space as the test. Both lie in its support.

Different column spaces mark disjoint pairs, so there are at most two such directions. Pick a position in $E$ outside the marked pairs and one test from each set using it. Two have the same column space. They are independent since their supports intersect only in $E$. But they share the chosen position and the two marked ones, so their pencil uses at most $7+7-3=11$ positions.

**Large weights.** At weight nine or ten, $b+c\le13$ gives three independent tests in one annihilator. Taking these as first inputs, the products span six dimensions, whereas the output matrices on the remaining thirteen or fewer positions span eight. Projecting onto the six-dimensional space along two of the outputs leaves at most eleven positions. This forces a rank-one basis of the test space. Its column spaces give two or three distinct lines in a plane. In both cases relations among the projected outputs rule out eleven or fewer positions.

With rank-one weights at least eleven, every nonzero block test weighs at least ten. A rank-one test of weight eleven or twelve would leave a pencil of block tests on at most eleven positions, whereas $4\cdot10>3\cdot11$. At weight thirteen or fourteen it would leave a nonzero block test on at most nine positions.

Thus the rank-one weights are at least $15$, which in turn raises the lower bound for nonzero block tests to $12$. Since $13\cdot15>9\cdot21$, each ruling uses all $22$ positions. Its thirteen weights sum to $198$, only three above $13\cdot15$. Modulo three the weight is the quadratic form $Q(X)=\sum_q\alpha_q(X)^2$. If $Q(X)\ne0$ on a ruling, $Q(Y+tX)$ cannot vanish for all three values of $t$. Each of the nine cosets of $\langle X\rangle$ contributes at least one to the excess, which is only six counting both signs.

Hence $Q$ vanishes on rank-one tests. On a block a nonzero $Q$ would then be a multiple of a $2\times2$ minor after a change of bases. A moment estimate excludes this. For $t=44-3w$ the sum of $t^3+3t^2-24t-176$ over the $729$ block tests is nonnegative by character orthogonality. But $216$ tests have $Q=2$ and the restrictions on the coordinate forms give $\sum_{Q=0}t\le0$. Bounding the cubic in each residue class for $12\le w\le22$ and adding the zero test gives an upper bound of $-5832$. Polarizing on pairs of matrix units now shows that all three codes are self-orthogonal.

**A four-dimensional code.** For $y\ne0$ consider the ruling $R$ of first inputs $xy^\mathrm{T}$ and the block $y^\mathrm{T}Y=0$ of second inputs. Write $N$ for the third code. Since $XY=0$, the words $(\alpha_q(X)\beta_q(Y))_q$ lie in $N^\perp$. Modulo $N$ they give maps $B_X$ from the block to the four-dimensional space $N^\perp/N$. For the induced dot product we have

$$
\begin{equation*}
(B_X(Y),B_{X'}(Y'))=(B_{X'}(Y),B_X(Y')).
\end{equation*}
$$

Thus $B_{X'}$ maps $\ker B_X$ into $(\operatorname{im}B_X)^\perp$. A weight count bounds the dimension of the common kernel by one. This excludes rank four, which would give a two-dimensional common kernel. Since $\dim R=3$, the maximum rank is at least two. The pairing then gives a four-dimensional subspace on which every $B_X(Y)$ is isotropic. For a map of maximum rank take its kernel at rank two and the inverse image of the line perpendicular to its image at rank three. Write $D$ for the resulting code of second inputs.

**The final contradiction.** The zero set $Z$ of a nonzero word of $D$ has size $1,4,7$ or $10$ by self-orthogonality and the weight bound of $12$. Isotropy gives $3\mid |S(X)\cap Z|$ for every $X\in R$. Regard the $22$ evaluation forms on $R$ as points of the projective plane. The positions missed by a projective test are those on a line. Thus every line contains at most seven positions and meets $Z$ in a number congruent to one modulo three. No point occurs more than twice, since the four projective tests vanishing there use at least $4\cdot15/3=20$ positions.

Since every line meets $Z$, we cannot have $|Z|=1$. At size four or seven a double point in $Z$ would require at least four positions of $Z$ on each line through it, hence at least ten in all. So the points of $Z$ are distinct and every pair lies on a line containing exactly four of them. Seven is impossible since $\binom{7}{2}$ is not divisible by $\binom{4}{2}$. Thus the weights in $D$ are $12$ and $18$, and the four zeros at weight $18$ are collinear.

For a $d$-dimensional subspace of $D$ using $n$ positions, let $e$ count its projective words of weight $18$. Then

$$
\begin{equation*}
12(3^d-1)/2+6e=3^{d-1}n.
\end{equation*}
$$

In particular $n$ is even. A three-dimensional subspace needs at least $18$ positions. Neither it nor $D$ can use exactly $20$. Otherwise $e$ is $4$ or $10$, respectively. These words have two fixed zeros, so all their zeros lie on one line. Any two span a pencil using at least $(18+18+12+12)/3=20$ positions. Thus their other two zeros are disjoint, requiring at least $2+2\cdot4=10$ positions on that line.

Taking the kernel of any active coordinate on $D$ leaves three dimensions on fewer positions. Hence $D$ uses $22$ positions and each such kernel uses $18$. The formula gives $19$ projective words of weight $18$ in $D$ and just one in each kernel. Counting their zeros by words gives $4\cdot19=76$, while counting by positions gives $22$, a contradiction.

::::

---

[License](LICENSE.txt) · [Source notices](NOTICE.txt)

```{include} ../_generated/verification/matmul-rank23.md
```
