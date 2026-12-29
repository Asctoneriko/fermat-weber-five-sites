# Two arithmetic descents for the quartic obstruction

The proof that the octic has no quartic divisor uses two arithmetic facts. They enter at different steps.

| Lean theorem | Statement over $\mathbb Q$ | Where it enters |
|---|---|---|
| `FW.E0_points` | $y^2=x(x^2-7x+16)$ implies $x=0$ or $x=4$ | The matrix pencil has only two possible values of $p^2+q^2$. |
| `FW.quartic_E1` | $W^2=1+22u^2+25u^4$ implies $u=0$ | The middle section product would give a solution with $u\ne0$. |

Both proofs descend on integers. They need no finite generation, torsion classification, or choice of a rational base point on the original intersection of quadrics. The second statement concerns the particular quartic used by the coefficient argument. It makes no claim about all rational points of an auxiliary elliptic curve.

All file names below are relative to the project root. Letters used within each descent are local.

## Integral factorization used in both proofs

The common lemmas are in `Proofs/Descent.lean`. If $W^2=T^2-4D$ with $T,W,D$ integral, then $T,W$ have the same parity. Thus

$$
X=(T+W)/2,\qquad Y=(T-W)/2
$$

are integers with sum $T$, difference $W$, and product $D$. This is `FW.Descent.roots`. When a rational square equals an integer, `FW.Descent.rat_root` supplies an integral square root. In particular, clearing the denominator of a rational parameter in a quartic gives a genuine integral square.

Suppose that $n\ne0$, $XY=\beta n^4$ and $\gcd(X+Y,n)=1$. Then `FW.Descent.split_fourth` yields

$$
n=rs,\qquad \gcd(r,s)=1,\qquad
X=d r^4,\quad Y=e s^4,\quad de=\beta.
$$

Indeed, take $r=\gcd(n,X)$ and $s=n/r$. Bézout and $n\mid XY$ give $n\mid rY$, so $s\mid Y$. Coprimality of the sum with $n$ gives $\gcd(r,Y)=\gcd(s,X)=1$. Now $r^4\mid XY$ and $s^4\mid XY$ put the full fourth powers in $X$ and $Y$ respectively. Cancel $n^4$ to get $de=\beta$. The coefficients $d,e$ may be signed and need not be squarefree.

## 1. The abscissas on $E_0$

The source is `Proofs/Ezero.lean`. If $x\ne0$, positivity of $x^2-7x+16$ gives $y\ne0$. Write $y/x=m/n$ in lowest terms. Then

$$
(m^2+7n^2)x=(x^2+16)n^2.
$$

The square of $2xn^2-(m^2+7n^2)$ gives the integral relation

$$
W^2=(m^2+7n^2)^2-64n^4
    =m^4+14m^2n^2-15n^4. \tag{1}
$$

The theorem `FW.Ezero.quartic` proves $m^2=n^2$ for every primitive solution of (1) with $n\ne0$. This forces $(x-4)^2n^2=0$. To prove the quartic theorem, assume $m^2\ne n^2$ and produce a counterexample of strictly smaller height

$$
H(m,n)=m^2+7n^2.
$$

### Factoring first at $16$ and then at $-15$

The first operation, called `second_split` in the file, uses $T=H(m,n)$ and $D=16n^4$. The integer factors are positive since their product and sum are positive. Apply the common factorization and exchange the factors if necessary so that $s$ is odd. We get

$$
rs=n,\qquad ir^4+js^4=H(m,n),\qquad ij=16,\qquad i,j>0.
$$

The choices $i=2,8$ would give, possibly after exchanging $r,s$,

$$
m^2=2r^4-7r^2s^2+8s^4.
$$

If exactly one of $r,s$ is divisible by $3$, the right side is $2\bmod 3$. If both are units modulo $3$, put $r^2=1+3a$, $s^2=1+3b$. The right side is $3\bmod 9$, impossible for a square divisible by $3$. Primitivity excludes the remaining case.

Thus $i=d^2$ with $d=1,2,4$. Set $p=dr$, $q=s$. They are nonzero and coprime, and $q$ is odd. The two identities needed for descent are

$$
(dm)^2=p^4-7p^2q^2+16q^4,\qquad
i(m^2-n^2)=(p^2-4q^2)^2.
$$

Also $q^4\le H(m,n)$ because $j\ge1$. In particular $p^2\ne4q^2$.

The next operation, `first_split`, uses $T=4p^2-14q^2$, difference $4dm$, and product $-15q^4$. Here $\gcd(T,q)=1$ since $q$ is odd and coprime to $p$. Put the positive coefficient first. With $RS=q$ and $R,S$ coprime and odd, this gives

$$
4p^2=iR^4+14R^2S^2+jS^4,\qquad ij=-15,\quad i>0.
$$

The possibilities $(i,j)=(3,-5),(15,-1)$ give $12\bmod16$ on the right, whereas $4p^2$ is $0$ or $4\bmod16$. The remaining two branches are

$$
4p^2=R^4+14R^2S^2-15S^4, \tag{2}
$$

$$
4p^2=5R^4+14R^2S^2-3S^4. \tag{3}
$$

In (2), equality $R^2=S^2$ forces $p=0$. In (3) it forces $p^2=4q^2$. Both were excluded.

### The strict height decrease

In (2) the new triple is $(R,S,2p)$. Write $N=R^2S^2$. The unequal odd squares give $N\ge9$, and each square is at most $N$. Hence

$$
H(R,S)\le8N<N^2=q^4\le H(m,n).
$$

In (3) we have $N\ge25$. Otherwise the unequal odd squares must be $1,9$ in some order. The choice $(R^2,S^2)=(1,9)$ makes the right side negative. The reverse order gives $p^2=132$, strictly between $11^2$ and $12^2$.

The key step in `next_five` is to split the quadratic

$$
(R^2-S^2)T^2-8RST-(5R^2+3S^2)
   =(vT-u)(zT-w)
$$

over the integers. Its discriminant is $(4p)^2$ by (3). For completeness, if $AT^2-BT+C$ has $AC\ne0$ and square discriminant, split $B=X+Y$ with $XY=AC$. Reduce $X/A=u/v$ and write $X=uz$, $A=vz$. Then $uY=vC$ gives $C=uw$ and $Y=vw$. This also proves the factorization when the second linear factor is imprimitive.

The two candidate heights satisfy

$$
\begin{aligned}
H(u,v)H(w,z)
&=(uw-7vz)^2+7(uz+vw)^2\\
&=144R^4+352R^2S^2+16S^4\\
&\le512N^2<N^4,
\end{aligned}
$$

since $N^2\ge625$. Choose $(a,b)$ to be a pair with $H(a,b)<N^2$. Both entries are nonzero since the leading and constant coefficients of the quadratic are nonzero. We have

$$
(R^2-S^2)a^2-8RSab-(5R^2+3S^2)b^2=0. \tag{4}
$$

If $a^2=b^2$, squaring $(R^2+S^2)b^2=-2RSab$ gives $(R^2-S^2)^2b^4=0$, a contradiction. Multiplying (4) by $a^2-5b^2$ and rearranging gives

$$
\big((a^2-5b^2)R-4abS\big)^2
=\big((a^2+7b^2)^2-64b^4\big)S^2.
$$

Since $S\ne0$, the expression in parentheses on the right is an integral square. Dividing $a,b$ by a common nonzero factor to make the pair primitive divides that square by a fourth power. The rational square root is again integral. This normalization preserves unequal squares and cannot increase height. We now have another counterexample to (1) of height strictly below $q^4\le H(m,n)$. Well-founded recursion on the natural number $H(m,n)$ rules it out.

### Application to the matrix pencil

In `FW.Pencil.pencil_cases` the rational coefficients satisfy

$$
2pr+q(s+t)=0,\qquad r^2+st=15,\qquad s-t=p^2+q^2-14.
$$

With $L=p^2+q^2$ and $D=p(s+t)-2qr$, the sum of two squares identity yields $D^2=L(L^2-28L+256)$. The point $(L/4,D/8)$ therefore satisfies the equation of $E_0$. The result just proved gives $L=0$ or $16$. In the first case $p=q=0$, and in the second $D=\pm32$. These three choices lead to the three determinants in `Proofs/Pencil.lean`.

## 2. The quartic used in the middle product

The source is `Proofs/E1.lean`. Suppose $u\ne0$ and $W_0^2=1+22u^2+25u^4$. Write $u=n/m$ in lowest terms. Clearing denominators gives an integer $W$ with

$$
W^2=m^4+22m^2n^2+25n^4,\qquad mn\ne0,\qquad \gcd(m,n)=1. \tag{5}
$$

Theorem `FW.Descent.no_integral_solution` descends on $|W|$. Throughout the argument

$$
m^2+5n^2\le |W|
$$

because the difference of the squares is $12m^2n^2$.

### Finding a square among four positive integers

Form the two pairs of integer roots

$$
\begin{aligned}
X+Y&=m^2+11n^2, &X-Y&=W, &XY&=24n^4,\\
Z+V&=11m^2+25n^2, &Z-V&=5W, &ZV&=24m^4.
\end{aligned}
$$

Equation (5) gives both discriminant identities. All four integers are positive by the signs of each sum and product. Apply the common factorization to $X,Y$. Thus $X=dr^4$ with $d$ a positive divisor of $24$. For $d\in\{1,2,3,4,6,8,12,24\}$, at least one of $d,2d,3d,6d$ is a square. The same holds after multiplication by $r^4$. The identities

$$
(2X)Z=\big(4(X-3n^2)\big)^2,\quad
(3X)V=\big(3(X-8n^2)\big)^2,\quad
(6X)Y=(12n^2)^2
$$

follow from the pair equations. If $X$ itself is a square we are done. Otherwise, dividing by the nonzero square among $2X,3X,6X$ shows that $Z,V$ or $Y$ is a square.

Write the selected square as $L^2$. Use $(A,B)=(m,n)$ for the first pair and $(A,B)=(5n,m)$ for the second. Since each selected root is bounded by its pair sum, both choices satisfy

$$
B L\ne0,\qquad L^2\le11|W|,\qquad
L^4-(A^2+11B^2)L^2+24B^4=0. \tag{6}
$$

No coprimality of $A,B$ is needed here.

### Returning to the quartic

Reduce $2L/B=p/q$ to lowest terms. Then $pB=2Lq$ with $pq\ne0$. Thus $p\mid 2L$ and $p^2\le4L^2$. Substituting in (6) gives

$$
\left(\frac{4q^2LA}{B^2}\right)^2
=(p^2-22q^2)^2-4\cdot25q^4.
$$

The right side is an integral square. Split the two integer roots with sum $p^2-22q^2$ and product $25q^4$. The sum is coprime to $q$. The fourth-power factorization now gives

$$
q=rs,\qquad \gcd(r,s)=1,\qquad
p^2=dr^4+22r^2s^2+es^4,\qquad de=25.
$$

There are six signed ordered pairs for $d,e$.

* The choices $(-25,-1),(-1,-25),(5,5)$ give $p^2\equiv-(r^2+s^2)^2\pmod 3$. This forces $r,s$ both divisible by $3$.
* For $(-5,-5)$ we have $p^2+5(r^2+s^2)^2=32r^2s^2$. If exactly one of $r,s$ is odd, $p^2$ is $11$ or $3\bmod16$. If both are odd it is $12\bmod16$. None is a square residue, and both even would contradict primitivity.
* The remaining choices $(1,25)$ and $(25,1)$ give (5) with a new primitive pair, exchanging $r,s$ if needed. Both entries are nonzero since $rs=q\ne0$.

The new height is $|p|$. If $|W|>44$, then

$$
p^2\le4L^2\le44|W|<W^2.
$$

This proves a strict decrease.

### The boundary $|W|\le44$

Here $m^2+5n^2\le44$. Nonvanishing restricts $|m|$ to $1,\dots,6$ and $|n|$ to $1,2$. The following entries are lower endpoints $t$ of strict gaps $t^2<m^4+22m^2n^2+25n^4<(t+1)^2$.

| $\lvert n\rvert$ versus $\lvert m\rvert$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 11 | 17 | 25 | 34 | 45 |
| 2 | 22 | 27 | 35 | 45 | 56 | 69 |

The lemma `tiny` proves every gap in Lean, including the extra pairs in the rectangular range. This terminates the descent and proves `FW.quartic_E1`.

### Application to the section coefficients

The coefficients in `FW.product_quartic` in `Proofs/Products.lean` come from multiplying two expressions in the ordered basis $1,C,D,CD$. Write the two coefficient lists as $(a_0,a_1,a_2,a_3)$ and $(d_0,d_1,d_2,d_3)$. The corner coefficients are

$$
(a_0d_0,a_1d_1,a_2d_2,a_3d_3)=\ell(-5,-1,-1,3).
$$

The four edge coefficients in the order $C,D,C^2D,CD^2$ are $c/2,-b/2,b/2,-c/2$, and the coefficient of $CD$ is $-k$. The parameters satisfy $b,c>0$ and $(k\ne0\ \lor\ b\ne c)$.

If $\ell=0$, exchange the two lists if needed so that $a_0=0$. The edge equations force $a_1,a_2,d_0\ne0$, then $d_1=d_2=0$, $d_3\ne0$, and $a_3=0$. The central equation gives $k=0$ and the edges give $b^2=c^2$. Positivity now contradicts the parameter restriction.

If $\ell\ne0$, put $(A,B,D,H)=(a_0,a_1,a_2,a_3)$, all nonzero. Here $D$ denotes a coefficient. Substituting the corner identities into the sums of opposite edge coefficients yields

$$
\begin{aligned}
DH(A^2+5B^2)-3ABD^2+ABH^2&=0,\\
BH(A^2+5D^2)-3ADB^2+ADH^2&=0.
\end{aligned}
$$

Multiplying the second equation by $D$ and subtracting $B$ times the first gives $(D^2-B^2)H(5BD+AH)=0$. The possibility $5BD+AH=0$ forces $8A^2BD^2=0$ by the first equation. Hence $D=\epsilon B$ with $\epsilon=\pm1$. Put $J=\epsilon H$. Then

$$
J(A^2+5B^2)-3AB^2+AJ^2=0.
$$

Consequently $u=B/A$ and $W_0=(A^2+5B^2+2AJ)/A^2$ give a rational solution of the second quartic with $u\ne0$, which the descent excludes. The theorem `FW.exclude_twist_product` combines the two steps. In `Proofs/Middle.lean`, the separate case where the scalar multiplying the cut is zero is handled by `mid_zero` before any division by that scalar.
