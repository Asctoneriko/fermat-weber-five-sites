# A proof through a four-dimensional quotient

[Definitions and theorem names](Claims.md) · [Arithmetic descents](Descents.md) · [Formal conclusions](../Proofs/Classification.lean)

The main obstruction is a degree-four **divisor** of the octic. Even after every odd-degree prime factor has been ruled out, a product of two quadratics, possibly equal, would be enough to obstruct the classification. The proof keeps the entire quotient by a hypothetical divisor, including possible zero divisors. This gives a direct linear algebra argument for the three section products. It requires neither a rational origin on a genus-one curve nor a theorem about its divisor class group.

## 1. From the plane to a signed equation

### Existence, uniqueness and coordinates

For any sites take $O=P_0$ and $r=L_P(O)$. Every competitor with cost at most $r$ lies in the closed square $O+[-r,r]^2$, since its distance to $O$ is one term of its cost. The continuous cost attains a minimum there. Other points have larger cost. This is the compactness argument in [Geometry](../Proofs/Geometry.lean).

For two proposed minima $A,B$ and a site $D$, the square of the product of the distances to $D$ is the square of the dot product of the two displacement vectors plus $\det(B-A,D-A)^2$. Thus twice the distance from the midpoint to $D$ is at most the sum of the two distances, strictly so if the determinant is nonzero. At least one site supplies strictness for distinct $A,B$. The reflected minimum has the same cost by permutation of the summands, hence it is fixed.

Choose one moved pair. Its midpoint $(a,c)$ and difference $(p,q)\ne0$ are rational. The change of coordinates

$$
(t,h)\longmapsto (a-qt+ph,\ c+pt+qh)
$$

has determinant $-(p^2+q^2)$, a rational inverse and distance multiplier $\sqrt{p^2+q^2}$. It takes $h=0$ to the symmetry axis. The inverse maps the original sites to a rational set closed under $(t,h)\mapsto(t,-h)$. [Normalize](../Proofs/Normalize.lean) proves the formulas and transports optimality. [Orbits](../Proofs/Orbits.lean) deletes a positive-height point and its mate. The remaining three points either lie on the axis or contain one further pair and one fixed point. Their first coordinates and heights give the rational parameters after translation. Coincident pairs would violate injectivity.

Each original coordinate is a rational affine function of the translated axis parameter $t$. A nonconstant coordinate recovers $t$ by rational field operations. At least one slope is nonzero. Hence

$$
\mathbb Q(x_*,y_*)=\mathbb Q(t).
$$

[Fields](../Proofs/Fields.lean) proves these assertions for intermediate fields and computes the dimension from the minimal polynomial once algebraicity is known. [Upper](../Proofs/Upper.lean) shows that each individual degree is either 1 or the joint degree. This separate step rules out a coordinate generating a proper quartic subfield of an octic field.

### Optimality on the axis

A minimum at a site is rational. With one pair at $(0,\pm b)$ and three other axial sites, the three absolute values have local slopes summing to $m\in\{-3,-1,1,3\}$ away from the sites. The minimum satisfies $2t+m\sqrt{t^2+b^2}=0$. Squaring excludes $m^2=9$ and gives $3t^2=b^2$. Since $b>0$ is rational and 3 is not a rational square, the degree is exactly two. See [OnePair](../Proofs/OnePair.lean).

With two pairs the cost is

$$
|t-z|+2\sqrt{t^2+b^2}+2\sqrt{(t-k)^2+c^2}.
$$

For $f_b(t)=\sqrt{t^2+b^2}$ and $b>0$, [RealAxis](../Proofs/RealAxis.lean) proves

$$
f_b(x)\ge f_b(t)+\frac{t}{f_b(t)}(x-t).
$$

Sum the two inequalities. For necessity, interchange the supporting point and the test point, use optimality and take the two one-sided limits. With $S(t)=t/f_b(t)+(t-k)/f_c(t-k)$ this proves the equivalences

$$
\begin{array}{c|c}
\text{candidate} & \text{necessary and sufficient condition}\\ \hline
t=z&|S(z)|\le 1/2\\
t>z&S(t)=-1/2\\
t<z&S(t)=1/2 .
\end{array}
$$

Clearing the positive square roots on the last two rows gives $F(t)=0$. Only the forward implication is used. Selecting a root of the squared equation alone could introduce a wrong sign.

## 2. Every irreducible factor has even degree

In a field where $F(x)=0$, set $y=x-k$ and use $q,R,U,V,W$ from the specification at $x$. If $qR\ne0$, put $w=(U-V)/W$. Then

$$
(1+w)^2 q=16x^2,\qquad(1-w)^2 R=16y^2.
$$

One gets $s^2+(1+w)^2=r^2+(1-w)^2=16$ by taking $s=b(1+w)/x$ and $r=c(1-w)/y$ for nonzero denominators. A zero denominator here permits a transverse coordinate 4. Adding yields a zero of

$$
Q(s,r,w,h)=s^2+r^2+2w^2-30h^2
$$

with $h=1$. If instead $q=0$, use $(x/b,1,0,0)$, and use $(y/c,1,0,0)$ for $R=0$.

[Parity](../Proofs/Parity.lean) proves that $Q$ is anisotropic over $\mathbb Q$. After clearing denominators, squares modulo 16 force all four entries even. Divide by two and descend on $|h|$, with the $h=0$ case immediate by positivity.

Now let $p$ be an irreducible factor and lift the four entries from $\mathbb Q[X]/(p)$ to polynomials, retaining one coordinate equal to 1. The descent works for any positive-degree modulus dividing their $Q$-value. Reduce each coordinate modulo the modulus. If the maximum remaining degree is $m$, the leading coefficient of the resulting $Q$ in degree $2m$ is a nonzero value of the anisotropic form. Writing $Q=pq_1$ gives $\deg q_1=2m-\deg p<\deg p$. The same four coordinates, still including 1, work for $q_1$. Induction gives an even degree for $q_1$ and then for $p$. No assumption about root multiplicity appears here.

## 3. A quartic divisor gives a generated algebra

Assume $p$ is **any** divisor of degree four and set $K=\mathbb Q[X]/(p)$. The algebra has dimension four. The Bézout identity in `FW.Simple.denominators_coprime` makes $x,y,q,R$ units in $K$, where $x$ denotes the residue of $X$ and $y=x-k$. Over a residue field, a common zero of $q$ and $R$ would either force a rational square to be negative or force $k=0,b=c$. At $x=0,k$ the possible zero values would require a rational square root of 3. In the code, even degree already excludes rational roots, including 0 and the displacement parameter. For a nonzero displacement, subtracting the two quadratic equations would force a common root to be rational.

[Curve](../Proofs/Curve.lean) proves the circle identities in this possibly nonreduced algebra and proves $s,r$ are units. Put $A=(r+s)/2$, $B=(r-s)/2$. Then $w=AB$ and

$$
\begin{aligned}
J&=(1+A^2)(1+B^2)-16=0,\\
T&=-k(A^2-B^2)+(b-c)A(1+B^2)+(b+c)B(1+A^2)=0.
\end{aligned}
$$

The subalgebra generated by $A,B$ contains $s$ and $xs=b(1+AB)$. Multiplying by $s$ is injective on this finite-dimensional subalgebra and therefore surjective. This recovers $x$ and proves generation. There is no passage to a selected geometric root.

[SpanEight](../Proofs/SpanEight.lean) shows that

$$
1,A,B,AB,A^2,B^2,A^2B,AB^2
$$

span $K$. Write $M_0$ for the span of the first four and $V$ for that of all eight. If $M_0=V$, multiplication by $A$ and $B$ preserves $M_0$, so it equals $K$. If $M_0<V<K$ then $\dim M_0\le2$. A scalar generator makes the other satisfy a quadratic by $J=0$. Otherwise both $1,A$ and $1,B$ span $M_0$. Since $AB\in M_0$, both multiplications again preserve $M_0$. Each possibility contradicts $\dim K=4$.

## 4. Finding a vanishing section without class groups

The proof of `FW.Pencil.dependencies` in [Relations](../Proofs/Relations.lean) produces a nonzero rational coefficient vector in the kernel of at least one of the following four evaluation lists.

| List | Four terms |
|---|---|
| Ordinary | $1,A,B,AB$ |
| Middle | $A^2-3,\ 4A+(1+A^2)B,\ 4A-(1+A^2)B,\ A^2+5$ |
| Mixed, positive sign | $3-AB,\ A(3-AB),\ A-B,\ A(A-B)$ |
| Mixed, negative sign | $3+AB,\ A(3+AB),\ A+B,\ A(A+B)$ |

Suppose the first list is independent. It is then a basis. Write

$$
A^2=a+bA+cB+dAB,\qquad A^2B=e+fA+gB+hAB.
$$

The letters $a,\ldots,h$ in this calculation are basis coefficients, unrelated to heights. For a formal variable $x$, define

$$
M=x^2 I-x\begin{pmatrix}b&d\\ f&h\end{pmatrix}
-\begin{pmatrix}a&c\\e&g\end{pmatrix},\qquad
R=\begin{pmatrix}0&1+x^2\\15-x^2&0\end{pmatrix}.
$$

At $x=A$, the first matrix kills $(1,B)^\top$ and the second acts on that column as multiplication by $(1+A^2)B$. Subtract $NM$ from $MR$ with

$$
N=\begin{pmatrix}px+r&x^2+qx+s\\-x^2+qx+t&-px-r\end{pmatrix},
\quad
\begin{aligned}
p&=f+d,&q&=h-b,\\
r&=e+c+pb+qf,&s&=1+g-a+pd+qh,\\
t&=15+g-a+qb-pf.
\end{aligned}
$$

The degree four, three and two terms cancel. The remainder kills the same column at $A$. Its entries are linear in $x$, so independence forces the eight remaining coefficients to vanish. In Lean, two identities in $K$ give these eight scalar equations directly. [Pencil](../Proofs/Pencil.lean) checks polynomial combinations of the equations, including

$$
s-t=p^2+q^2-14,\qquad 2pr+q(s+t)=0,\qquad r^2+st=15.
$$

These can also be read from $N^2=R^2$ since $M$ is invertible over $\mathbb Q(x)$.

Set $L=p^2+q^2$, $D=p(s+t)-2qr$. Then $(L/4,D/8)$ satisfies $y^2=x(x^2-7x+16)$. The [first descent](Descents.md) implies either $p=q=0$ or $L=16$ and $D=\pm32$. In the latter cases $(r,s,t)$ equals $(-q,1+p,-1+p)$ or $(q,1-p,-1-p)$ respectively. Substituting in the eight equations yields one of the following determinants equal to zero.

$$
\begin{aligned}
&ch-d(g+1),\\
&(3-a-3d)(3-f-g)-(b+c)(e+3h),\\
&(3-a+3d)(-3-f+g)-(b-c)(e-3h).
\end{aligned}
$$

Explicit rational polynomial certificates for these implications appear in `pencil_cases`. Each determinant is a two-by-two compatibility test. For example, the middle case seeks a combination $xH+yI$ of the relations $H=A^2-a-bA-cB-dAB$ and $I=A^2B-e-fA-gB-hAB$ that belongs to the span of $1,A,A^2,(1+A^2)B$. The constraints are $xc+y(g+1)=xd+yh=0$. The middle list is an invertible change of these four formal expressions. For the positive mixed case the constraints are

$$
x(3-a-3d)+y(-e-3h)=0,\qquad x(-b-c)+y(3-f-g)=0.
$$

Their nontrivial solution gives coefficients $(xd+yh-x,-y,xc+yg,x)$ in the mixed list. Replace $B$ by $-B$ for the other sign. These identities and nontriviality checks are `pick_mid`, `pick_twist` and `kernel_two`.

## 5. Eliminating all four lists

The evaluation map on the eight terms from §3 has kernel dimension four. For a fixed nonzero vanishing section, take four compatible products and append the cut $T$ as a fifth column. All five evaluate to zero. [Force](../Proofs/Force.lean) therefore gives a nontrivial linear combination with coefficients $(e,f,g,h,j)$. This does **not** by itself show that $j\ne0$. The formal proof treats $j=0$ as well. Each map below is checked on general coefficients and the relation $A^2B^2=15-A^2-B^2$.

### Ordinary product

[Plain](../Proofs/Plain.lean) multiplies two expressions of the form $u+lA+rB+vAB$. With $j=0$ the equations include $lL=vV$ and $lV+vL=0$, and the analogous pair with $r,R$. Each pair forces one of its two coefficient pairs to vanish. Together with the four remaining equations for the constant, $A$, $B$ and $AB$ terms, this forces one whole factor to vanish. For $j\ne0$ rescale the second vector by $1/j$. Write $s=A-B$, $r=A+B$, $w=AB$, reusing local letters. In the form $(U+ms+nr)(V+Ms+Nr)$, with $U,V$ linear in $w$, the coefficients require

$$
\begin{aligned}
UV+mM(15-2w-w^2)+nN(15+2w-w^2)&=0,\\
mV+MU&=-c(1-w),\qquad nV+NU=b(1+w).
\end{aligned}
$$

[Products](../Proofs/Products.lean) uses $w=1,-1,0$ to show $mM,nN$ are both nonzero. The equations give $(x^2-3)(y^2-3)=16$ for $x=U(1)/(2m)$ and $y=U(-1)/(2n)$. Clearing denominators would give $a^2-3X^2-3Y^2-7d^2=0$ with integral $d\ne0$. Modulo 8 all entries must be even, contradicting descent on $|d|$.

### Middle product

[Middle](../Proofs/Middle.lean) works with the polynomial middle list directly. In the original notation it equals $(A^2-3)(1,C,D,CD)$, with $C=(A-B)/(3-AB)$, $D=(A+B)/(3+AB)$ wherever these ratios are defined. The proof avoids those divisions. It clears the product using the unit $1+A^2$, whose inverse is $(1+B^2)/16$. Comparing the eight entries gives the nine formal coefficients of

$$
\begin{aligned}
&(a_0+a_1 C+a_2 D+a_3 CD)(d_0+d_1 C+d_2 D+d_3 CD)\\
&=j\left[\frac b2(C^2-1)D-\frac c2(D^2-1)C-kCD\right]
 +\lambda(3C^2D^2-C^2-D^2-5).
\end{aligned}
$$

If $j=0$, the corner and edge equations force $\lambda=0$ and then a zero factor. Otherwise divide by $j$. With $\lambda=0$ the supports force $k=0,b=c$. For nonzero $\lambda$, two edge identities imply a nonzero rational $u$ with $W^2=1+22u^2+25u^4$. The [second descent](Descents.md) excludes this.

### Mixed products and the determinant

For the positive sign use local coefficients $(a,b,c,d)$ and $(e,f,g,h)$. [Mixed](../Proofs/Mixed.lean) starts from a vanishing mixed section. Multiplication by $A-B$ is cancellable here. Indeed, if $(A-B)z=0$, the cut implies $(1+AB)(A+B)z=0$ using the nonzero first height. The identity $(A-B)^2+(1+AB)^2=16$ yields $(A+B)z=0$, hence $ABz=0$ and finally $15z=0$. This also deals with zero divisors. The identities for the two complementary sections now give

$$
\begin{aligned}
G={}&(3-AB)(a+bA)(e+fB)\\
&+(A-B)\big((a+bA)(g+hB)+(c+dA)(e+fB)\big)\\
&+(5+AB)(c+dA)(g+hB).
\end{aligned}
$$

The eight zero coefficients from `force` give the **polynomial** identity $G=jT+\lambda J$ with $\lambda=-bf+dh$. In [Matrix](../Proofs/Matrix.lean), evaluating this identity on the nine pairs in $\{0,1,-1\}^2$ eliminates $jT$ and $\lambda J$. It gives a matrix with rows

$$
\begin{pmatrix}
3a&-15b&5c&15d\\
d&2b-c&b&-a-2d\\
-a-d&3b+c&c-b&a+5d\\
3b+c&a+d&a+5d&b-c\\
b-c&3a-d&-a-d&5c-b
\end{pmatrix}
$$

annihilating $(e,f,g,h)^\top$. For rows $R_i$ in this order take the determinant $H$ of

$$
(R_1+3R_2-5R_3)/8,\quad R_2+R_3,\quad R_3+R_4,\quad (R_4+R_5)/4.
$$

The proof expands the integral polynomial and checks the four linear combinations on the kernel vector. [Mod32](../Proofs/Mod32.lean) splits the integer input into the 16 parity classes. The all-even class is excluded by the premise. Each other class has a checked polynomial identity and divisibility argument. In particular, for $(2a+1,2b+1,2c+1,2d+1)$ the residue is

$$
H\equiv 8\big(3-(a-b)^2-(c-d)^2\big)\pmod {32}.
$$

Squares modulo 4 are 0 or 1, so the residue is nonzero. Divisibility by 16 is possible. For instance $H(1,1,1,-1)=-48$. If an integer zero were nontrivial, it would be all even and dividing by two would give a smaller zero by homogeneity. Clearing denominators extends this to rational inputs. Thus $e=f=g=h=0$. The remaining equations force $j=0$, contradicting the nontrivial dependence. For the other mixed case, replace $B$ by $-B$ and the two height coefficients by the negatives of the exchanged coefficients. The argument only needs the first one nonzero. See `FW.reflected_branch`.

## 6. Factorization and squarefreeness

The four vanishing lists are impossible. Thus `FW.no_quartic` holds for every allowed parameter tuple. In [Split](../Proofs/Split.lean), a leading coefficient computation gives $-15$ in degree 8 and an upper bound of 8. Induction over irreducible factors gives every divisor even degree. A nonunit proper factor in a nontrivial splitting must therefore have degree 2 or 6. A further splitting of a sextic would give a quartic divisor. The two irreducibles have distinct degrees, so no repetition is possible. This argument counts multiplicities.

There is a separate squarefreeness proof in [Separability](../Proofs/Separability.lean). If an irreducible factor also divides $F'$, work in its residue field. The differential identity forces $cs^3+br^3=0$. Write $L=(r/s)^2$, $B_0=c^2/b^2$, $H_0=k^2/b^2$. Then $L^3=B_0$ and

$$
\begin{aligned}
\alpha L^2+\beta L+\gamma&=0,\\
\alpha&=24(9-3B_0+H_0),\\
\beta&=24(9B_0-3+H_0),\\
\gamma&=9(B_0^2-34B_0+1)-22H_0(B_0+1)-15H_0^2 .
\end{aligned}
$$

Elimination gives $(\beta^2-\alpha\gamma)L=\alpha^2B_0-\beta\gamma$. Simultaneous vanishing of the two rational coefficients contradicts $\alpha+\beta>0$ and $8\gamma+\alpha B_0+\beta<0$ as shown in `coeff_nonzero`. Thus $L$ is rational, including in the presence of nonreal cube roots. The identities imply $w$ rational as well. For $k=0$ they give $w^2=5$. For $k\ne0$, $ks=b((L+1)-(L-1)w)$ gives $s$ rational and then $x$ rational, contradicting even degree. A nonunit square divisor would supply just such a common factor.

## 7. Returning to the original degree and realizing all cases

`FW.parameter_facts` produces the actual parameter and the joint-field equality. The two-pair nonfocal branch uses the irreducible minimal polynomial dividing $F$. Its degree is positive, even and at most eight. `FW.no_quartic` removes four. The remaining branches have degree one or two. The intermediate statements with suffix `_if` in [Upper](../Proofs/Upper.lean) take a named premise that is discharged in [Classification](../Proofs/Classification.lean).

The examples do not depend on this general factorization argument. [Pent](../Proofs/Pent.lean) proves the plane and polygon conditions for the family, including the reduction of the actual distance sum. [Selections](../Proofs/Selections.lean) and [Cases](../Proofs/Cases.lean) establish the following facts.

| Height | Selection using real distances | Exact degree certificate |
|---:|---|---|
| 20 | At $-1$, $2\lvert S(-1)\rvert<1/10+6/7<1$. | The minimizer is a rational focus. |
| 3 | For $t=4-\sqrt7$ the two distances are $2(\sqrt7-1)$ and $2(\sqrt7+1)$. The signed equation holds and $1<t<2$. | $X^2-8X+9$ is irreducible by reduction at 5. |
| 7 | $1/2+S$ changes sign between 1 and 2. In this interval $3(t-4)^2-125<0$. | The remaining sextic is irreducible by reduction at 17. |
| 1 | $1/2+S$ changes sign between 0 and 1. | The entire octic has a finite-field irreducibility certificate at 7. |

The three modular proofs use Rabin certificates with their proof terms checked by Lean. No inference of irreducibility in degree eight is drawn from a root count alone. The four global minima give `FW.lower`. The reverse inclusion and equality are `FW.bound` and `FW.classification`.
