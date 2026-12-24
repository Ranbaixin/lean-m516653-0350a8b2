# Sharp gaps and accumulation points for two exponential sums

For integers $a,b,c\ge2$, write

$$
R=a^c+c^b+b^c,\qquad L=c^a+a^b+b^a,\qquad d=|a-c|,\qquad
Q=\frac{\max(R,L)}{\min(R,L)}.
$$

[John1113312’s question on MathOverflow](https://mathoverflow.net/questions/516653) asks whether $a^c+c^b-b^a=c^a-b^c+a^b$ is possible when the three integers are pairwise distinct. Adding $b^a+b^c$ to both sides gives $R=L$. The post lists $(3,2,4)$, its reversal and the values $113$ and $81$. We determine which triples minimize the quotient and how the minimum grows with the distance between the endpoints. The question also suggests modular tests. We show that after imposing any fixed finite list of them, the quotient still has exactly the same accumulation points.

## Theorem

**Fixed distance.** The minimum of $Q$ for each $d\ge1$ is

$$
\begin{cases}
113/81 & d=1,\\[3pt]
\displaystyle\frac{(d+2)^2+8\cdot 2^d}{(d+2)^2+8} & d\ge2.
\end{cases}
$$

Up to interchanging $a,c$, the unique minimizer is $(3,2,4)$ at distance one and $(2,2,d+2)$ at every larger distance. Here $b$ may equal either endpoint.

**Best exponential bounds.** For $d\ge1$,

$$
Q\ge (41/11)^{d/4},
$$

with equality precisely at $(2,2,6)$ and its reversal. For pairwise distinct integers the sharp bound is

$$
Q\ge (113/81)^d,
$$

with equality precisely at $(3,2,4)$ and its reversal. On the full domain $d\ge1$, this last inequality fails exactly at $(2,2,5)$, $(2,2,6)$ and their reversals. In particular the optimal base changes when repeated variables are allowed.

**Relative gap.** For $a\ne c$,

$$
|R-L|\ge\frac{32}{81}\min(R,L).
$$

The table gives all cases with $d\ge1$ and $Q\le3/2$ up to reversal. The first row gives all equality cases in the relative gap bound.

| Ordered triple | $R$ | $L$ | $Q$ |
| --- | --- | --- | --- |
| $(3,2,4)$ | $113$ | $81$ | $113/81$ |
| $(2,2,3)$ | $25$ | $17$ | $25/17$ |

**Equation.** We have $R=L$ exactly when $a=c$. More precisely, $R-L$ and $c-a$ have the same sign.

**Accumulation points after finite modular tests.** Fix $d\ge1$ and write $c=a+d$. For every $N\ge1$, restrict to triples with $a<c<b$ and

$$
R\equiv L\pmod m\qquad(1\le m\le N).
$$

Even on this restricted domain, every real $y\ge e^d$ is approached strictly from above by values of $Q$. In the entire domain at distance $d$, only finitely many triples give $Q<e^d$. Consequently the set of accumulation points is exactly $[e^d,\infty)$ for the full range, for the range on pairwise distinct triples, for the restricted range just defined, and for every intermediate range.

**Congruences.** For any positive multiples $a,b$ of $N!$ and any positive $c$, all the displayed congruences hold. For $N\ge2$ and any fixed $d\ge1$, the pair $a=2N!$, $b=N!$ with $c=a+d$ shows that even in the order $b<a<c$ a fixed finite list of tests cannot establish nonexistence by direct comparison of residues.

For $N\ge3$ we can also fix both endpoints. With $(a,b,c)=(2,N!+1,3)$, the positive moduli $m\le N$ that detect the discrepancy are exactly those divisible by four or nine. Thus every prime through $N$ fails to detect it, including all tested primes congruent to one modulo six.

## Proof

Interchanging $a,c$ exchanges the sums. Assume $a<c$ and write $c=a+d$. Put

$$
(A,U,V)=(a^c,c^b,b^c),\qquad (X,Y,Z)=(c^a,a^b,b^a).
$$

We will see that $R/L>1$, so $Q=R/L$ in this order. Two estimates drive the proof. First, $(x+1)^k\ge2x^k$ for $1\le x\le k$ by Bernoulli's inequality. Second, for a fixed positive $x$,

$$
\frac{(x+1)^k}{k x^k}
$$

is nonincreasing for $1\le k\le x$, since $k(x+1)\le(k+1)x$.

### 1. Adjacent endpoints

Let $d=1$. We have $V\ge2Z$. For $a\ge4$ the second estimate with $x=a$ and starting exponent four gives $X/A\le625/1024<5/8$. Hence

$$
2R-3L\ge X/5+2U-3Y+Z.
$$

When $b\ge a$ we have $U\ge2Y$. When $b<a$ we have $U\ge Y$ and $X\ge cY\ge5Y$. Both cases give strict positivity.

For $a=2$ or $3$ and $b\ge3$, the same doubling of $Y,Z$ gives $2R-3L\ge 2A-3X+Y+Z$. The constant term is $-11$ or $-30$ respectively, and $Y+Z$ is at least $17$ or $54$ respectively. The remaining cases have $b=2$ and give the two rows of the table.

### 2. A separation estimate for larger distances

For $d\ge2$ put $H=2^d$. We claim that, unless $a=b=2$,

$$
\frac RL>
\begin{cases}
2 & d=2,\\
11H/32 & d\ge3.
\end{cases} \tag{1}
$$

Always $V\ge HZ$. If $b\ge a$, we also have

$$
H(Y+Z)\le 2(U+V). \tag{2}
$$

Indeed, for $b\ge c$, successive base increases give $U\ge HY$. For $a\le b<c$, first increase the base from $a$ to $b$ and then the exponent from $b$ to $c$. This gives $V\ge2^{c-b}2^{b-a}Y=HY$.

**Case $a\ge4$.** We have $4A\ge3HX$. To see this, the ratio $a^t/(2^{t-a}t^a)$ is nondecreasing wherever $2(t+1)^a\le at^a$. For $a\ge5$ this step holds for all $t\ge a$ by the second estimate above with $x=t$ and starting exponent five, using $(6/5)^5<5/2$. Start at $t=a$. For $a=4$ start at $t=6$, where $4\cdot4^6\ge3\cdot4\cdot6^4$, and use $(7/6)^4<2$.

Now $R/L>H/2$ follows from (2) when $b\ge a$. For $b<a$, use $X\ge cY\ge2Y$, giving $A\ge H(X+Y)/2$, and recall $V\ge HZ$ and $U>0$.

**Case $a=3$.** For $d\ge3$ we have $8A\ge3HX$. Check $t=6,7$ directly and propagate from seven by $(8/7)^3<3/2$. For $b\ge3$ combine this with (2). For $b=2$ use $X\ge216\ge11Y$ to get $32A\ge11H(X+Y)$. This proves (1) in both cases. At $d=2$ we have $A=243$ and $X=125$. For $b\ge3$, $U\ge2Y$ and $V\ge4Z$ with $Z\ge27$, more than covering $2X-A=7$. For $b=2$ the quotient is $300/142>2$.

**Case $a=2$.** Here $b\ge3$. If $b\ge c$, then $X=c^2\le2^c\le Y$ and $U\ge HY$, giving $R/L>H/2$. For $3\le b\le c$ we prove

$$
2^c(c^2+2^b+b^2)\le8b^c.
$$

At $c=b=3$ this says $208\le216$. At $c=b\ge4$ use $b^2\le2^b$ and $4^b\le b^b$. The left side grows by a factor at most three as $c$ increases by one, since $2((c+1)^2+2^b+b^2)\le3(c^2+2^b+b^2)$. The right side grows by $b\ge3$. Thus $2V\ge HL$, proving (1).

### 3. Attainment and the best bases

At $a=b=2$ write $N=(d+2)^2+8H$ and $D=(d+2)^2+8$. Direct substitution gives $R=N$ and $L=D$. For $d=2$ the quotient is $2$. For $d\ge3$, put $t=d+2$. Then

$$
\frac{N}{HD}\le\frac{t^2/8+8}{t^2+8}\le\frac{11}{32},
$$

using $t^2\ge25$. By (1) this proves the exact minimum and uniqueness at every distance $d\ge2$.

For $d\ge7$, already $8\cdot 2^d/D\ge(7/5)^d$. Check the initial value $1024/89$ and use $7((d+3)^2+8)\le10((d+2)^2+8)$ at each step. This suffices because $(41/11)^{1/4}<113/81<7/5$. The small distances give

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Minimum | $113/81$ | $2$ | $89/33$ | $41/11$ | $305/57$ | $8$ |

Taking fourth powers shows the first exponential bound, with equality only in column four. Comparing with $(113/81)^d$ leaves only columns three and four below it. In those columns (1) is strictly stronger than $(113/81)^d$, so only the two minimizers and their reversals fail that bound. The equality cases show that neither base can be increased on its stated domain.

At distances at least two the minimum is at least two. The adjacent cases therefore give the complete table through $3/2$ and the sharp relative gap, since $|R-L|/\min(R,L)=Q-1$. For $a=c$ the sums agree term by term.

### 4. Simultaneous congruences

Let $a,b$ be positive multiples of $N!$, and $c>0$. For $m\le N$ positive, the congruence reduces to $c^a\equiv c^b\pmod m$. Among $c^0,\ldots,c^m$ two powers have the same residue. Their exponent difference $k$ lies between one and $m$. From exponent $m$ onward, increasing the exponent by $k$ preserves the residue. Since $a,b\ge m$ and both are divisible by $k$, the two powers agree modulo $m$ with $c^{a+b}$.

For the fixed endpoints $2,3$ and $b=N!+1$, cancellation of $b^3\equiv b^2\equiv1\pmod m$ leaves the test $8+3^b\equiv9+2^b\pmod m$. If $p$ is prime and $p^2\nmid m$, then $p^b\equiv p\pmod m$. When $p\nmid m$, apply Euler’s theorem and $\varphi(m)\mid N!$. When $m=pk$ and $p\nmid k$, apply the argument modulo $k$ and multiply through by $p$.

This proves sufficiency for $4\nmid m$ and $9\nmid m$. Modulo four the comparison becomes $8+3\equiv9+0$, which fails. Modulo nine it becomes $8+0\equiv9+2$, which also fails. This proves necessity.

### 5. The half-line of accumulation points

Assume $c=a+d$. For $b\ge c$ we have $Z\ge X$, and

$$
U/Y=(1+d/a)^b>e^{db/c}
$$

by $\log(1+u)>u/(1+u)$ for $u>0$. Thus $Q>e^d$ whenever $b\ge c$ and $b\ge2e^d$, as then $V=b^dZ\ge e^d(X+Z)$. For $b<c$, we have $Z\le X<e^d a^a$ and $Y\le a^{c-1}$, so

$$
Q>\frac{a}{1+2e^d/a^{d-1}}.
$$

At fixed $d$, only finitely many pairs can therefore give a value below $e^d$.

Now let $y\ge e^d$ and set $\lambda=(\log y)/d\ge1$ and $M=N!$. Take $a$ to infinity through multiples of $M$, and set

$$
b=M\left(\left\lfloor\frac{\lambda(a+d)}M\right\rfloor+1\right).
$$

Then $b>\lambda c\ge c$ and $b/a\to\lambda$. All the modular comparisons hold by Section 4. We have $U/Y>y$ and $U/Y\to y$. For large $a$ we also have $V\ge y(X+Z)$, hence $Q>y$. Write $b=a+d+1+k$ with $k\ge0$. For $a\ge\max(d,e^2)$,

$$
\frac VY=\frac{(1+(d+1+k)/a)^{a+d}}{a^{1+k}}
\le\frac{e^{2(d+1)}}a\left(\frac{e^2}a\right)^k
\le\frac{e^{2(d+1)}}a.
$$

Since $A/Y\le1/a$ we obtain $y<Q\le R/Y\to y$. In Lean the construction chooses $a$ directly for each requested error, using $b\le\lambda c+M$ and $U/Y\le e^{db/a}$. The finite set of values below $e^d$ cannot have an accumulation point below $e^d$. This proves both directions of the assertion.

## Lean implementation

The definitions in [Challenge.lean](Challenge.lean) use natural numbers and cross-multiplied comparisons for the gap bounds. The accumulation theorem uses real quotients and Mathlib’s `AccPt` for the principal filter of the set. `Nat.dist` is the absolute difference. The original subtraction equation is used only after rearrangement. The thirteen main declarations in [Solution.lean](Solution.lean) are in the namespace `MO516653`.

| Result | Declaration |
| --- | --- |
| Ordered lower bound, equality and cutoff | [mo516653SharpGap](Solution.lean#L78) |
| Equality exactly on the diagonal | [equality_iff](Solution.lean#L238) |
| Relative gap and both values through the cutoff | [symmetric_gap](Solution.lean#L262) |
| Minimum for each $d\ge2$ and its equality cases | [fixed_distance](Solution.lean#L581) |
| Optimal base on the full domain | [optimal_base](Solution.lean#L667) |
| Optimal base on distinct inputs and all exceptions on the full domain | [distinct_base](Solution.lean#L745) |
| Simultaneous congruences at multiples of the factorial | [common_multiples](Solution.lean#L788) |
| Simultaneous congruences for any distance with $b<a<c$ | [fixed_distance_congruences](Solution.lean#L814) |
| Exact test criterion at endpoints 2 and 3 | [fixed_endpoints_moduli](Solution.lean#L851) |
| All bounded prime tests at the fixed endpoints | [fixed_endpoints_primes](Solution.lean#L893) |
| Approach from above while passing all prescribed tests | [approach_after_sieves](Solution.lean#L1078) |
| A finite box for quotients below $e^d$ | [below_exp_bounded](Solution.lean#L1119) |
| Exact accumulation set for every intermediate range | [accumulation_iff](Solution.lean#L1175) |

The project pins Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Each Challenge statement has a deliberate placeholder. Solution contains none. The proofs use propositional extensionality and quotient soundness. All except the first two also use classical choice. With a compatible Comparator installed, run

~~~sh
lake build Challenge Solution
lake comparator --config=comparator.json --paranoid
~~~

## Sources and contributions

F. Luca, M. Mignotte and Y. Roy, [*On the equation $x^y\pm y^x=\prod n_i!$*](https://doi.org/10.1017/S0017089500030044), Glasgow Mathematical Journal 42 (2000), 351–357, Lemma 2 on p. 352, give bounds for the two-term difference $a^c-c^a$. These estimates and the two increasing terms in $R-L$ suffice for the sign after checking the small endpoints. The argument here proves the quantitative bounds directly. Section 4 uses [Mathlib’s Euler theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/FieldTheory/Finite/Basic.lean#L564). The modular results concern direct residue comparisons for fixed finite lists. They leave open methods choosing moduli according to the input and the question of classifying related equations. We make no priority claim.

Ranbaixin directed the project and is the responsible maintainer. OpenAI Codex agents developed the arguments and Lean proofs. Earlier work in this project established nonexistence on distinct inputs. An agent proved the ordered quotient bound and cutoff. A separate agent reviewed that argument. A further agent formalized the symmetric results, developed the fixed-distance minimization and both optimal bases, proved the modular and accumulation results and wrote the exposition. [formalization.yaml](formalization.yaml) records the scope and automation. This project uses the [Apache 2.0 license](LICENSE).
