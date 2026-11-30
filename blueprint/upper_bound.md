# Blueprint: the Jacobi–Lobatto upper bound and the constant c(a)

For distinct nodes $X=\{x_1,\dots,x_n\}\subset[-1,1]$ with Lagrange basis $\ell_1,\dots,\ell_n$, put
$$
I(X)=\int_{-1}^1\sum_{k=1}^n \ell_k(x)^2\,dx .
$$
This file proves the upper half of the theorem
$$
\min_X I(X)=2-\frac{\Gamma(1/4)^4}{16\pi^2 n}+o(n^{-1}),
$$
together with the closed form of the first-order constant for the Jacobi–Lobatto family on $1/2<a<2$. The lower half (uniform over node sets, with the explicit bound $I\ge 2-807/n$) is proved in the companion document [`lower_bound.md`](lower_bound.md) and is not used here. [`proof.md`](proof.md) summarizes both proofs and follows them through the Lean development.

The proof is self-contained. It uses none of the asymptotic theorems of Szegő's Chapter VIII (Darboux, Hilb, Mehler–Heine, the zero estimate 8.9.1). In their place it gives short arguments based on the Liouville normal form of the Jacobi equation: Sturm comparison for the node spacing, and Sonin–Prüfer variables for amplitudes, phases and node derivatives. The only facts about Jacobi polynomials that are used are the elementary ones of Szegő's Chapters III, IV and VII listed below, and each is proved in Lemmas 1.1 and 1.3.

For $1<a<3/2$, the unsigned [manuscript attributed to Liam Price](https://github.com/Leeham06972452/1131-sharp-asymptotic/blob/36c0067b522ef5cc7b923d06b393509c7f3f8722/main.pdf) gives the same Jacobi–Lobatto coefficient $c(a)$ and proves that $a=5/4$ maximizes it on that interval (Proposition 2.2).

Kaiwen Jin's [manuscript](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf) gives the same coefficient with $a=\alpha+2$ for a different family, the interior zeros of $P_n^{(\alpha,\alpha)}$ with $-1<\alpha\le-1/2$ (Proposition 6.1).

---

## 0. Statements, conventions and external facts

Fix $a\in(1/2,2)$. For $n\ge3$ let $m=n-2$, let $P=P_m^{(a,a)}$ be the symmetric Jacobi polynomial, and let
$$
T_n(a)=\{-1,1\}\cup\{t_1,\dots,t_m\},\qquad P(t_j)=0,
$$
be the nodes $\pm1$ together with the $m$ zeros of $P$. Write $I_n(a)=I(T_n(a))$.

**Theorem 1 (first-order asymptotics of the Jacobi–Lobatto family).** For every fixed $a\in(1/2,2)$,
$$
I_n(a)=2-\frac{c(a)}{n}+o(n^{-1}),\qquad
c(a)=\frac{2\,\Gamma(5/2-a)\,\Gamma(a)}{\Gamma(a-1/2)\,\Gamma(2-a)} .
\tag{0.1}
$$
At $a=5/4$ the error is $O(n^{-1-1/11})$.

**Theorem 2 (the constant).** $\log c$ is strictly concave on $(1/2,2)$ and symmetric under $a\mapsto 5/2-a$. Hence $c$ has a unique maximum at $a=5/4$, with
$$
c_*:=c(5/4)=\frac{2\Gamma(5/4)^2}{\Gamma(3/4)^2}=\frac{\Gamma(1/4)^4}{16\pi^2}=1.0942198076\ldots ,
$$
and $c(1)=c(3/2)=1<c_*$.

**Corollary 3 (upper bound for the minimum).** For every $n\ge2$ the minimum of $I$ over $n$ distinct nodes is attained, and for $n\ge3$
$$
\min_X I(X)\le I_n(5/4)=2-\frac{\Gamma(1/4)^4}{16\pi^2\,n}+O(n^{-1-1/11}).
$$
The upper bound is attained to first order by $\pm1$ and the zeros of $P_{n-2}^{(5/4,5/4)}$. Since $c_*>1$, the conjectured form $\min I=2-(1+o(1))/n$ is false.

**Conventions.** $u(x)=1-x^2$. Constants $C,c>0$ and the threshold $m_0$ depend only on $a$ and may change from line to line. "For $m$ large" means $m\ge m_0(a)$. For $\theta\in[0,\pi]$ write $\hat\theta=\min(\theta,\pi-\theta)$. Then
$$
\tfrac{2}{\pi}\hat\theta\le\sin\theta\le\hat\theta .
\tag{0.2}
$$
For $\gamma>-1$ put
$$
M_\gamma=\int_{-1}^1u(x)^\gamma\,dx=B(\tfrac12,\gamma+1)=\frac{\sqrt\pi\,\Gamma(\gamma+1)}{\Gamma(\gamma+3/2)} ,
\tag{0.3}
$$
which follows from the substitution $s=x^2$ and the beta integral.

**External facts used.** Only the following are used without proof.

- The beta integral $B(p,q)=\Gamma(p)\Gamma(q)/\Gamma(p+q)$ ([DLMF 5.12.1](https://dlmf.nist.gov/5.12.E1)), the recurrence $\Gamma(z+1)=z\Gamma(z)$ ([DLMF 5.5.1](https://dlmf.nist.gov/5.5.E1)), and the reflection formula $\Gamma(z)\Gamma(1-z)=\pi/\sin\pi z$ ([DLMF 5.5.3](https://dlmf.nist.gov/5.5.E3)).
- Hölder's inequality, Tonelli's theorem, dominated convergence, the binomial series, holomorphy of parameter integrals, and Liouville's theorem on bounded entire functions.

The facts about Jacobi polynomials are Szegő, *Orthogonal Polynomials*, 4th ed. (1975): Rodrigues' formula (4.3.1), the explicit sum (4.3.2), the value $P_n^{(\alpha,\beta)}(1)$ (4.1.1), the symmetry relation (4.1.3), the differential equation (Theorem 4.2.1, (4.2.1)), the norm (4.3.3), the zeros (Theorem 3.3.1), and the maximum $\max|P_n^{(\alpha,\beta)}|=\binom{n+q}{n}$ for $q=\max(\alpha,\beta)\ge-1/2$ (Theorem 7.32.1). Each is reproved below in the symmetric case, so the citations are cross-references only. The Liouville normal form is in Szegő §4.24, and the monotonicity argument of Lemma 3.3 is in the spirit of Sonin's theorem (Szegő §7.31). Both are proved in full here.

**Plan.** §1 collects the Jacobi facts. §2 proves exact identities for $2-I_n(a)$, including the two cancellations of apparent poles. §3 analyzes $P$ through its Liouville normal form. §4 bounds the divided-difference kernel that arises at the nodes. §5 assembles the limit with an explicit error budget. §6 evaluates the limit in closed form. §7 proves Theorem 2 and Corollary 3.

---

## 1. Facts about $P=P_m^{(a,a)}$

**Lemma 1.1.** Let $a>-1$ and $m\ge1$. Define $P$ by Rodrigues' formula
$$
u(x)^aP(x)=\frac{(-1)^m}{2^m m!}\frac{d^m}{dx^m}u(x)^{m+a}.
\tag{1.1}
$$
Then:

1. $P(x)=2^{-m}\sum_{j=0}^m\binom{m+a}{j}\binom{m+a}{m-j}(x-1)^j(x+1)^{m-j}$. In particular $P$ has degree exactly $m$, and
$$
P(1)=\binom{m+a}{m}=\prod_{i=1}^m\Bigl(1+\frac ai\Bigr).
$$
2. $P(-x)=(-1)^mP(x)$.
3. $\int_{-1}^1u^aPq\,dx=0$ for every polynomial $q$ of degree less than $m$.
4. $P$ has $m$ simple zeros, all in $(-1,1)$.
5. $u P''-2(a+1)xP'+\lambda P=0$, where $\lambda=m(m+2a+1)$.
6. $h_m:=\int_{-1}^1u^aP^2\,dx=\dfrac{2^{2a+1}}{2m+2a+1}\,\dfrac{\Gamma(m+a+1)^2}{\Gamma(m+1)\Gamma(m+2a+1)}$.

*Proof.* (1) Apply Leibniz's rule to $u^{m+a}=(1-x)^{m+a}(1+x)^{m+a}$:
$$
\frac{d^{m-j}}{dx^{m-j}}(1-x)^{m+a}=(-1)^{m-j}\frac{\Gamma(m+a+1)}{\Gamma(a+j+1)}(1-x)^{a+j},\qquad
\frac{d^{j}}{dx^{j}}(1+x)^{m+a}=\frac{\Gamma(m+a+1)}{\Gamma(m+a-j+1)}(1+x)^{m+a-j}.
$$
Divide by $u^a$ and use $(-1)^m(-1)^{m-j}(1-x)^j=(x-1)^j$ and $\binom mj/m!=1/(j!(m-j)!)$. This gives the sum. For $0\le j\le m$ every factor $m+a-i$ ($0\le i<m$) in $\binom{m+a}{j}$ and $\binom{m+a}{m-j}$ is at least $a+1>0$. So all coefficients are positive, and the coefficient of $x^m$, $k_m=2^{-m}\sum_j\binom{m+a}j\binom{m+a}{m-j}$, is positive. At $x=1$ only $j=0$ survives, giving $\binom{m+a}{m}=\prod_{i=1}^m(i+a)/i$.

(2) $u^{m+a}$ is even, so its $m$-th derivative has parity $(-1)^m$, and $u^a$ is even.

(3) Integrate by parts $m$ times in $\int (u^{m+a})^{(m)}q$. The boundary terms contain $(u^{m+a})^{(i)}$ for $i\le m-1$. Each is $u^{m+a-i}$ times a polynomial, and $m+a-i\ge a+1>0$, so it vanishes at $\pm1$. The result is a multiple of $\int u^{m+a}q^{(m)}=0$.

(4) Let $s_1<\dots<s_r$ be the points of $(-1,1)$ where $P$ changes sign, and suppose $r<m$. Then $q=\prod(x-s_i)$ has degree $r<m$, and $Pq$ has constant sign and is not identically zero. So $\int u^aPq\ne0$, contradicting (3). Hence $r=m$, and these are all the zeros, each simple.

(5) Let $\mathcal LQ=u^{-a}(u^{a+1}Q')'=uQ''-2(a+1)xQ'$. It maps polynomials of degree at most $m$ into themselves. Integration by parts (the boundary terms vanish because $u^{a+1}(\pm1)=0$) gives
$$
\int u^a(\mathcal LQ_1)Q_2=-\int u^{a+1}Q_1'Q_2'=\int u^aQ_1(\mathcal LQ_2).
$$
For $\deg q<m$ this gives $\int u^a(\mathcal LP)q=\int u^aP(\mathcal Lq)=0$ by (3). So $\mathcal LP$ lies in the one-dimensional orthogonal complement of the polynomials of degree less than $m$, and $\mathcal LP=cP$. The coefficient of $x^m$ is $-m(m-1)k_m-2(a+1)mk_m=-\lambda k_m$, so $c=-\lambda$.

(6) By (3), $h_m=k_m\int u^aPx^m$. By (1.1) and $m$ integrations by parts this equals $k_m2^{-m}\int_{-1}^1u^{m+a}\,dx$. With $x=2s-1$, $\int u^{m+a}=2^{2m+2a+1}\Gamma(m+a+1)^2/\Gamma(2m+2a+2)$. Comparing the coefficients of $z^m$ in the binomial series $(1+z)^{m+a}(1+z)^{m+a}=(1+z)^{2m+2a}$ ($|z|<1$) gives $k_m=2^{-m}\binom{2m+2a}{m}$. Substituting and using $\Gamma(2m+2a+2)=(2m+2a+1)\Gamma(2m+2a+1)$ gives (6). $\square$

**Lemma 1.2 (sizes).** For $m\ge1$: $c\,m^a\le P(1)\le C\,m^a$ and $c\le m h_m\le C$.

*Proof.* $\log P(1)=\sum_{i\le m}\log(1+a/i)$. Since $a/i-a^2/(2i^2)\le\log(1+a/i)\le a/i$, this is $a\log m+O(1)$. For the norm, put $\rho(m)=\Gamma(m+a+1)^2/(\Gamma(m+1)\Gamma(m+2a+1))$. Then
$$
\frac{\rho(m+1)}{\rho(m)}=\frac{(m+a+1)^2}{(m+1)(m+2a+1)}=1+\frac{a^2}{(m+1)(m+2a+1)}\in\Bigl[1,\,1+\frac{a^2}{(m+1)^2}\Bigr].
$$
Hence $\rho(0)\le\rho(m)\le\rho(0)e^{a^2\pi^2/6}$, with $\rho(0)=\Gamma(a+1)^2/\Gamma(2a+1)>0$. Also $m/(2m+2a+1)\in[c,1/2]$. $\square$

(By Stirling's formula, [DLMF 5.11.12](https://dlmf.nist.gov/5.11.E12), in fact $P(1)\sim m^a/\Gamma(a+1)$ and $mh_m\to2^{2a}$. Neither limit is needed. See Remark 7.4.)

**Lemma 1.3 ($|P|\le P(1)$; Szegő Theorem 7.32.1).** For $a\ge-1/2$, $|P(x)|\le P(1)$ on $[-1,1]$.

*Proof.* Let $f=P^2+uP'^2/\lambda$. Using Lemma 1.1(5) in the form $uP''=2(a+1)xP'-\lambda P$,
$$
f'=2PP'+\frac{-2xP'^2+2P'\bigl(2(a+1)xP'-\lambda P\bigr)}{\lambda}=\frac{(4a+2)\,x\,P'^2}{\lambda}.
$$
So $f$ decreases on $[-1,0]$ and increases on $[0,1]$. Therefore $P(x)^2\le f(x)\le\max(f(-1),f(1))=P(1)^2$, using parity. $\square$

---

## 2. Exact identities

Put $w=uP$, which has the simple zeros $T=T_n(a)$, and for $t\in T$
$$
E(t)=\frac{w''(t)}{w'(t)},\qquad v(t)=\frac1{w'(t)^2},\qquad
H_r(t)=\int_{-1}^1\frac{u(x)^rP(x)^2}{t-x}\,dx\ (r=1,2),\qquad V_m=\int_{-1}^1uP^2\,dx .
$$
Write $t_j=\cos\theta_j$ with $0<\theta_1<\dots<\theta_m<\pi$, $u_j=u(t_j)$, $v_j=v(t_j)$, $E_j=E(t_j)$, and $D_m=2-I_n(a)$.

*Every integral above is an ordinary Lebesgue integral.* At an interior node $t_j$, $P(x)^2/(t_j-x)=P(x)\cdot P(x)/(t_j-x)$ is a polynomial. At $t=\pm1$, $u(x)^2/(\pm1-x)=\pm(1\pm x)u(x)$. In particular $H_2(1)=\int(1+x)uP^2=V_m$, since $xuP^2$ is odd.

**Lemma 2.1 (Fejér's identity).** For any distinct nodes $X$ with node polynomial $w_X$,
$$
2-I(X)=\sum_{t\in X}E(t)\,v(t)\int_{-1}^1\frac{w_X(x)^2}{t-x}\,dx .
$$

For the Hermite identity used in the proof, Jin cites Brutman and Toledano (1997), Theorem 2.1, Eq. (7). [Jin, §6.2](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf)

*Proof.* $\ell_t(x)=w_X(x)/(w_X'(t)(x-t))$. From $w_X(x)=w_X'(t)(x-t)\ell_t(x)$, differentiating twice at $x=t$ gives $w_X''(t)=2w_X'(t)\ell_t'(t)$, so $E(t)=2\ell_t'(t)$. Consider
$$
\Phi(x)=\sum_{t\in X}\bigl(1-E(t)(x-t)\bigr)\ell_t(x)^2-1,
$$
a polynomial of degree at most $2n-1$. At a node $s$, $\Phi(s)=0$, and $\Phi'(s)=-E(s)+2\ell_s'(s)=0$, since for $t\ne s$ the square $\ell_t^2$ has a double zero at $s$. So $\Phi$ has $n$ double zeros and $\Phi\equiv0$. Integrate over $[-1,1]$ and use $(t-x)\ell_t(x)^2=v(t)w_X(x)^2/(t-x)$. $\square$

**Lemma 2.2 (node data).**

1. At interior nodes, $w'(t_j)=u_jP'(t_j)$ and $E_j=2(a-1)t_j/u_j$.
2. At the endpoints, $w'(\pm1)=\mp2P(\pm1)$, $v(\pm1)=1/(4P(1)^2)$, $E(\pm1)=\pm\bigl(1+\lambda/(a+1)\bigr)$, and $H_2(\pm1)=\pm V_m$.

Consequently
$$
D_m=2E(1)v(1)V_m+2(a-1)\sum_{j=1}^m\frac{t_jv_j}{u_j}H_2(t_j).
\tag{2.1}
$$

*Proof.* (1) At a zero of $P$: $w'=uP'$ and $w''=2u'P'+uP''=-4xP'+2(a+1)xP'$ by Lemma 1.1(5). (2) $w'(1)=u'(1)P(1)=-2P(1)$ and $w''(1)=-2P(1)-4P'(1)$. At $x=1$ the differential equation gives $2(a+1)P'(1)=\lambda P(1)$. Parity of $w$ gives $E(-1)=-E(1)$, $v(-1)=v(1)$ and $H_2(-1)=-H_2(1)$. Insert into Lemma 2.1. Since $w=-k_mw_X$, and $E$ and $v\,w^2$ do not change when $w$ is scaled, Lemma 2.1 holds with $w$ in place of $w_X$, and $w^2=u^2P^2$. $\square$

### 2.1 Cancellation of the apparent endpoint pole

**Lemma 2.3.** $\displaystyle\sum_{t\in T}t\,E(t)\,v(t)=\sum_{t\in T}v(t)$, and $H_2(t_j)=t_jV_m+u_jH_1(t_j)$. Consequently
$$
D_m=V_m\sum_{t\in T}v(t)+2(a-1)\sum_{j=1}^mt_jv_jH_1(t_j).
\tag{2.2}
$$

*Proof.* Near a simple zero $t$ of $w$, $w(z)=w'(t)(z-t)\bigl(1+\tfrac12E(t)(z-t)+O((z-t)^2)\bigr)$, so
$$
\frac1{w(z)^2}=\frac{v(t)}{(z-t)^2}-\frac{E(t)v(t)}{z-t}+O(1).
$$
The difference between $1/w^2$ and the sum of these principal parts over $t\in T$ is entire and tends to $0$ at infinity, so it vanishes. Since $\deg w=n\ge3$, $1/w(z)^2=O(z^{-6})$. Expanding the principal parts at infinity, $v(t)/(z-t)^2=v(t)z^{-2}+O(z^{-3})$ and $E(t)v(t)/(z-t)=E(t)v(t)z^{-1}+tE(t)v(t)z^{-2}+O(z^{-3})$. The coefficient of $z^{-2}$ gives the first identity.

For the second, $u(x)=u(t)+(t-x)(t+x)$, so $u(x)^2/(t-x)=u(t)u(x)/(t-x)+(t+x)u(x)$. Integrate against $P^2$ and use that $xuP^2$ is odd.

Insert into (2.1). The endpoint term $2E(1)v(1)V_m$ equals $V_m\sum_{t=\pm1}tE(t)v(t)$. The interior term becomes $2(a-1)V_m\sum_jt_j^2v_j/u_j+2(a-1)\sum_jt_jv_jH_1(t_j)$, and $2(a-1)t_j^2/u_j=t_jE_j$. So
$$
D_m=V_m\sum_{t\in T}tE(t)v(t)+2(a-1)\sum_jt_jv_jH_1(t_j),
$$
and the first identity turns this into (2.2). $\square$

**Remark 2.4 (why this cancellation is needed).** For $1/2<a<1$, Lemma 1.2 and Lemma 5.3 below give $mV_m\to\tfrac12\kappa M_{1/2-a}>0$ (with $\kappa=\lim\kappa_m$, Remark 7.4), while $E(1)\sim m^2/(a+1)$ and $v(1)=1/(4P(1)^2)\asymp m^{-2a}$. So $m\cdot2E(1)v(1)V_m\asymp m^{2-2a}\to\infty$. The interior sum in (2.1) must then tend to $-\infty$ at the same rate. Formula (2.2) performs this cancellation exactly: the divergent part $V_m\sum_T tEv$ is replaced by $V_m\sum_Tv$, which is bounded. (Numerically, at $a=0.6$ the endpoint term in $m D_m$ is $4.24,\ 12.9,\ 39.3$ for $m=20,80,320$, growing like $m^{0.8}$, while $nD_m$ is $0.467,\ 0.378,\ 0.350$, tending to $c(0.6)=0.3394$.) For $a>1$ the endpoint term tends to zero by itself (Lemma 5.2), and (2.1) is used directly.

### 2.2 Removal of the apparent pole at the nodes

**Lemma 2.5.** Let $r\in\{1,2\}$ and $k=r-a$. For every interior node,
$$
H_r(t_j)=\int_{-1}^1u(x)^aP(x)^2L_k(t_j,x)\,dx,\qquad
L_k(t,x)=\frac{u(x)^k-u(t)^k}{t-x}.
\tag{2.3}
$$

*Proof.* $P(x)/(t_j-x)$ is a polynomial of degree $m-1$, so by Lemma 1.1(3), $\int u^aP^2/(t_j-x)\,dx=0$. Multiply by $u(t_j)^k$ and subtract from $H_r(t_j)=\int u^aP^2u^k/(t_j-x)$. $\square$

The kernel $L_k(t,\cdot)$ is bounded for $t\in(-1,1)$ and $k\ge0$ (Lemma 4.1). So (2.3) expresses $H_r(t_j)$ as an integral with no singularity at $x=t_j$. So no principal value is needed at the nodes.

### 2.3 The two regimes

We use
$$
r=2,\ k=2-a\in(0,1)\quad(1<a<2);\qquad r=1,\ k=1-a\in[0,1/2)\quad(1/2<a\le1).
\tag{2.4}
$$
Put
$$
S_m=2(a-1)\sum_{j=1}^mt_jv_ju_j^{1-r}H_r(t_j).
$$
Then (2.1) and (2.2) read
$$
D_m=2E(1)v(1)V_m+S_m\quad(1<a<2),\qquad D_m=V_m\sum_{t\in T}v(t)+S_m\quad(1/2<a\le1).
\tag{2.5}
$$
At $a=1$, $k=0$, so $L_0\equiv0$ and $S_m=0$. Then (2.1) gives $D_m=2E(1)v(1)V_m=2/(2m+3)=2/(2n-1)$, the known exact value of $2-I_n(1)$. (Compute with $P(1)=m+1$, $E(1)=1+m(m+3)/2$ and $V_m=h_m=8(m+1)/((2m+3)(m+2))$.)

---

## 3. The Liouville normal form

Put
$$
N=m+a+\tfrac12,\quad c_a=a^2-\tfrac14\in(0,\tfrac{15}4),\quad \varepsilon_a=1-\frac{c_a}4\in(\tfrac1{16},1),
$$
$$
y(\theta)=\sqrt m\,\sin^{a+1/2}\theta\,P(\cos\theta),\qquad Q(\theta)=N^2-\frac{c_a}{\sin^2\theta}\qquad(0<\theta<\pi).
$$

**Lemma 3.1.** $y''+Qy=0$ on $(0,\pi)$, $y(\pi-\theta)=(-1)^my(\theta)$, and the zeros of $y$ in $(0,\pi)$ are exactly the simple zeros $\theta_1,\dots,\theta_m$. Moreover $y(\theta)>0$ near $0$, and as $\theta\downarrow0$, $y=O(\theta^{a+1/2})$ and $y'=O(\theta^{a-1/2})$.

*Proof.* Let $p(\theta)=P(\cos\theta)$. Then $p'=-\sin\theta\,P'$ and $p''=\sin^2\theta\,P''-\cos\theta\,P'$. Lemma 1.1(5) becomes $p''+(2a+1)\cot\theta\,p'+\lambda p=0$. Put $\beta=a+\tfrac12$ and $y=\sqrt m\,s^\beta p$ with $s=\sin\theta$. Then
$$
y''/\sqrt m=\beta(\beta-1)s^{\beta-2}\cos^2\theta\,p-\beta s^\beta p+2\beta s^{\beta-1}\cos\theta\,p'+s^\beta p''.
$$
Substituting $s^\beta p''=-2\beta s^{\beta-1}\cos\theta\,p'-\lambda s^\beta p$ and $\cos^2\theta=1-s^2$ gives $y''=y\bigl[\beta(\beta-1)/s^2-\beta^2-\lambda\bigr]$. Finally $\beta(\beta-1)=c_a$ and $\beta^2+\lambda=N^2$. Parity follows from Lemma 1.1(2). The remaining claims follow from Lemma 1.1(1),(4) and $a>1/2$. $\square$

### 3.1 Spacing of the zeros (Sturm comparison)

**Lemma 3.2.** $\theta_1>\pi/N$, $\theta_{j+1}-\theta_j>\pi/N$ for $1\le j<m$, and $\pi-\theta_m>\pi/N$. Consequently
$$
\theta_j>\frac{j\pi}N,\qquad \pi-\theta_{m+1-j}>\frac{j\pi}N,\qquad \hat\theta_j>\frac\pi N\ \text{for all } j,
\qquad \#\{j:\hat\theta_j<s\}<\frac{2Ns}{\pi}.
\tag{3.1}
$$

*Proof.* Let $\alpha<\beta$ be consecutive zeros of $y$, or $\alpha=0$ and $\beta=\theta_1$, and suppose $\beta-\alpha\le\pi/N$. Replacing $y$ by $-y$ if necessary, $y>0$ on $(\alpha,\beta)$, so $y'(\beta)\le0$. Let $z(\theta)=\sin(N(\theta-\alpha))$, which is positive on $(\alpha,\beta)$ with $z(\beta)\ge0$, and put $W=y'z-yz'$. Then
$$
W'=y''z-yz''=(N^2-Q)\,yz=\frac{c_a}{\sin^2\theta}\,yz>0\quad\text{on }(\alpha,\beta).
$$
If $\alpha>0$ then $W(\alpha)=0$. If $\alpha=0$ then $W(\theta)\to0$ as $\theta\downarrow0$, by Lemma 3.1 and $z=O(\theta)$, $z'=O(1)$. Hence $W(\beta)>0$. But $W(\beta)=y'(\beta)z(\beta)\le0$, a contradiction. The last gap follows by the symmetry $y(\pi-\theta)=\pm y(\theta)$. The consequences follow by adding gaps from each end. $\square$

### 3.2 Sonin–Prüfer variables

On $J:=[\pi/N,\pi-\pi/N]$, (0.2) gives $\sin\theta\ge2/N$, so $c_a/\sin^2\theta\le c_aN^2/4$ and
$$
Q\ge\varepsilon_aN^2\quad\text{on }J.
\tag{3.2}
$$
Let $J^\circ\supset J$ be the open interval on which $Q>0$. Since $(y,y')$ never vanishes simultaneously, there are $C^1$ functions $R>0$ and $\psi$ on $J^\circ$ with
$$
y=R\cos\psi,\qquad y'=-\sqrt Q\,R\sin\psi .
$$

**Lemma 3.3.** On $J^\circ$,
$$
(R^2)'=-\frac{Q'}{Q}R^2\sin^2\psi,\qquad \psi'=\sqrt Q-\frac{Q'}{4Q}\sin2\psi .
\tag{3.3}
$$
Put $\kappa_m=R(\pi/2)^2$. There are constants $C_1,C_3,C_4,C_5$ and $K\ge\pi$, depending only on $a$, such that:

- (a) on $J$: $\kappa_m\le R^2\le\kappa_m\,Q(\pi/2)/Q(\theta)\le\kappa_m\min\bigl\{\varepsilon_a^{-1},\,1+C_3(N\hat\theta)^{-2}\bigr\}$;
- (b) on $J$: $|Q'/Q|\le C_1N^{-2}\hat\theta^{-3}$ and $|\psi'-N|\le C_4N^{-1}\hat\theta^{-2}$;
- (c) on $J_K:=[K/N,\pi-K/N]$: $N/2\le\psi'\le2N$ and $|\psi''|\le C_5N^{-1}\hat\theta^{-3}$.

*Proof.* Put $Z=y'/\sqrt Q=-R\sin\psi$. Then $y'=\sqrt Q\,Z$ and $Z'=-\sqrt Q\,y-ZQ'/(2Q)$. Hence $(R^2)'=2yy'+2ZZ'=-Z^2Q'/Q$. Also $\psi=-\arg(y+iZ)$, so $\psi'=-(yZ'-Zy')/R^2=\sqrt Q+(yZ/R^2)\,Q'/(2Q)$, and $yZ/R^2=-\tfrac12\sin2\psi$. This proves (3.3).

$Q'=2c_a\cos\theta/\sin^3\theta$ is $\ge0$ on $(0,\pi/2]$, so $R^2$ is nonincreasing there and $R(\theta)^2\ge\kappa_m$ for $\theta\le\pi/2$. Also $(\log R^2)'\ge-Q'/Q$, and integrating from $\theta$ to $\pi/2$ gives $R(\theta)^2\le\kappa_mQ(\pi/2)/Q(\theta)$. Here $y^2$, $y'^2$ and $Q$ are symmetric about $\pi/2$, so $R^2$ is too, and the bounds hold on all of $J$. On $J$, $Q(\pi/2)\le N^2$ and (3.2) give the factor $\varepsilon_a^{-1}$. Also
$$
\frac{Q(\pi/2)}{Q(\theta)}=1+\frac{c_a(\sin^{-2}\theta-1)}{Q(\theta)}\le1+\frac{c_a\pi^2}{4\varepsilon_a}(N\hat\theta)^{-2}
$$
by (0.2) and (3.2). This proves (a) with $C_3=c_a\pi^2/(4\varepsilon_a)$.

For (b): $|Q'|\le2c_a/\sin^3\theta\le c_a\pi^3/(4\hat\theta^3)$, and (3.2) gives $C_1=c_a\pi^3/(4\varepsilon_a)$. Next,
$$
|\sqrt Q-N|=\frac{c_a/\sin^2\theta}{N+\sqrt Q}\le\frac{c_a\pi^2}{4N\hat\theta^2},
\qquad
\Bigl|\frac{Q'}{4Q}\Bigr|\le\frac{C_1}{4N^2\hat\theta^3}\le\frac{C_1}{4\pi N\hat\theta^2},
$$
the last because $N\hat\theta\ge\pi$ on $J$. So $C_4=c_a\pi^2/4+C_1/(4\pi)$ works.

For (c): choose $K\ge\pi$ with $K^2\ge4C_4$. On $J_K$, (b) gives $|\psi'-N|\le C_4N/K^2\le N/4$. Differentiate (3.3):
$$
\psi''=\frac{Q'}{2\sqrt Q}-\Bigl(\frac{Q'}{4Q}\Bigr)'\sin2\psi-\frac{Q'}{2Q}\,\psi'\cos2\psi .
$$
Here $|Q''|\le8c_a/\sin^4\theta\le c_a\pi^4/(2\hat\theta^4)$ and $\sqrt Q\ge\sqrt{\varepsilon_a}N$. So the three terms are at most $C/(N\hat\theta^3)$, $C/(N^2\hat\theta^4)+C/(N^4\hat\theta^6)$, and $C/(N^2\hat\theta^3)\cdot2N$. Since $N\hat\theta\ge K\ge1$, all are at most $C/(N\hat\theta^3)$. $\square$

*No value of the phase is used.* Lemma 3.3 says nothing about $\psi(\pi/2)$, and no later step needs it. Every later estimate uses only $y=R\cos\psi$ (through $y^2=\tfrac12R^2(1+\cos2\psi)$ and its zeros), $y'^2$ at zeros, $\psi'$ and $\psi''$, and the fact that consecutive zeros differ by exactly $\pi$ in $\psi$. This is why no Darboux initial data at $\theta=\pi/2$ are required.

### 3.3 Node derivatives and weights

**Lemma 3.4.** For every node $t_j$,
$$
y'(\theta_j)^2=N^2\kappa_m(1+\rho_j),\qquad
-\min\Bigl\{1-\varepsilon_a,\ \frac{C_6}{(N\hat\theta_j)^2}\Bigr\}\le\rho_j\le0,\qquad C_6=\frac{c_a\pi^2}4,
\tag{3.4}
$$
$$
v_j=\frac{m\,\sin^{2a-1}\theta_j}{N^2\kappa_m(1+\rho_j)}.
\tag{3.5}
$$

*Proof.* By (3.1), $\theta_j\in J$. Since $y(\theta_j)=0$, $\cos\psi=0$ there, so $y'(\theta_j)^2=Q(\theta_j)R(\theta_j)^2$. By Lemma 3.3(a), $Q(\theta_j)\kappa_m\le QR^2\le Q(\pi/2)\kappa_m\le N^2\kappa_m$. Also $Q(\theta_j)\ge\varepsilon_aN^2$ by (3.2), and $Q(\theta_j)\ge N^2-C_6\hat\theta_j^{-2}$ by (0.2). This proves (3.4). For (3.5): since $P(t_j)=0$, $y'(\theta_j)=-\sqrt m\,\sin^{a+3/2}\theta_j\,P'(t_j)$. Then $v_j=(u_jP'(t_j))^{-2}=m\sin^{2a+3}\theta_j/(\sin^4\theta_j\,y'(\theta_j)^2)$ by Lemma 2.2(1). $\square$

So $\varepsilon_aN^2\kappa_m\le y'(\theta_j)^2\le N^2\kappa_m$ at *every* node, including those within $O(1/m)$ of $\pm1$, with explicit constants. No Mehler–Heine compactness argument is needed. Once $\kappa_m\asymp1$ (Lemma 3.6),
$$
v_j\le C\,\frac{\sin^{2a-1}\theta_j}{m}\quad\text{for all } j.
\tag{3.6}
$$

### 3.4 Oscillatory integrals, normalization, global bounds

**Lemma 3.5.** If $[\alpha,\beta]\subset J_K$ and $g$ is absolutely continuous on $[\alpha,\beta]$, then
$$
\Bigl|\int_\alpha^\beta g\cos2\psi\,d\theta\Bigr|\le\frac CN\Bigl(\sup|g|+\int_\alpha^\beta|g'|\Bigr).
$$

*Proof.* On $J_K$, $\psi$ is $C^2$ with $\psi'\ge N/2$. Write $\cos2\psi\,d\theta=(2\psi')^{-1}d(\sin2\psi)$ and integrate by parts:
$$
\int_\alpha^\beta g\cos2\psi=\Bigl[\frac{g\sin2\psi}{2\psi'}\Bigr]_\alpha^\beta-\int_\alpha^\beta\sin2\psi\,\Bigl(\frac{g'}{2\psi'}-\frac{g\psi''}{2\psi'^2}\Bigr).
$$
The boundary term is at most $2\sup|g|/N$, and the $g'$ term at most $N^{-1}\int|g'|$. By Lemma 3.3(c), $|\psi''|/\psi'^2\le4C_5/(N^3\hat\theta^3)$, and $\int_{J_K}\hat\theta^{-3}\,d\theta\le N^2/K^2$. So the last term is at most $2C_5\sup|g|/(NK^2)$. $\square$

**Lemma 3.6 (normalization and global bounds).** For $m$ large, $c\le\kappa_m\le C$. Moreover, for all $m\ge1$ and $\theta\in[0,\pi]$,
$$
y(\theta)^2\le C\,m^{2a+1}\hat\theta^{\,2a+1},
\tag{3.7}
$$
and for $m$ large, $\sup_{[0,\pi]}y^2\le C_y$.

*Proof.* (3.7) follows from Lemma 1.3, Lemma 1.2 and $\sin\theta\le\hat\theta$. Next, $\int_0^\pi y^2\,d\theta=m\int_{-1}^1u^aP^2\,dx=mh_m$, and by symmetry this is $2\int_0^{\pi/2}y^2$. Split $[0,\pi/2]$ at $\pi/N$ and $K/N$.

- On $[0,\pi/N]$, (3.7) gives $y^2\le C$, so the integral is at most $C/N$.
- On $[\pi/N,K/N]$, $y^2\le R^2\le\kappa_m/\varepsilon_a$ by Lemma 3.3(a), so the integral is at most $K\kappa_m/(\varepsilon_aN)$.
- On $[K/N,\pi/2]$, $y^2=\tfrac12R^2(1+\cos2\psi)$. By Lemma 3.3(a), $\int\tfrac12R^2=\tfrac\pi4\kappa_m+O(\kappa_m/N)$. By Lemma 3.5 with $g=R^2/2$, using $\int|(R^2)'|\le\int R^2|Q'/Q|\le C\kappa_m/K^2$, the oscillatory part is $O(\kappa_m/N)$.

Hence $mh_m=\tfrac\pi2\kappa_m(1+O(1/m))+O(1/m)$. Since $c\le mh_m\le C$ (Lemma 1.2), $c\le\kappa_m\le C$ for $m$ large. Finally, $y^2\le R^2\le\kappa_m/\varepsilon_a$ on $J$, and $y^2\le C$ off $J$ by (3.7). $\square$

**Lemma 3.7 (angular density).** For $m$ large and every absolutely continuous $F$ on $[0,\pi]$,
$$
\Bigl|\int_0^\pi F(\phi)\Bigl(y(\phi)^2-\frac{\kappa_m}2\Bigr)\,d\phi\Bigr|\le\frac Cm\Bigl(\sup|F|+\int_0^\pi|F'|\Bigr).
\tag{3.8}
$$

*Proof.* On $[0,\pi]\setminus J_K$ (total length $2K/N$), $|y^2-\kappa_m/2|\le C$, which gives $C\sup|F|/N$. On $J_K$, $y^2-\kappa_m/2=\tfrac12(R^2-\kappa_m)+\tfrac12R^2\cos2\psi$. Lemma 3.3(a) gives $0\le R^2-\kappa_m\le C(N\hat\theta)^{-2}$, whose integral over $J_K$ is $O(1/N)$. For the oscillatory part apply Lemma 3.5 with $g=R^2F/2$, using $\int_{J_K}|g'|\le C\sup|F|\int_{J_K}|Q'/Q|+C\int|F'|\le C(\sup|F|+\int|F'|)$. $\square$

This lemma is where the oscillation of $y^2$ is averaged out. It replaces the uniform Darboux estimate (Szegő Theorem 8.21.13) and gives an error $O(1/m)$ without a logarithm.

**Lemma 3.8 (bulk spacing and Riemann sums).** Let $m$ be large and $K/N\le\delta\le\pi/4$.

- (a) If $\theta_j<\theta_{j+1}$ both lie in $[\delta,\pi-\delta]$, then $\bigl|\theta_{j+1}-\theta_j-\tfrac\pi N\bigr|\le\tfrac\pi N\cdot2C_4(N\delta)^{-2}$.
- (b) $[\delta,\pi-\delta]$ contains nodes, and its first and last nodes lie within $2\pi/N$ of $\delta$ and of $\pi-\delta$ respectively.
- (c) For $\Psi\in C^1[\delta,\pi-\delta]$,
$$
\Bigl|\frac\pi N\sum_{\theta_j\in[\delta,\pi-\delta]}\Psi(\theta_j)-\int_\delta^{\pi-\delta}\Psi\Bigr|
\le C\Bigl(\sup|\Psi|\bigl((N\delta)^{-2}+N^{-1}\bigr)+N^{-1}\sup|\Psi'|\Bigr).
$$

*Proof.* On $[\delta,\pi-\delta]\subset J_K$, $\psi$ is strictly increasing (Lemma 3.3(c)), and $y=0$ exactly where $\psi\in\pi/2+\pi\mathbb Z$. So consecutive nodes in this interval satisfy $\psi(\theta_{j+1})-\psi(\theta_j)=\pi$. Any subinterval on which $\psi$ increases by more than $\pi$ contains a node, and $\psi'\ge N/2$ makes every subinterval of length $2\pi/N$ such an interval. This gives (b), and also $g_j:=\theta_{j+1}-\theta_j\le2\pi/N$. On $[\theta_j,\theta_{j+1}]$, $\hat\theta\ge\delta$, so Lemma 3.3(b) gives $|\pi-Ng_j|\le g_jC_4/(N\delta^2)\le2\pi C_4/(N\delta)^2$. This is (a).

For (c), write $\int_\delta^{\pi-\delta}\Psi$ as the two end pieces, each at most $2\pi\sup|\Psi|/N$ by (b), plus $\sum_j\int_{\theta_j}^{\theta_{j+1}}\Psi$. Each summand differs from $g_j\Psi(\theta_j)$ by at most $g_j^2\sup|\Psi'|/2$, and $\sum g_j^2\le(2\pi/N)\pi$. Also $|g_j-\pi/N|\,|\Psi(\theta_j)|\le\tfrac\pi N2C_4(N\delta)^{-2}\sup|\Psi|$, summed over at most $m\le N$ terms. The last node contributes one more term of size at most $\pi\sup|\Psi|/N$. $\square$

---

## 4. The divided-difference kernel at the nodes

Fix $k\in(0,1)$. Put $s(\phi)=\sin^{2k}\phi=u(\cos\phi)^k$, and for $\theta\in(0,\pi)$
$$
F_\theta(\phi)=L_k(\cos\theta,\cos\phi)=\frac{s(\phi)-s(\theta)}{\cos\theta-\cos\phi},\qquad
g(\theta)=\int_0^\pi F_\theta(\phi)\,d\phi=G(\cos\theta),
$$
where
$$
G(t)=\int_{-1}^1L_k(t,x)\,u(x)^{-1/2}\,dx .
\tag{4.1}
$$
$F_\theta$ is smooth on $(0,\pi)$, including at $\phi=\theta$ where the singularity is removable. It is continuous on $[0,\pi]$ and absolutely continuous, since $s'\in L^1$.

**Lemma 4.1 (uniform kernel bound).** For $t,x\in[-1,1]$ with $t\ne x$, $|L_k(t,x)|\le2\max(u(t),u(x))^{k-1}$. Consequently, with
$$
W_k(d)=\begin{cases}1,&1/2<k<1,\\ 1+\log\dfrac{\pi}{2d},&k=1/2,\\ d^{2k-1},&0<k<1/2,\end{cases}
$$
we have, for every $\theta\in(0,\pi)$,
$$
\int_0^\pi|F_\theta(\phi)|\,d\phi\le C\,W_k(\hat\theta).
\tag{4.2}
$$

*Proof.* Let $U=\max(u(t),u(x))$ and $q=\min(u(t),u(x))/U\in[0,1]$. Since $q^k\ge q$,
$$
|u(x)^k-u(t)^k|=U^k(1-q^k)\le U^{k-1}\cdot U(1-q)=U^{k-1}|u(x)-u(t)|=U^{k-1}|x-t|\,|x+t|.
$$
For (4.2), (0.2) gives $\max(\sin^2\theta,\sin^2\phi)^{k-1}\le C\max(\hat\theta,\hat\phi)^{2k-2}$. Then
$$
\int_0^\pi\max(d,\hat\phi)^{2k-2}\,d\phi=2\Bigl(d^{2k-1}+\int_d^{\pi/2}\sigma^{2k-2}\,d\sigma\Bigr),
$$
which is bounded by $C$, $C(1+\log\frac\pi{2d})$, or $Cd^{2k-1}$ in the three cases. $\square$

**Lemma 4.2 (bulk regularity).** Let $0<\delta\le\pi/4$ and $\theta\in[\delta,\pi-\delta]$. Then
$$
\sup_\phi|F_\theta|\le C\delta^{-2},\qquad \int_0^\pi|\partial_\phi F_\theta|\,d\phi\le C\delta^{-4},\qquad \sup_\phi|\partial_\theta F_\theta(\phi)|\le C\delta^{-4}.
$$
Hence $g\in C^1[\delta,\pi-\delta]$ with $|g|\le C\delta^{-1}$ and $|g'|\le C\delta^{-4}$.

*Proof.* *Near region* $|\phi-\theta|\le\delta/2$. The segment between $\theta$ and $\phi$ lies in $[\delta/2,\pi-\delta/2]$, where $\sin\ge\delta/\pi$, $|s'|\le C\delta^{-1}$ and $|s''|\le C\delta^{-2}$. Write $F_\theta=A/B$ with
$$
A=\int_0^1s'(\theta+\tau(\phi-\theta))\,d\tau,\qquad B=\int_0^1\sin(\theta+\tau(\phi-\theta))\,d\tau\ge\frac\delta\pi .
$$
Both partial derivatives of $A$ are at most $\sup|s''|$, and those of $B$ at most $1$. So $|F_\theta|\le C\delta^{-2}$, and both partial derivatives of $F_\theta$ are at most $C\delta^{-3}+C\delta^{-1}\delta^{-2}$.

*Far region* $|\phi-\theta|>\delta/2$. Here $|\cos\theta-\cos\phi|=2|\sin\frac{\phi+\theta}2|\,|\sin\frac{\phi-\theta}2|\ge2\cdot\frac\delta\pi\cdot\frac{\delta}{2\pi}=\delta^2/\pi^2$. The first factor uses $\frac{\phi+\theta}2\in[\delta/2,\pi-\delta/2]$ and the second uses (0.2). Since $|s|\le1$, $|F_\theta|\le\pi^2\delta^{-2}$. Also
$$
|\partial_\phi F_\theta|\le\pi^2\delta^{-2}|s'(\phi)|+\pi^4\delta^{-4},\qquad |\partial_\theta F_\theta|\le\pi^2\delta^{-2}|s'(\theta)|+\pi^4\delta^{-4}\le C\delta^{-4}.
$$
Since $\int_0^\pi|s'|=2$ ($s$ rises from $0$ to $1$ and falls back), the variation bound follows. Differentiation under the integral is justified by the uniform bound on $\partial_\theta F_\theta$. Finally, $|g|\le CW_k(\delta)\le C\delta^{-1}$ by (4.2). $\square$

**Proposition 4.3 (the node integrals).** Let $k=r-a$ as in (2.4), and $m$ large.

- (a) *Uniform bound at all nodes.* For every $j$, $|mH_r(t_j)|\le C\,W_k(\hat\theta_j)$. In particular, for $1<a<3/2$ (so $1/2<k<1$, which includes $a=5/4$), $\sup_j|mH_2(t_j)|\le C$.
- (b) *Bulk approximation.* If $K/N\le\delta\le\pi/4$ and $\hat\theta_j\ge\delta$, then $\bigl|mH_r(t_j)-\tfrac{\kappa_m}2G(t_j)\bigr|\le C\delta^{-4}/m$.

For $k=0$ ($a=1$), $L_0\equiv0$ gives $H_r(t_j)=0$ and $G\equiv0$, so the statement is trivial there.

*Proof.* With $x=\cos\phi$, $dx=\sin\phi\,d\phi$ and $m\sin\phi\,u(\cos\phi)^aP(\cos\phi)^2=y(\phi)^2$, Lemma 2.5 gives
$$
mH_r(t_j)=\int_0^\pi y(\phi)^2F_{\theta_j}(\phi)\,d\phi .
\tag{4.3}
$$
(a) follows from $y^2\le C_y$ (Lemma 3.6) and (4.2). For (b), $\tfrac{\kappa_m}2G(t_j)=\int\tfrac{\kappa_m}2F_{\theta_j}$, so the difference is the left side of (3.8) with $F=F_{\theta_j}$. Apply Lemma 3.7 and Lemma 4.2. $\square$

At $a=5/4$, (a) is a uniform bound on $mH_2$ at the nodes, and (b) is its local convergence with an explicit rate. No bound at non-node points is needed, because only node values enter $D_m$, and none is asserted here.

---

## 5. Assembling the limit

Throughout this section $a\in(1/2,2)$, $r$ and $k$ are as in (2.4), and
$$
\Lambda_k=\int_{-1}^1t\,u(t)^{-k}\,G(t)\,dt .
\tag{5.1}
$$
This integral converges absolutely. With $t=\cos\theta$ its integrand is $\cos\theta\,\sin^{1-2k}\theta\,g(\theta)\,d\theta$, and $\sin^{1-2k}\theta\,W_k(\hat\theta)$ is integrable on $(0,\pi)$ in all three cases of Lemma 4.1.

Define the tail rate
$$
\omega_k(\delta)=\begin{cases}\delta^{2-2k},&1/2<k<1,\\ \delta(1+\log(1/\delta)),&k=1/2,\\ \delta,&0\le k<1/2.\end{cases}
$$

**Proposition 5.1 (the interior sum).** For $m$ large and $K/N\le\delta\le\pi/4$,
$$
\Bigl|mS_m-\frac{a-1}\pi\Lambda_k\Bigr|\le C\Bigl(\omega_k(\delta)+\frac{\delta^{-5}}m\Bigr).
$$

*Proof.* At $a=1$ both sides vanish. Otherwise write $mS_m=\sum_j\sigma_j$ with $\sigma_j=2(a-1)t_jv_ju_j^{1-r}\,mH_r(t_j)$. Since $u_j^{1-r}=\sin^{2-2r}\theta_j$ and $2a-1+2-2r=1-2k$, (3.5) gives
$$
v_ju_j^{1-r}=\frac{m\,\sin^{1-2k}\theta_j}{N^2\kappa_m(1+\rho_j)}\le C\frac{\sin^{1-2k}\theta_j}m .
\tag{5.2}
$$

*Edge nodes* ($\hat\theta_j<\delta$). By (5.2) and Proposition 4.3(a), $|\sigma_j|\le Cm^{-1}\sin^{1-2k}\theta_j\,W_k(\hat\theta_j)$. Count from each end using (3.1): the $i$-th node from an end has $\hat\theta>i\pi/N$, and $i<N\delta/\pi$.

- If $1/2<k<1$, $\sin^{1-2k}\theta_j\le C\hat\theta_j^{1-2k}$, which is decreasing in $\hat\theta_j$. So $\sum|\sigma_j|\le\frac Cm\sum_{i<N\delta/\pi}(i\pi/N)^{1-2k}\le\frac CmN\int_0^\delta\sigma^{1-2k}d\sigma\le C\delta^{2-2k}$.
- If $k=1/2$, the summand is at most $Cm^{-1}(1+\log\frac{N}{2i})$, and the same comparison gives $C\delta(1+\log(1/\delta))$.
- If $0<k<1/2$, $\sin^{1-2k}\theta_j\,\hat\theta_j^{2k-1}\le1$, so each $|\sigma_j|\le C/m$, and there are fewer than $2N\delta/\pi$ such nodes, giving $C\delta$.

*Bulk nodes* ($\hat\theta_j\ge\delta$). Put $\Psi(\theta)=\cos\theta\,\sin^{1-2k}\theta\,g(\theta)$. By (5.2) and Proposition 4.3(b),
$$
\sigma_j=(a-1)\frac m{N^2}\Psi(\theta_j)+e_j,\qquad
|e_j|\le\frac Cm\delta^{-1}\Bigl(|g(\theta_j)|\frac{|\rho_j|}{1+\rho_j}+\frac{\delta^{-4}}m\Bigr)\le C\frac{\delta^{-5}}{m^2},
$$
using $\sin^{1-2k}\le C\delta^{-1}$, $|g|\le C\delta^{-1}$, and $|\rho_j|/(1+\rho_j)\le C(N\delta)^{-2}$ by (3.4). There are at most $m$ bulk nodes, so $\sum|e_j|\le C\delta^{-5}/m$. On $[\delta,\pi-\delta]$, $|\Psi|\le C\delta^{-2}$, and by Lemma 4.2 with $|(\cos\theta\sin^{1-2k}\theta)'|\le C\delta^{-2}$, $|\Psi'|\le C\delta^{-5}$. Lemma 3.8(c) then gives
$$
(a-1)\frac m{N^2}\sum_{\hat\theta_j\ge\delta}\Psi(\theta_j)=\frac{(a-1)m}{\pi N}\Bigl(\int_{\hat\theta\ge\delta}\Psi\,d\theta+O(\delta^{-5}/m)\Bigr).
$$
Since $m/N=1+O(1/m)$ and $\int_0^\pi|\Psi|\le C$, this equals $\frac{a-1}\pi\int_{\hat\theta\ge\delta}\Psi+O(\delta^{-5}/m)$.

*Tail of the limit.* By (4.2), $\int_{\hat\theta<\delta}|\Psi|\le C\int_0^\delta\sin^{1-2k}\sigma\,W_k(\sigma)\,d\sigma\le C\omega_k(\delta)$, by the same three computations. Finally $\int_0^\pi\Psi\,d\theta=\Lambda_k$, by $t=\cos\theta$ and $\sin^{-2k}\theta=u(t)^{-k}$. $\square$

**Lemma 5.2 (endpoint term, $1<a<2$).**
$$
0\le m\cdot2E(1)v(1)V_m\le C\Bigl(m^{2-2a}+\frac{1+\log m}m\Bigr).
$$

*Proof.* $E(1)=1+\lambda/(a+1)\le Cm^2$ and $v(1)=1/(4P(1)^2)\le Cm^{-2a}$ by Lemma 1.2. Also $mV_m=\int_0^\pi m\sin^3\phi\,P(\cos\phi)^2\,d\phi$, which is twice the integral over $[0,\pi/2]$. On $[0,1/m]$, Lemmas 1.2 and 1.3 bound the integrand by $Cm^{2a+1}\phi^3$, with integral $Cm^{2a-3}$. On $[1/m,\pi/2]$ the integrand is $y^2\sin^{2-2a}\phi\le C\phi^{2-2a}$, with integral $O(1)$ for $a<3/2$, $O(\log m)$ for $a=3/2$, and $O(m^{2a-3})$ for $a>3/2$. Multiply by $Cm^{2-2a}$. $\square$

At $a=5/4$ this term is $O(m^{-1/2})$.

**Lemma 5.3 (first term, $1/2<a\le1$).** For $m$ large and $K/N\le\delta\le\pi/4$,
$$
\Bigl|mV_m\sum_{t\in T}v(t)-\frac{M_{1/2-a}\,M_{a-1}}{2\pi}\Bigr|\le C\Bigl(\delta^{2a}+\frac{\delta^{-1}}m\Bigr).
$$

*Proof.* $mV_m=\int_0^\pi y^2\sin^{2-2a}\phi\,d\phi$. Apply Lemma 3.7 with $F=\sin^{2-2a}$. Here $\sup|F|=1$, $\int|F'|\le2$, and $\int_0^\pi F=M_{1/2-a}$. This gives $mV_m=\frac{\kappa_m}2M_{1/2-a}+O(1/m)$.

Next, $2v(1)=1/(2P(1)^2)=O(m^{-2a})$. By (3.5), $\sum_jv_j=\frac m{N^2\kappa_m}\sum_j\Psi_v(\theta_j)(1+\rho_j)^{-1}$ with $\Psi_v=\sin^{2a-1}$. Edge nodes contribute at most $\frac Cm\cdot\frac{2N\delta}\pi\cdot\delta^{2a-1}\le C\delta^{2a}$. For bulk nodes, $|(1+\rho_j)^{-1}-1|\le C(N\delta)^{-2}$, $\sup|\Psi_v|\le1$ and $\sup|\Psi_v'|\le C\delta^{-1}$. Lemma 3.8(c) and $\int_{\hat\theta<\delta}\Psi_v\le C\delta^{2a}$ give
$$
\sum_{t\in T}v(t)=\frac{m}{N\pi\kappa_m}\,M_{a-1}+O\Bigl(\delta^{2a}+\frac{\delta^{-1}}m\Bigr),
$$
since $\int_0^\pi\sin^{2a-1}=M_{a-1}$ and $(N\delta)^{-2}\le\delta^{-1}/m$. Multiply, using $c\le\kappa_m\le C$. The factor $\kappa_m$ cancels, and $m/N=1+O(1/m)$. $\square$

### 5.1 Proof of Theorem 1, with the error budget

In §6 we prove
$$
c(a)=\frac{a-1}\pi\Lambda_{2-a}\quad(1<a<2),\qquad
c(a)=\frac{M_{1/2-a}M_{a-1}}{2\pi}+\frac{a-1}\pi\Lambda_{1-a}\quad(1/2<a\le1).
\tag{5.3}
$$
By (2.5),
$$
mD_m-c(a)=\begin{cases}
m\cdot2E(1)v(1)V_m+\Bigl(mS_m-\frac{a-1}\pi\Lambda_k\Bigr),&1<a<2,\\[4pt]
\Bigl(mV_m\sum_Tv-\frac{M_{1/2-a}M_{a-1}}{2\pi}\Bigr)+\Bigl(mS_m-\frac{a-1}\pi\Lambda_k\Bigr),&1/2<a\le1.
\end{cases}
$$
Each piece is bounded by Lemma 5.2, Lemma 5.3 and Proposition 5.1 for every $\delta\in[K/N,\pi/4]$.

| Source | Bound on its contribution to $mD_m-c(a)$ | Where proved |
|---|---|---|
| Endpoint term, $1<a<2$ | $C(m^{2-2a}+(1+\log m)/m)$ | Lemma 5.2 |
| First term, $1/2<a\le1$ | $C(\delta^{2a}+\delta^{-1}/m)$ | Lemma 5.3 |
| Interior nodes with $\hat\theta_j<\delta$ | $C\omega_k(\delta)$ | Prop. 5.1, edge part |
| Tail of the limiting integral | $C\omega_k(\delta)$ | Prop. 5.1, tail part |
| Bulk weights and node integrals | $C\delta^{-5}/m$ | Prop. 4.3(b), (3.4) |
| Bulk Riemann sum | $C\delta^{-5}/m$ | Lemma 3.8(c), Lemma 4.2 |
| $m/N\to1$ | $C/m$ | n/a |

Choose $\delta=\delta_m=m^{-1/6}$. For $m$ large, $\delta_m\ge K/N$. Then $\omega_k(\delta_m)\to0$, $\delta_m^{2a}\to0$ and $\delta_m^{-5}/m=m^{-1/6}\to0$. Hence $mD_m\to c(a)$. Since $n/m=1+O(1/m)$, $n(2-I_n(a))\to c(a)$, which is (0.1).

At $a=5/4$ we have $k=3/4$ and $\omega_k(\delta)=\delta^{1/2}$. Choosing $\delta=m^{-2/11}$ makes $\delta^{1/2}=\delta^{-5}/m=m^{-1/11}$, and the endpoint term is $O(m^{-1/2})$. So $n(2-I_n(5/4))=c_*+O(n^{-1/11})$. Numerically the error is about $0.066/n$ (see §7.3). The $O(n^{-1/11})$ rate is all that is proved, and only $o(1)$ is needed. $\square$

---

## 6. Evaluation of the limit

### 6.1 A finite Hilbert transform

For $\gamma>-1$ and $t\in(-1,1)$ define
$$
\mathcal H_\gamma(t)=\int_{-1}^1\frac{u(x)^\gamma-u(t)^\gamma}{t-x}\,dx+u(t)^\gamma\log\frac{1+t}{1-t}.
\tag{6.1}
$$
The integral converges absolutely. Since $\int_{|x-t|>\epsilon}dx/(t-x)=\log\frac{1+t}{1-t}$ for $\epsilon<1-|t|$, $\mathcal H_\gamma(t)$ equals the principal value $\mathrm{PV}\int u(x)^\gamma/(t-x)\,dx$. The definition (6.1), however, involves no principal value.

**Lemma 6.1.** $\mathcal H_\gamma$ is odd and $C^1$ on $(-1,1)$, satisfies $u\mathcal H_\gamma'+2\gamma t\mathcal H_\gamma=(2\gamma+1)M_\gamma$, and hence
$$
\mathcal H_\gamma(t)=(2\gamma+1)M_\gamma\,u(t)^\gamma\int_0^tu(\sigma)^{-\gamma-1}\,d\sigma .
\tag{6.2}
$$
In particular $\mathcal H_{-1/2}\equiv0$.

*Proof.* Oddness: substitute $x\to-x$ in (6.1).

*The complex equation.* $F(z)=\int_{-1}^1u(x)^\gamma(z-x)^{-1}\,dx$ is holomorphic on $\mathbb C\setminus[-1,1]$, with $F'(z)=-\int u^\gamma(z-x)^{-2}$. For $\operatorname{Im}z>0$, the function $x\mapsto u(x)^{\gamma+1}/(z-x)$ is absolutely continuous on $[-1,1]$, vanishes at $\pm1$ (since $\gamma+1>0$), and has integrable derivative. So
$$
0=\int_{-1}^1\frac{d}{dx}\frac{u^{\gamma+1}}{z-x}\,dx=-2(\gamma+1)\int\frac{xu^\gamma}{z-x}+\int\frac{u^{\gamma+1}}{(z-x)^2}.
$$
Use $x/(z-x)=z/(z-x)-1$ and $u(x)=u(z)+2z(z-x)-(z-x)^2$, where $u(z)=1-z^2$. This gives
$$
u(z)F'(z)+2\gamma zF(z)=(2\gamma+1)M_\gamma .
\tag{6.3}
$$

*Boundary values.* Fix $0<\epsilon<1$ and $t\in[-1+\epsilon,1-\epsilon]$, and put $z=t+i\eta$ with $\eta>0$. Split
$$
F(z)=\int D(t,x)\,\frac{t-x}{z-x}\,dx+u(t)^\gamma\int_{-1}^1\frac{dx}{z-x},\qquad D(t,x)=\frac{u(x)^\gamma-u(t)^\gamma}{t-x}.
$$
For $|x-t|\le\epsilon/2$, $|D|\le\sup_{[-1+\epsilon/2,1-\epsilon/2]}|(u^\gamma)'|$. For $|x-t|>\epsilon/2$, $|D|\le(2/\epsilon)(u(x)^\gamma+u(t)^\gamma)$. So $|D(t,x)|\le\mu(x):=C_\epsilon(1+u(x)^\gamma)\in L^1$. Since $|1-(t-x)/(z-x)|=\eta/|z-x|$,
$$
\Bigl|\int D\Bigl(1-\frac{t-x}{z-x}\Bigr)\Bigr|\le\int_{|x-t|<\sqrt\eta}\mu+\sqrt\eta\,\|\mu\|_1\longrightarrow0
$$
uniformly in $t$, by absolute continuity of the integral. Also $\int_{-1}^1dx/(z-x)=\operatorname{Log}(z+1)-\operatorname{Log}(z-1)\to\log\frac{1+t}{1-t}-i\pi$ uniformly. Hence $F(t+i\eta)\to F_+(t):=\mathcal H_\gamma(t)-i\pi u(t)^\gamma$ uniformly on $[-1+\epsilon,1-\epsilon]$.

By (6.3), $F'(t+i\eta)=\bigl((2\gamma+1)M_\gamma-2\gamma zF\bigr)/u(z)$. Since $u(z)\to u(t)\ge\epsilon(2-\epsilon)$ uniformly, this converges uniformly to $\bigl((2\gamma+1)M_\gamma-2\gamma tF_+(t)\bigr)/u(t)$. Pass to the limit in $F(t+i\eta)-F(t_0+i\eta)=\int_{t_0}^tF'(\sigma+i\eta)\,d\sigma$. This shows that $F_+$ is $C^1$ and satisfies the real-variable form of (6.3). Its real part is the stated equation for $\mathcal H_\gamma$, since $M_\gamma$, $t$ and $u(t)$ are real.

*Solution.* $(u^{-\gamma}\mathcal H_\gamma)'=u^{-\gamma-1}(u\mathcal H_\gamma'+2\gamma t\mathcal H_\gamma)=(2\gamma+1)M_\gamma u^{-\gamma-1}$. Integrate from $0$, where $\mathcal H_\gamma(0)=0$ by oddness. $\square$

**Lemma 6.2.** For $0<k<1$, the function $G$ of (4.1) satisfies
$$
G=\mathcal H_{k-1/2}-u^k\mathcal H_{-1/2}=\mathcal H_{k-1/2}=2k\,M_{k-1/2}\,u(t)^{k-1/2}\int_0^tu(\sigma)^{-k-1/2}\,d\sigma .
$$

*Proof.* Pointwise in $x\ne t$,
$$
L_k(t,x)u(x)^{-1/2}=\frac{u(x)^{k-1/2}-u(t)^{k-1/2}}{t-x}-u(t)^k\,\frac{u(x)^{-1/2}-u(t)^{-1/2}}{t-x},
$$
since the added terms $-u(t)^{k-1/2}+u(t)^ku(t)^{-1/2}$ cancel. Both quotients are integrable. The logarithmic terms of (6.1) cancel in the same way: $u^{k-1/2}-u^ku^{-1/2}=0$. Then apply Lemma 6.1 with $\gamma=k-1/2$ and $\gamma=-1/2$. $\square$

**Lemma 6.3.** For $0<k<1$, $\Lambda_k=2k\,M_{k-1/2}\,M_{-k}$.

*Proof.* By Lemma 6.2, $t\,u(t)^{-k}G(t)=2kM_{k-1/2}\,t\,u(t)^{-1/2}\int_0^tu(\sigma)^{-k-1/2}\,d\sigma$, which is even in $t$ and nonnegative. By Tonelli,
$$
\Lambda_k=4kM_{k-1/2}\int_0^1u(\sigma)^{-k-1/2}\Bigl(\int_\sigma^1\frac{t\,dt}{\sqrt{u(t)}}\Bigr)d\sigma
=4kM_{k-1/2}\int_0^1u(\sigma)^{-k}\,d\sigma=2kM_{k-1/2}M_{-k},
$$
since $\int_\sigma^1t\,u(t)^{-1/2}\,dt=u(\sigma)^{1/2}$. $\square$

(Numerical check of Lemmas 6.2 and 6.3 by direct quadrature of (4.1), for $k\in\{0.1,0.5,0.75,0.95\}$: agreement to at least 9 digits.)

### 6.2 Proof of (5.3) and of the closed form

By (0.3), $M_\gamma=\sqrt\pi\,\Gamma(\gamma+1)/\Gamma(\gamma+3/2)$.

*Case $1<a<2$*, $k=2-a$. By Lemma 6.3,
$$
\frac{a-1}\pi\Lambda_{2-a}=\frac{2(a-1)(2-a)}\pi M_{3/2-a}M_{a-2}
=2(a-1)(2-a)\frac{\Gamma(5/2-a)}{\Gamma(3-a)}\frac{\Gamma(a-1)}{\Gamma(a-1/2)}
=\frac{2\Gamma(5/2-a)\Gamma(a)}{\Gamma(2-a)\Gamma(a-1/2)},
$$
using $(a-1)\Gamma(a-1)=\Gamma(a)$ and $\Gamma(3-a)=(2-a)\Gamma(2-a)$.

*Case $1/2<a<1$*, $k=1-a$. By Lemma 6.3,
$$
\frac{M_{1/2-a}M_{a-1}}{2\pi}+\frac{a-1}\pi\,2(1-a)M_{1/2-a}M_{a-1}
=\frac{M_{1/2-a}M_{a-1}}\pi\Bigl(\frac12-2(1-a)^2\Bigr)
=\frac{M_{1/2-a}M_{a-1}}\pi\Bigl(\frac32-a\Bigr)(2a-1).
$$
With $M_{1/2-a}M_{a-1}=\pi\,\Gamma(3/2-a)\Gamma(a)/\bigl(\Gamma(2-a)\Gamma(a+1/2)\bigr)$, $(3/2-a)\Gamma(3/2-a)=\Gamma(5/2-a)$ and $(2a-1)/\Gamma(a+1/2)=2/\Gamma(a-1/2)$, this is again $2\Gamma(5/2-a)\Gamma(a)/(\Gamma(2-a)\Gamma(a-1/2))$.

*Case $a=1$.* $M_{-1/2}M_0/(2\pi)=\pi\cdot2/(2\pi)=1=c(1)$.

This proves (5.3), and with §5.1 completes the proof of Theorem 1. $\square$

---

## 7. The maximum, the minimum, and remarks

### 7.1 Proof of Theorem 2

Let $\mathcal R(z)=\Gamma(z+1/2)/\Gamma(z)=\sqrt\pi/B(z,1/2)$ for $z>0$. Then
$$
c(a)=2\,\mathcal R(a-\tfrac12)\,\mathcal R(2-a),
$$
and the two arguments lie in $(0,3/2)$ and sum to $3/2$. The function $z\mapsto B(z,1/2)=\int_0^1\sigma^{z-1}(1-\sigma)^{-1/2}\,d\sigma$ is strictly log-convex on $(0,\infty)$. Indeed, by Hölder,
$$
B\bigl(\tfrac{z_1+z_2}2,\tfrac12\bigr)\le B(z_1,\tfrac12)^{1/2}B(z_2,\tfrac12)^{1/2},
$$
with equality only if $\sigma^{z_1-1}$ and $\sigma^{z_2-1}$ are proportional, that is $z_1=z_2$. A continuous function that is strictly midpoint-convex is strictly convex. Hence
$$
\log c(a)=\log(2\pi)-\log B(a-\tfrac12,\tfrac12)-\log B(2-a,\tfrac12)
$$
is strictly concave on $(1/2,2)$ and invariant under $a\mapsto5/2-a$. Its unique maximum is therefore at $a=5/4$, where $c=2\mathcal R(3/4)^2=2\Gamma(5/4)^2/\Gamma(3/4)^2$. Now $\Gamma(5/4)=\Gamma(1/4)/4$ (DLMF 5.5.1) and $\Gamma(1/4)\Gamma(3/4)=\pi/\sin(\pi/4)=\pi\sqrt2$ (DLMF 5.5.3). So $c_*=2\cdot\frac{\Gamma(1/4)^2}{16}\cdot\frac{\Gamma(1/4)^2}{2\pi^2}=\Gamma(1/4)^4/(16\pi^2)$. Finally $c(1)=2\Gamma(3/2)/\Gamma(1/2)=1$, $c(3/2)=c(1)$ by symmetry, and $c_*>c(1)=1$ by uniqueness of the maximum, with no decimal estimate needed. $\square$

### 7.2 Proof of Corollary 3

**Lemma 7.1 (the minimum is attained).** For $n\ge2$, $\min_XI(X)$ over $n$ distinct nodes in $[-1,1]$ exists.

*Proof.* On the polynomials of degree at most $n-1$, the coefficient of $x^{n-1}$ is a linear functional on a finite-dimensional space, so $|\mathrm{lc}(p)|\le C_n\|p\|_{L^2[-1,1]}$. The leading coefficient of $\ell_i$ is $1/\prod_{j\ne i}(x_i-x_j)$. If $x_{i'}$ is the nearest node to $x_i$, its modulus is at least $1/(2^{n-2}|x_i-x_{i'}|)$. So $I(X)\ge\|\ell_i\|^2\ge\bigl(C_n2^{n-2}\min_{i\ne i'}|x_i-x_{i'}|\bigr)^{-2}$. The sublevel set $\{I\le2\}$ is therefore contained in the compact set of ordered configurations with minimal gap at least some $g_n>0$, on which $I$ is continuous. It is nonempty: for $n\ge3$, $I_n(1)=2-2/(2n-1)<2$ by §2.3, and for $n=2$ the nodes $\pm1$ give $I=4/3$. $\square$

By Lemma 7.1, $\min I\le I_n(5/4)$, and Theorem 1 at $a=5/4$ with Theorem 2 gives the bound. The existence of a minimizer is not needed for the inequality, since $\inf I\le I_n(5/4)$ suffices.

### 7.3 Remarks

**Remark 7.2 (numerical confirmation).** A direct computation, whose scripts are not in this repository, evaluated $n(2-I_n(a))$, with exact-degree quadrature and two independent methods agreeing to $10^{-13}$:

| $a$ | $n=128$ | $n=512$ | $n=2048$ | $c(a)$ |
|---:|---:|---:|---:|---:|
| 0.55 | 0.217372 | 0.193362 | 0.186381 | 0.183672 |
| 1.00 | 1.003922 | 1.000978 | 1.000244 | 1.000000 |
| 1.25 | 1.094771 | 1.094350 | 1.094252 | 1.094220 |
| 1.75 | 0.691094 | 0.686488 | 0.685640 | 0.685420 |

Numerical checks test the ingredients of this proof for $a\in\{0.55,0.75,1,1.25,1.5,1.95\}$ and $m\in\{30,254,1022\}$:

- Node spacing, amplitudes and node derivatives (§3): $N\theta_1/\pi\in[1.02,1.62]$ (so $\theta_1>\pi/N$); minimal gap times $N/\pi\ge1.000000$; $1+\rho_j\in[\varepsilon_a,1]$ (observed range $[0.93,1.00]$); $\sup y^2/\kappa_m\le1/\varepsilon_a$ for each $a$ (largest value $1.18$, at $a=1.95$); $\max|P|/P(1)=1$; $m(\kappa_m-2^{2a+1}/\pi)$ bounded.
- The exact formulas (§2): (2.1) and (2.2) agree to $10^{-12}$, and the decomposition reproduces $nD_m\to c(a)$.
- The closed forms of §6: Lemmas 6.2 and 6.3.

**Remark 7.3 (Gauss–Lobatto characterization).** This is not needed above, but it identifies the nodes. $T_n(a)$ is the Gauss–Lobatto node set for the weight $u^{a-1}$. Exactness: for $\deg f\le2m+1$, divide $f=qw+s$ with $\deg q\le m-1$ and $\deg s\le m+1=n-1$. Then $\int u^{a-1}qw=\int u^aqP=0$ by Lemma 1.1(3), and $s$ is reproduced by interpolation at the $n$ nodes, where $s=f$. Positivity of the weights: apply the rule to $u(x)\bigl(P(x)/(x-t_j)\bigr)^2$ (degree $2m$) and to $(1\pm x)P(x)^2$ (degree $2m+1$). Each is nonnegative and nonzero at exactly one node. Converse: suppose a rule with nodes $\pm1$ and interior nodes with monic node polynomial $\tilde Q$ is exact up to degree $2m+1$ for $u^{a-1}$. For every polynomial $R$ of degree at most $m-1$, $u\tilde QR$ has degree at most $2m+1$ and vanishes at every node, so $\int u^a\tilde QR=0$. Hence $\tilde Q$ is orthogonal for $u^a$, and $\tilde Q=P/k_m$.

**Remark 7.4 (the amplitude cancels).** The amplitude $\kappa_m=R(\pi/2)^2$ enters only through the products in Proposition 5.1 and Lemma 5.3, where it cancels exactly at each $m$. Only $c\le\kappa_m\le C$ is used. In fact the proof of Lemma 3.6 gives $\kappa_m=\frac2\pi mh_m+O(1/m)\to2^{2a+1}/\pi$ by Stirling's formula (DLMF 5.11.12). This is the Darboux amplitude $\kappa=2^{2a+1}/\pi$ of Szegő (8.21.10), recovered here without any initial data at $\theta=\pi/2$.

**Remark 7.5 (consistency with the lower bound).** At $a=5/4$, the limit $\frac{a-1}\pi\Lambda_{3/4}$ equals $-\frac1{4\pi}\int_{-1}^1t\,u(t)^{-3/4}\,\mathrm{PV}\!\int\frac{u(x)^{1/4}}{x-t}\,dx\,dt$. The lower-bound proof ([`lower_bound.md`](lower_bound.md), Lemma 12.4) evaluates the constant independently, as $\frac1{4\pi}\int|\xi|\,|\hat g(\xi)|^2\,d\xi$ with $g=(1-x^2)_+^{1/4}$, by the Weber–Schafheitlin integral. Both evaluations give $\Gamma(1/4)^4/(16\pi^2)$.
