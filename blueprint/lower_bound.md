# Blueprint: a complete proof of the lower bound

## 0. Statement, uniformity, and plan

For $n\ge1$ and distinct nodes $X=(x_1,\dots,x_n)$ in $[-1,1]$, let $l_1,\dots,l_n$ be the Lagrange basis and
$$
I(X)=\int_{-1}^{1}\sum_{i=1}^n l_i(x)^2\,dx,\qquad
c_*=\frac{\Gamma(1/4)^4}{16\pi^2}=1.0942198076\ldots
$$

**Theorem A.**

- **(a) Attainment.** For every $n\ge1$ the infimum $m_n=\inf_X I(X)$ is attained, and $m_n\le2$.
- **(b) Explicit bound.** For every $n\ge1$ and every node set $X$, $I(X)\ge 2-807/n$.
- **(c) Sharp asymptotic lower bound.** $\limsup_{n\to\infty}\max_X n\bigl(2-I(X)\bigr)\le c_*$.

**Uniformity.** Put $\kappa_n=\max_X n(2-I(X))$, which exists by (a), and $\varepsilon_n=\max\{0,\kappa_n-c_*\}$. Part (c) says $\varepsilon_n\to0$. By the definition of $\kappa_n$, every $n$-point node set satisfies
$$
I(X)\ \ge\ 2-\frac{c_*+\varepsilon_n}{n}.
$$
One sequence $\varepsilon_n$ serves every node set. In this precise sense the $o(1/n)$ term is uniform over node sets. The proof of (c) uses compactness, so it gives no rate for $\varepsilon_n$. Theorem A(b) gives an explicit finite-$n$ bound.

The matching upper bound is in the companion document [`upper_bound.md`](upper_bound.md). The nodes $\pm1$ together with the zeros of $P^{(5/4,5/4)}_{n-2}$ give $I=2-c_*/n+o(1/n)$. The same document proves the closed form $c(a)=2\Gamma(5/2-a)\Gamma(a)/(\Gamma(a-1/2)\Gamma(2-a))$ for the Jacobi–Lobatto family. Neither result is used here. Together with Theorem A they give $\lim_n n(2-m_n)=c_*$. [`proof.md`](proof.md) summarizes both proofs and follows them through the Lean development.

Our lower bound shares the structure of §§2–5 of Kaiwen Jin's [manuscript](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf) and reaches the same limit functional. Both arguments use reproducing kernels and the functions $(1-z^2)^{1/2}F$ and $(1-z^2)/F$ in the Hardy space $H^2$. They use the phase law, the top Legendre modes, and the $H^{1/2}$ energy of $(1-x^2)_+^{1/4}$. The finite-$n$ estimate and the proof of the phase law use different arguments. Our AM–GM bound (S5) drops the nonnegative remainder in Jin's exact identity (Theorem 5.4). Jin's Eq. (2.1) gives the stronger explicit bound $I\ge 2-(49+8\pi)/(2n)+1/[n(2n-1)]$ for $n\ge2$.

**Plan.**

- §1 proves (a).
- §§2–4 prove two exact reproduction identities and an equidistribution estimate. Together they give (b).
- §§5–7 take any sequence of node sets with $I\le2$ and extract limit objects. The limits are an analytic envelope $F$ and a joint law $\nu$ of node angle, scaled barycentric weight $t$, and phase $\eta=e^{in\phi}$. The finite residual energy forces the phase law (P4) $tF=-i\sin\phi\,\eta$.
- §8 proves the Legendre and Christoffel asymptotics.
- §§9–10 bound $\limsup n(2-I)$ by a functional of $F$ alone, (T4).
- §§11–12 show this functional is at most $c_*$ for every admissible $F$. The proof smooths $F$, applies an exact cancellation identity and an AM–GM inequality, and removes the endpoint cutoffs with an $H^{1/2}$ scaling estimate.
- §13 combines the pieces.

### Conventions

- **Angles and the basic inner product.** We write $x=\cos\theta$ with $\theta\in[0,\pi]$, $x_i=\cos\phi_i$ with $\phi_i\in[0,\pi]$, and $p_i(\theta)=l_i(\cos\theta)$. We put $s=\sin\theta$. On $[0,\pi]$, $\langle f,g\rangle=\int_0^\pi f g\sin\theta\,d\theta$ and $\|f\|^2=\langle f,f\rangle$. Thus $\int_{-1}^1 f(x)g(x)\,dx=\langle f(\cos\cdot),g(\cos\cdot)\rangle$ and $I=\sum_i\|p_i\|^2$. We use the same notation for polynomials in $x$, for example $\|W\|^2=\int_{-1}^1W^2dx$.
- **The circle.** $\mathbb T=\mathbb R/2\pi\mathbb Z$, and $\hat h(k)=(2\pi)^{-1}\int_{-\pi}^{\pi}h e^{-ik\theta}d\theta$, so Parseval reads $\int_{-\pi}^{\pi}h\bar g=2\pi\sum_k\hat h(k)\overline{\hat g(k)}$. The operator $\Lambda$ multiplies $e^{ik\theta}$ by $|k|$. The conjugate function $\mathcal H$ multiplies it by $-i\operatorname{sgn}k$, and $\Lambda=\frac{d}{d\theta}\mathcal H$. On $\mathbb T$ we also write $s(\theta)=|\sin\theta|$.
- **Hardy space.** $H^2$ is the space of analytic $f=\sum_{k\ge0}a_kz^k$ on the unit disk $\mathbb D$ with $\|f\|_{H^2}^2=\sum|a_k|^2<\infty$. Its boundary function is $f^*$, and $\|f\|_{H^2}^2=(2\pi)^{-1}\int|f^*|^2$.
- **The real line.** $\hat g(\xi)=\int g(x)e^{-ix\xi}dx$. $\mathcal H_{\mathbb R}g(x)=\pi^{-1}\,\mathrm{pv}\!\int g(y)(x-y)^{-1}dy$ has multiplier $-i\operatorname{sgn}\xi$. $\Lambda_{\mathbb R}=\frac{d}{dx}\mathcal H_{\mathbb R}$ has multiplier $|\xi|$. The homogeneous $H^{1/2}$ seminorm is
$$
[g]^2=\iint_{\mathbb R^2}\frac{(g(x)-g(y))^2}{(x-y)^2}\,dx\,dy .
$$
It is the $L^2(\mathbb R^2)$ norm of a linear image of $g$, so it obeys the triangle inequality.
- **Legendre polynomials.** $P_j$ is normalized by $P_j(1)=1$, and $\varphi_j=\sqrt{j+1/2}\,P_j$ is orthonormal on $[-1,1]$. We write $g_b=\binom{2b}{b}4^{-b}=\Gamma(b+\frac12)/(\sqrt\pi\,\Gamma(b+1))$.

### External results used

| Label | Statement used | Source |
|---|---|---|
| [E1] | Weierstrass approximation theorem on $[-1,1]$ | any text |
| [E2] | Prokhorov's theorem, the portmanteau theorem, and convergence of integrals of uniformly integrable continuous functions | Billingsley, *Convergence of Probability Measures*, 2nd ed., Thms 5.1, 2.1, 3.5 |
| [E3] | $C_c(\Omega)$ is dense in $L^2(\mu)$ for a Radon measure $\mu$ on a locally compact Hausdorff space $\Omega$ | Rudin, *Real and Complex Analysis*, 3rd ed., Thm 3.14 |
| [E4] | Lebesgue differentiation: a.e. point of an $L^1_{\rm loc}$ function is a Lebesgue point | Rudin, *RCA*, Thm 7.7 |
| [E5] | Hurwitz's theorem: a locally uniform limit of zero-free analytic functions is zero-free or identically zero | Conway, *Functions of One Complex Variable I*, Ch. VII §2 |
| [E6] | Every $f\in H^p$ has radial limits $f^*$ a.e., with $\|f(r\cdot)-f^*\|_{L^p}\to0$ when $p<\infty$. If $f\not\equiv0$ then $\log|f^*|\in L^1$, so $f^*\ne0$ a.e. | Duren, *Theory of $H^p$ Spaces*, Thm 2.2 |
| [E7] | Canonical (inner–outer) factorization in $H^p$ and its uniqueness | Duren, Thm 2.8 |
| [E8] | If $f\in H^p$ and $f^*\in L^q$ with $q>p$, then $f\in H^q$ | Duren, Thm 2.11 |
| [E9] | Markov's inequality $\|p'\|_{[-1,1]}\le d^2\|p\|_{[-1,1]}$ for $\deg p\le d$ | Borwein–Erdélyi, *Polynomials and Polynomial Inequalities*, Thm 5.1.8 |
| [E10] | Legendre facts: $|P_j|\le1$ on $[-1,1]$ (Szegő (7.21.1)); the differential equation $(1-x^2)y''-2xy'+j(j+1)y=0$; $(1-x^2)P_j'=j(P_{j-1}-xP_j)$; $\|P_j\|^2_{L^2(dx)}=2/(2j+1)$; leading coefficient $\binom{2j}{j}2^{-j}$; Christoffel–Darboux | Szegő, *Orthogonal Polynomials*, §§3.2, 4.7, 7.21; DLMF §§18.3, 18.8, 18.9 |
| [E11] | Gamma function: $\Gamma(z+1)=z\Gamma(z)$ (DLMF 5.5.1); reflection (5.5.3); Gautschi's inequality $x^{1/2}<\Gamma(x+1)/\Gamma(x+\frac12)$ (5.6.4); ratio expansion $\Gamma(m+\frac12)/\Gamma(m+1)=m^{-1/2}(1-\frac1{8m}+O(m^{-2}))$ (5.11.13) | DLMF Ch. 5 |
| [E12] | Bessel functions: Poisson integral $J_\nu(z)=\frac{2(z/2)^\nu}{\sqrt\pi\,\Gamma(\nu+\frac12)}\int_0^1(1-t^2)^{\nu-\frac12}\cos(zt)\,dt$ (DLMF 10.9.4); Weber–Schafheitlin integral (DLMF 10.22.57) | DLMF Ch. 10 |
| [E13] | Grönwall's inequality in integral form | any ODE text |

Szegő, Theorem 8.21.13, contains the first-order Legendre asymptotic of §8 as a special case. We prove what we need directly, because §8 also needs a second-order term and a bound on the ODE energy.

---

## 1. Attainment

**Lemma 1.1.** For every $n\ge1$, $m_n\le2$ and $m_n$ is attained.

*Proof.* At the $n$ Gauss–Legendre nodes with weights $w_k$, the integrand $l_i^2$ has degree $2n-2\le 2n-1$. So $\int l_i^2=\sum_kw_kl_i(x_k)^2=w_i$ and $I=\sum w_i=2$. Hence $m_n\le2$.

The coefficients of every $l_i$ are rational functions of the nodes with nonvanishing denominators away from collisions, so $I$ is continuous on the set of distinct tuples. Suppose $|x_j-x_k|$ is small for some $j\ne k$. The numerator of $l_j$ is a monic polynomial of degree $n-1$. By orthogonality its $L^2(dx)$ norm is at least that of the monic Legendre polynomial of degree $n-1$, a positive number $\mu_{n-1}$. The denominator satisfies $|\prod_{i\ne j}(x_j-x_i)|\le 2^{n-2}|x_j-x_k|$. Therefore
$$
I\ge\|l_j\|^2\ge\mu_{n-1}^2\,4^{-(n-2)}|x_j-x_k|^{-2}.
$$
Consequently the set $\{X\in[-1,1]^n: I(X)\le2\}$, with $I=+\infty$ at collisions, is closed in $[-1,1]^n$. It is therefore compact, and nonempty. The continuous function $I$ attains its minimum on it. $\square$

---

## 2. Two reproduction identities

Define
$$
K_c(\theta,\phi)=1+2\sum_{k=1}^{n-1}\cos k\theta\cos k\phi,\quad
K_s(\theta,\phi)=2\sum_{k=1}^{n-1}\sin k\theta\sin k\phi,\quad
K_{s,+}=K_s+Y,\quad Y=2\sin n\theta\sin n\phi .
$$

**Cosine reproduction.** The function $x\mapsto K_c(\theta,\arccos x)$ is a polynomial of degree at most $n-1$, because $\cos k\phi=T_k(\cos\phi)$. Lagrange interpolation therefore gives $\sum_ip_i(\theta)K_c(\theta,\phi_i)=K_c(\theta,\theta)$. Put
$$
\tau_n=\frac1n\int_0^\pi K_c(\theta,\theta)\sin\theta\,d\theta=2-\frac1n+\frac1{n(2n-1)}. \tag{2}
$$
To verify (2), note $K_c(\theta,\theta)=n+\sum_{k=1}^{n-1}\cos2k\theta$ and $\int_0^\pi\sin\theta\cos2k\theta\,d\theta=-2/(4k^2-1)$. Then
$$
\sum_{k=1}^{n-1}\frac{2}{4k^2-1}=\sum_{k=1}^{n-1}\Bigl(\frac1{2k-1}-\frac1{2k+1}\Bigr)=1-\frac1{2n-1}.
$$
Expand $0\le\sum_i\|p_i-K_c(\cdot,\phi_i)/n\|^2$ and use $\sum_i\langle p_i,K_c(\cdot,\phi_i)\rangle=n\tau_n$. This gives
$$
I\ge2\tau_n-\frac1{n^2}\sum_i\|K_c(\cdot,\phi_i)\|^2. \tag{3}
$$

**Sine reproduction.** Let $\deg p\le n-1$. Since $\sin\theta\,U_{k-1}(\cos\theta)=\sin k\theta$, we can write $\sin\theta\,p(\cos\theta)=\sum_{k=1}^nc_k\sin k\theta$. From $\int_0^\pi\sin k\theta\sin j\theta\,d\theta=\frac\pi2\delta_{jk}$,
$$
\int_0^\pi p(\cos\theta)K_{s,+}(\theta,\phi)\sin\theta\,d\theta=\pi\sum_kc_k\sin k\phi=\pi\sin\phi\,p(\cos\phi). \tag{4}
$$
So $\langle p_i,K_{s,+}(\cdot,\phi_i)\rangle=\pi\sin\phi_i$. Expanding $\|p_i-K_{s,+}(\cdot,\phi_i)/n\|^2\ge0$ and summing gives $I\ge n^{-2}\sum_i(2\pi n\sin\phi_i-\|K_{s,+}(\cdot,\phi_i)\|^2)$. Averaging this with (3) gives
$$
I\ge\tau_n-\frac1{2n^2}\sum_i\mathcal B_n(\phi_i),\qquad
\mathcal B_n(\phi)=\|K_c(\cdot,\phi)\|^2+\|K_{s,+}(\cdot,\phi)\|^2-2\pi n\sin\phi. \tag{5}
$$
Nothing above excludes endpoint nodes. At $\phi=0$ or $\pi$, $K_{s,+}(\cdot,\phi)=0$ and (4) reads $0=0$.

---

## 3. The kernel error

Let $D_m(t)=1+2\sum_{k=1}^m\cos kt=\sin((m+\frac12)t)/\sin(t/2)$ and $a(u)=|\sin u|$ on $\mathbb T$. We have $K_c+K_s=D_{n-1}(\theta-\phi)$ and $K_c-K_s=D_{n-1}(\theta+\phi)$. By the parallelogram law,
$$
\|K_c\|^2+\|K_s\|^2=\tfrac12\int_0^\pi\sin\theta\,[D_{n-1}(\theta-\phi)^2+D_{n-1}(\theta+\phi)^2]\,d\theta=\tfrac12\int_{-\pi}^{\pi}a(\phi+t)D_{n-1}(t)^2\,dt.
$$
The last step substitutes $\theta\mapsto-\theta$ in the second term and uses that $D$ is even. Since $\int_{-\pi}^\pi D_{n-1}^2=2\pi(2n-1)$ and $a(\phi)=\sin\phi$ for $\phi\in[0,\pi]$,
$$
\|K_c\|^2+\|K_s\|^2-\pi(2n-1)\sin\phi=\int_0^\pi\Bigl(\frac{a(\phi+t)+a(\phi-t)}2-a(\phi)\Bigr)D_{n-1}(t)^2\,dt. \tag{6}
$$
Let $d=\min(\phi,\pi-\phi)$.

- For $0\le t\le d$, both $\phi\pm t$ lie in $[0,\pi]$, where $a=\sin$ is concave. So the bracket is $\le0$.
- For $t>d$, the bracket is at most $t$, since $a$ is 1-Lipschitz.
- $|D_{n-1}(t)|\le\min(2n-1,\pi/t)$ on $(0,\pi]$, since $\sin(t/2)\ge t/\pi$.

If $d\ge1/n$, (6) is at most $\int_d^\pi\pi^2t^{-1}dt=\pi^2\log(\pi/d)$. If $d<1/n$, it is at most $\int_0^{1/n}t(2n-1)^2dt+\int_{1/n}^\pi\pi^2t^{-1}dt<2+\pi^2\log(\pi n)$. In both cases
$$
(6)\le 2+\pi^2\mathcal L_n(\phi),\qquad \mathcal L_n(\phi)=\log\frac{\pi}{\max(d,1/n)}. \tag{7}
$$

**The last sine mode.** Let $m_j=\int_0^\pi\sin\theta\cos j\theta\,d\theta$. Then $m_0=2$, $m_j=0$ for odd $j$, $m_j=-2/(j^2-1)$ for even $j\ge2$, and $\sum_{j\ge1}|m_j|=\sum_{k\ge1}2/(4k^2-1)=1$. From $\sin k\theta\sin n\theta=\frac12(\cos(n-k)\theta-\cos(n+k)\theta)$,
$$
2\langle K_s,Y\rangle=4\sin n\phi\sum_{k=1}^{n-1}\sin k\phi\,(m_{n-k}-m_{n+k}),\qquad
\|Y\|^2=2\sin^2n\phi\,(m_0-m_{2n}).
$$
The indices $n-k\in[1,n-1]$ and $n+k\in[n+1,2n-1]$ are all distinct. So $|2\langle K_s,Y\rangle|\le4\sum_{j\ge1}|m_j|=4$, and $\|Y\|^2\le2(2+\frac23)=\frac{16}3$. Since $\|K_{s,+}\|^2=\|K_s\|^2+2\langle K_s,Y\rangle+\|Y\|^2$, combining with (6)–(7) and dropping $-\pi\sin\phi\le0$ gives
$$
\mathcal B_n(\phi)\le\frac{34}3+\pi^2\mathcal L_n(\phi)\qquad(0\le\phi\le\pi). \tag{8}
$$

---

## 4. Equidistribution, the endpoint count, and the bound 807

Throughout this section, $n\ge2$ and $I(X)\le2$. Put $w(x)=\prod_i(x-x_i)$ and
$$
F_n(z)=\prod_{i=1}^n(1-2x_iz+z^2)=\prod_i(1-e^{i\phi_i}z)(1-e^{-i\phi_i}z).
$$

**Lemma 4.1.** $\|2^nw\|_{\infty,[-1,1]}\le M_n:=8n^2$.

*Proof.* Interpolate $T_{n-1}$ at the nodes and compare the coefficients of $x^{n-1}$. This gives $2^{n-2}=\sum_iT_{n-1}(x_i)/w'(x_i)$. Since $|T_{n-1}(x_i)|\le1$, some $i$ has $|w'(x_i)|^{-1}\ge2^{n-2}/n$.

Write $p=\sum_{k<n}c_kP_k$. By Cauchy–Schwarz,
$$
|p(x)|\le\sum|c_k|\le\Bigl(\sum c_k^2\tfrac{2}{2k+1}\Bigr)^{1/2}\Bigl(\sum_{k<n}\tfrac{2k+1}2\Bigr)^{1/2}=\tfrac{n}{\sqrt2}\|p\|.
$$
Since $\|l_i\|^2\le I\le2$, this gives $\|l_i\|_\infty\le n$. Finally $w(x)=(x-x_i)l_i(x)w'(x_i)$, so $|w|\le2n\cdot n\cdot2^{2-n}$. $\square$

**Lemma 4.2.** For every integer $k\ge1$, $|\sigma_k|\le2k\log M_n$, where $\sigma_k=\sum_i\cos k\phi_i$.

*Proof.* On $|z|=1$, $|F_n(e^{iu})|=\prod_i2|\cos u-x_i|=2^n|w(\cos u)|$. Let $\Psi(u)=\log|F_n(e^{iu})|=\sum_\zeta\log|e^{iu}-\zeta|$, where the sum runs over the $2n$ roots $\zeta=e^{\pm i\phi_i}$ counted with multiplicity. Each summand has mean zero on $\mathbb T$ (Jensen), so $\Psi$ has mean zero.

By Lemma 4.1, $\Psi\le\log M_n$. Mean zero gives $\int\Psi^-=\int\Psi^+$, hence $(2\pi)^{-1}\int|\Psi|\le2\log M_n$.

In $L^1(\mathbb T)$, $\log|1-e^{iu}|=-\sum_{k\ge1}\cos(ku)/k$. This is the limit as $\rho\uparrow1$ of $\log|1-\rho e^{iu}|=-\operatorname{Re}\sum\rho^ke^{iku}/k$. Dominated convergence applies, since $|1-\rho e^{iu}|\ge|1-e^{iu}|/\sqrt2$ for $\rho\ge\frac12$. Hence $\hat\Psi(k)=-(2k)^{-1}\sum_\zeta\zeta^{-k}=-\sigma_k/k$ for $k\ge1$, and $|\hat\Psi(k)|\le(2\pi)^{-1}\int|\Psi|$. $\square$

**Corollary 4.3 (equidistribution).** Along any sequence of node sets with $n\to\infty$ and $I\le2$, the empirical angle measures $n^{-1}\sum_i\delta_{\phi_i}$ converge weakly to $d\phi/\pi$ on $[0,\pi]$.

*Proof.* For each $k\ge1$, $n^{-1}\sigma_k=O(k\log n/n)\to0=\pi^{-1}\int_0^\pi\cos k\phi\,d\phi$. The span of $\{\cos k\phi\}$ is the set of polynomials in $\cos\phi$, which is dense in $C[0,\pi]$ by [E1]. $\square$

**Lemma 4.4.** For $0<\tau\le1$,
$$
\mathcal N_n(\tau):=\frac1n\#\{i:\min(\phi_i,\pi-\phi_i)\le\tau\}\le4\tau+\frac{16\log M_n}{n\tau}. \tag{11}
$$

*Proof.* Let $r=1-\tau$ and $P_r(u)=\sum_{k\in\mathbb Z}r^{|k|}e^{iku}=(1-r^2)/(1-2r\cos u+r^2)$. For $|u|\le\tau$,
$$
1-2r\cos u+r^2=(1-r)^2+2r(1-\cos u)\le\tau^2+ru^2\le2\tau^2,\qquad 1-r^2\ge\tau .
$$
So $P_r(u)\ge1/(2\tau)$ there. By Lemma 4.2,
$$
\sum_\zeta P_r(\arg\zeta)=2n+2\sum_{k\ge1}r^k\cdot2\sigma_k\le2n+8\log M_n\frac{r}{(1-r)^2}\le2n+\frac{8\log M_n}{\tau^2}.
$$
The same bound holds for $\sum_\zeta P_r(\arg\zeta-\pi)$, whose series has the extra factor $(-1)^k$.

A node with $\phi_i\le\tau$ contributes two roots with $|\arg\zeta|\le\tau$; a node at $\phi_i=0$ contributes the double root $1$. Hence
$$
\#\{i:\phi_i\le\tau\}\le\tau\Bigl(2n+\frac{8\log M_n}{\tau^2}\Bigr),
$$
and similarly near $\pi$. The two arcs are disjoint since $\tau\le1<\pi/2$. Adding the two counts and dividing by $n$ gives (11). $\square$

**Lemma 4.5.** $\frac1n\sum_i\mathcal L_n(\phi_i)<160$.

*Proof.* Write $d_i=\min(\phi_i,\pi-\phi_i)$. We claim $\log(1/\max(d_i,1/n))\le\int_{1/n}^11_{\{d_i\le\tau\}}\,d\tau/\tau$.

- If $d_i\ge1$, the left side is $\le0$ and the right side is $0$.
- If $1/n\le d_i<1$, both sides equal $\log(1/d_i)$.
- If $d_i<1/n$, both sides equal $\log n$.

Averaging over $i$, $\frac1n\sum\mathcal L_n(\phi_i)\le\log\pi+\int_{1/n}^1\mathcal N_n(\tau)\,d\tau/\tau$.

Split the integral at $\tau_0=n^{-1/2}$. On $[\tau_0,1]$ use (11): the contribution is at most $4+16\log M_n/(n\tau_0)=4+16\log M_n/\sqrt n$. On $[1/n,\tau_0]$, use that $\mathcal N_n$ is monotone and (11) at $\tau_0$: the contribution is at most $\mathcal N_n(\tau_0)\cdot\frac12\log n\le(2+8\log M_n)\log n/\sqrt n$.

Now $\log M_n<3+2\log n$, $(\log n)/\sqrt n\le2/e<1$, and $(\log n)^2/\sqrt n\le16e^{-2}<3$. The last two bounds come from maximizing $ue^{-u/2}$ and $u^2e^{-u/2}$. The total is therefore less than $\log\pi+4+(48+32)+(26+48)<1.2+158$. $\square$

**Proof of Theorem A(b).** For $n=1$, $I=2$. If $I>2$ there is nothing to prove. Otherwise (2), (5), (8) and Lemma 4.5 give
$$
n(2-I)\le n(2-\tau_n)+\frac1{2n}\sum_i\mathcal B_n(\phi_i)<1+\frac12\Bigl(\frac{34}3+160\pi^2\Bigr)=\frac{20}3+80\pi^2<797<807.\qquad\square
$$

---

## 5. Compactness for sequences with $I\le2$

**Standing hypothesis (H).** $\mathcal N\subset\mathbb N$ is infinite, and for each $n\in\mathcal N$, $X_n$ is a node set of size $n$ with $I(X_n)\le2$. Limits are taken along $\mathcal N$ or along infinite subsets of it fixed below.

Notation: $W_n=2^{n-1}w$, $b_i=1/W_n'(x_i)$, $t_i=nb_i$, $\eta_i=e^{in\phi_i}$. Then $(x-x_i)l_i(x)=b_iW_n(x)$. With $z=e^{i\theta}$,
$$
F_n(z)=2z^nW_n\Bigl(\frac{z+z^{-1}}2\Bigr),\qquad F_n(e^{i\theta})=2e^{in\theta}W_n(\cos\theta).
$$

### 5.1 Residual energy

Put $k_i=(K_c(\cdot,\phi_i)+K_{s,+}(\cdot,\phi_i))/(2n)$ and $\mathcal G_n(\phi)=\|K_c(\cdot,\phi)+K_{s,+}(\cdot,\phi)\|^2-4\pi n\sin\phi$. The two reproduction identities give $\sum_i\langle p_i,k_i\rangle=(n\tau_n+\pi\sum_i\sin\phi_i)/(2n)$. Expanding,
$$
n\sum_i\|p_i-k_i\|^2=n(I-\tau_n)+\frac1{4n}\sum_i\mathcal G_n(\phi_i).
$$
Since $\|f+g\|^2\le2\|f\|^2+2\|g\|^2$, $\mathcal G_n\le2\mathcal B_n$. By $n(I-\tau_n)\le n(2-\tau_n)<1$, (8) and Lemma 4.5, the right side is less than $797$.

Next, $D_n(\theta-\phi)=K_c+K_{s,+}+2\cos n\theta\cos n\phi$. So $u_{n,i}:=p_i-D_n(\cdot-\phi_i)/(2n)=(p_i-k_i)-\cos n\theta\cos n\phi_i/n$, and $\|\cos n\theta\cos n\phi_i/n\|^2\le2/n^2$. Hence
$$
n\sum_i\|u_{n,i}\|^2\le C_0:=1600 .
$$
This holds for every $n\ge2$ and every node set with $I\le2$.

### 5.2 The product identity and separate bounds

Multiply $u_{n,i}$ by $x-x_i=\cos\theta-\cos\phi_i=-2\sin\frac{\theta+\phi_i}2\sin\frac{\theta-\phi_i}2$ and use $D_n(t)=\sin((n+\frac12)t)/\sin(t/2)$:
$$
n(x-x_i)u_{n,i}(\theta)=t_iW_n(\cos\theta)+\sin\tfrac{\theta+\phi_i}2\,\sin\bigl((n+\tfrac12)(\theta-\phi_i)\bigr). \tag{P1}
$$

**Lemma 5.1.** For every $n\ge2$ with $I\le2$:
$$
\tfrac14\le\tfrac1n\sum t_i^2\le C_1,\qquad \tfrac12\le\|W_n\|^2\le C_2,\qquad \sum_i|b_i|\le\sqrt{C_1},
$$
with absolute constants $C_1,C_2$.

*Proof.* In (P1), $|x-x_i|\le2$ and the last term is bounded by 1, and $\|1\|^2=2$. So
$$
t_i^2\|W_n\|^2\le2\cdot4n^2\|u_{n,i}\|^2+4.
$$
Averaging over $i$ gives $\bigl(\frac1n\sum t_i^2\bigr)\|W_n\|^2\le8C_0+4$.

From the proof of Lemma 4.1, $\sum_ib_iT_{n-1}(x_i)=\frac12$. By Cauchy–Schwarz, $\frac14\le(\sum|b_i|)^2\le n\sum b_i^2=\frac1n\sum t_i^2$.

$W_n$ is $2^{n-1}$ times a monic polynomial. The monic Legendre polynomial has squared norm $\frac2{2n+1}\binom{2n}n^{-2}4^n=\frac{2}{2n+1}4^{-n}g_n^{-2}$. By Gautschi's inequality [E11], $g_n<(\pi n)^{-1/2}$. So $\|W_n\|^2\ge\frac{\pi n}{2(2n+1)}\ge\frac\pi6>\frac12$. Dividing the product bound by each lower bound gives the upper bounds. $\square$

### 5.3 The analytic envelope

Let $A_n(z)=(1-z^2)^{1/2}F_n(z)$, with the principal branch. It is analytic on $\mathbb D$, since $\operatorname{Re}(1-z^2)>0$ there. For $0<\theta<\pi$, $1-e^{2i\theta}=2\sin\theta\,e^{i(\theta-\pi/2)}$, so
$$
(1-e^{2i\theta})^{1/2}=\sqrt{2\sin\theta}\;e^{i(\theta/2-\pi/4)} . \tag{5.1}
$$
$A_n$ is continuous on $\overline{\mathbb D}$, and $|A_n(e^{i\theta})|^2=2|\sin\theta|\cdot4W_n(\cos\theta)^2$. Hence
$$
\|A_n\|^2_{H^2}=\frac{8}{\pi}\|W_n\|^2\le\frac{8C_2}{\pi}.
$$
All of $F_n$, $A_n$, $W_n$ have real coefficients. $F_n$ has all its zeros on $|z|=1$.

**Lemma 5.2.** Under (H) there is an infinite $\mathcal N_1\subset\mathcal N$ and $A\in H^2$ with real coefficients such that, along $\mathcal N_1$:

1. $A_n\rightharpoonup A$ weakly in $H^2$, and $A_n^*\rightharpoonup A^*$ weakly in $L^2(\mathbb T)$.
2. $F_n\to F:=A/(1-z^2)^{1/2}$ locally uniformly in $\mathbb D$. Here $F(0)=1$, $F$ is zero-free in $\mathbb D$, and $F$ has real coefficients.
3. $A^*\ne0$ a.e. The radial limits $F^*$ exist a.e. and equal $A^*/(1-e^{2i\theta})^{1/2}\ne0$. Also $\int_0^\pi|F^*|^2\sin\theta\,d\theta=\frac12\int_0^\pi|A^*|^2<\infty$.
4. For every $h\in L^2((0,\pi),\sin\theta\,d\theta)$,
$$
\int_0^\pi e^{in\theta}W_n(\cos\theta)\,h\,\sin\theta\,d\theta\to\frac12\int_0^\pi F^*h\,\sin\theta\,d\theta .
$$

*Proof.*

1. Bounded sets in the Hilbert space $H^2$ are weakly sequentially compact. Identify $H^2$ with the closed subspace of $L^2(\mathbb T)$ of boundary functions, and let $\Pi$ be the orthogonal projection onto it. For $g\in L^2$, $\langle A_n^*,g\rangle=\langle A_n^*,\Pi g\rangle\to\langle A^*,\Pi g\rangle=\langle A^*,g\rangle$.
2. The bound $|f(z)|\le\|f\|_{H^2}(1-|z|^2)^{-1/2}$ (Cauchy–Schwarz on coefficients) and Montel's theorem upgrade the pointwise convergence of evaluations to locally uniform convergence. The function $F$ is zero-free by Hurwitz [E5], because each $F_n$ is zero-free in $\mathbb D$ and $F(0)=1$. Coefficients are limits of real numbers.
3. [E6] applied to $A\not\equiv0$ gives $A^*\ne0$ a.e. Radial limits of $F=A\cdot(1-z^2)^{-1/2}$ exist wherever those of $A$ do and $\theta\ne0,\pi$. The identity $|F^*|^2\sin\theta=|A^*|^2/2$ is (5.1).
4. Write the integrand as $\frac12F_n(e^{i\theta})h\sin\theta=A_n^*\cdot g$ with $g=\frac12(1-e^{2i\theta})^{-1/2}h\sin\theta\,1_{(0,\pi)}$. Then $\int|g|^2d\theta=\frac18\int_0^\pi|h|^2\sin\theta\,d\theta<\infty$, so the claim follows from item 1. $\square$

### 5.4 Empirical laws

Let $\mathsf X=[0,\pi]\times\mathbb R\times S^1$, with points $\omega=(\phi,t,\eta)$, and let $\nu_n=n^{-1}\sum_i\delta_{(\phi_i,t_i,\eta_i)}$.

**Lemma 5.3.** There is an infinite $\mathcal N'\subset\mathcal N_1$ and a probability measure $\nu$ on $\mathsf X$ with the following properties:

- $\nu_n\Rightarrow\nu$ along $\mathcal N'$.
- The $\phi$-marginal of $\nu$ is $d\phi/\pi$.
- $\int t^2d\nu\le C_1$.
- $\int g\,d\nu_n\to\int g\,d\nu$ for every continuous $g$ with $|g|\le C(1+|t|)$.

*Proof.* $\int t^2d\nu_n\le C_1$ gives tightness, and Prokhorov [E2] gives the subsequence. The marginal is Corollary 4.3. For $R>0$, $\int\min(t^2,R)\,d\nu=\lim\int\min(t^2,R)\,d\nu_n\le C_1$; let $R\to\infty$. Finally $\int|t|1_{|t|>R}\,d\nu_n\le C_1/R$ gives uniform integrability, and [E2, Thm 3.5] applies. $\square$

**From now on all limits are along $\mathcal N'$.** No further extraction is needed. A function of $\phi$ alone integrates against $\nu$ as against $d\phi/\pi$. Any $\phi$-null set is $\nu$-null.

---

## 6. The phase law (P2)–(P4)

### 6.1 Two uniformity lemmas

**Lemma 6.1 (uniform weak convergence).** Let $\lambda_n\Rightarrow\lambda$ be probability measures on a metric space $\mathsf Y$, and let $\mathcal K\subset C_b(\mathsf Y)$ be compact in the sup norm. Then $\sup_{k\in\mathcal K}|\int k\,d\lambda_n-\int k\,d\lambda|\to0$.

*Proof.* Given $\varepsilon>0$, take an $\varepsilon$-net $k_1,\dots,k_m$ of $\mathcal K$. For $k\in\mathcal K$ choose $k_l$ with $\|k-k_l\|_\infty<\varepsilon$. Then $|\int k\,d\lambda_n-\int k\,d\lambda|\le2\varepsilon+\max_l|\int k_l\,d\lambda_n-\int k_l\,d\lambda|$. $\square$

**Lemma 6.2 (uniform Riemann–Lebesgue).** If $\mathcal K\subset L^1(0,\pi)$ is compact, then $\sup_{f\in\mathcal K}|\int_0^\pi fe^{iN\theta}d\theta|\to0$ as $|N|\to\infty$.

*Proof.* The same $\varepsilon$-net argument, using the Riemann–Lebesgue lemma for each net element. $\square$

**Corollary 6.3.** Let $k\in C_c([0,\pi]\times\mathsf X)$. Then $\{k(\theta,\cdot):\theta\in[0,\pi]\}$ is compact in $C_b(\mathsf X)$, and $\{k(\cdot,\omega):\omega\in\mathsf X\}$ is compact in $C[0,\pi]$.

*Proof.* $k$ is uniformly continuous, so $\theta\mapsto k(\theta,\cdot)$ is continuous into $(C_b,\|\cdot\|_\infty)$ with compact domain. Likewise $\omega\mapsto k(\cdot,\omega)$ is continuous, and its image is the image of the compact projection of $\operatorname{supp}k$, together with $0$. $\square$

An alternative to Lemma 6.1 is to approximate each test function uniformly by finite sums of products $a(\theta)b(\omega)$. This is Stone–Weierstrass on the compact support, since such products separate points and form an algebra. Lemma 6.1 avoids the approximation altogether.

### 6.2 The residual as a function on a product space

Let $\mu_n=(\sin\theta\,d\theta)\otimes\nu_n$ and $\mu=(\sin\theta\,d\theta)\otimes\nu$ on $[0,\pi]\times\mathsf X$. Define, for $\cos\theta\ne\cos\phi$,
$$
U_n(\theta,\phi,t,\eta)=\frac{tW_n(\cos\theta)+\sin\frac{\theta+\phi}2\,\operatorname{Im}\bigl(e^{in\theta}\bar\eta e^{i(\theta-\phi)/2}\bigr)}{\cos\theta-\cos\phi}.
$$
Since $\sin((n+\frac12)(\theta-\phi_i))=\operatorname{Im}(e^{in\theta}\bar\eta_ie^{i(\theta-\phi_i)/2})$, (P1) says $n\,u_{n,i}(\theta)=U_n(\theta,\phi_i,t_i,\eta_i)$ for $\theta\ne\phi_i$. Hence
$$
\int U_n^2\,d\mu_n=n\sum_i\|u_{n,i}\|^2\le C_0 .
$$
Let $\Omega=\{(\theta,\phi,t,\eta):\theta,\phi\in(0,\pi),\ \theta\ne\phi\}$, an open subset of $[0,\pi]\times\mathsf X$. Define on $\Omega$
$$
Z=\frac{tF^*(\theta)+i\sin\frac{\theta+\phi}2\,\eta\,e^{-i(\theta-\phi)/2}}{\cos\theta-\cos\phi}.
$$
Here $F^*(\theta)$ abbreviates $F^*(e^{i\theta})$.

**Lemma 6.4.** Let $\mathsf K\subset\Omega$ be compact. Then $\int_{\mathsf K}|Z|^2d\mu<\infty$, and $\mu\bigl(([0,\pi]\times\mathsf X)\setminus\Omega\bigr)=0$.

*Proof.* On $\mathsf K$, $|\cos\theta-\cos\phi|\ge c_{\mathsf K}>0$ and $|t|\le R_{\mathsf K}$. So $|Z|\le c_{\mathsf K}^{-1}(R_{\mathsf K}|F^*(\theta)|+1)$. Lemma 5.2(3) gives $\int_0^\pi|F^*|^2\sin\theta\,d\theta<\infty$.

The complement of $\Omega$ consists of three parts. The part $\theta\in\{0,\pi\}$ is $\sin\theta\,d\theta$-null. The part $\phi\in\{0,\pi\}$ is $\nu$-null by the marginal. The diagonal $\{\theta=\phi\}$ is null by Fubini. $\square$

### 6.3 The modulated weak limit

**Proposition 6.5 (P2).** For every $q\in C_c(\Omega;\mathbb C)$,
$$
\int U_n\,e^{in\theta}q\,d\mu_n\longrightarrow\frac12\int Z\,q\,d\mu. \tag{P2}
$$

*Proof.* Using $\operatorname{Im}w=(w-\bar w)/(2i)$, write $U_ne^{in\theta}q=e^{in\theta}W_n(\cos\theta)k_1+k_2+e^{2in\theta}k_3$, where
$$
k_1=\frac{tq}{\cos\theta-\cos\phi},\quad
k_2=\frac{i}{2}\,\frac{\sin\frac{\theta+\phi}2\,\eta e^{-i(\theta-\phi)/2}q}{\cos\theta-\cos\phi},\quad
k_3=-\frac{i}{2}\,\frac{\sin\frac{\theta+\phi}2\,\bar\eta e^{i(\theta-\phi)/2}q}{\cos\theta-\cos\phi}.
$$
Each $k_m$ lies in $C_c(\Omega)\subset C_c([0,\pi]\times\mathsf X)$, because the denominator is bounded away from zero on $\operatorname{supp}q$. Put $\bar k_{m,n}(\theta)=\int k_m(\theta,\omega)\,d\nu_n(\omega)$ and $\bar k_m(\theta)=\int k_m(\theta,\omega)\,d\nu(\omega)$. By Lemma 6.1 and Corollary 6.3, $\bar k_{m,n}\to\bar k_m$ uniformly on $[0,\pi]$. Each $\bar k_m$ is continuous with compact support in $(0,\pi)$.

*First term.* $\int e^{in\theta}W_nk_1\,d\mu_n=\int_0^\pi e^{in\theta}W_n\bar k_{1,n}\sin\theta\,d\theta$. Replacing $\bar k_{1,n}$ by $\bar k_1$ costs at most $\|W_n\|\,\|\bar k_{1,n}-\bar k_1\|_\infty\sqrt2\to0$ (Lemma 5.1). Lemma 5.2(4) with $h=\bar k_1$ gives the limit $\frac12\int_0^\pi F^*\bar k_1\sin\theta\,d\theta=\frac12\int F^*k_1\,d\mu$. Fubini applies because $F^*\in L^2_{\rm loc}$ and $k_1$ is bounded with compact support.

*Second term.* $\int k_2\,d\mu_n=\int_0^\pi\bar k_{2,n}\sin\theta\,d\theta\to\int k_2\,d\mu$.

*Third term.* $|\int e^{2in\theta}k_3\,d\mu_n|\le\sup_{\omega}|\int_0^\pi e^{2in\theta}k_3(\theta,\omega)\sin\theta\,d\theta|\to0$, by Lemma 6.2 and Corollary 6.3. This is the uniform Riemann–Lebesgue step. The coefficient $\bar\eta$ varies with the atom, and uniformity over the compact family handles that.

Since $\frac12Zq=\frac12F^*k_1+k_2$ on $\Omega$, the proof is complete. $\square$

### 6.4 Lower semicontinuity

**Proposition 6.6 (P3).**
$$
\frac12\int_\Omega|Z|^2\,d\mu\le\liminf_n\, n\sum_i\|u_{n,i}\|^2\le C_0. \tag{P3}
$$

*Proof.* Fix $q\in C_c(\Omega;\mathbb C)$. Let $v_n=2\operatorname{Re}(e^{in\theta}q)$, a real function with $v_n^2=2|q|^2+2\operatorname{Re}(e^{2in\theta}q^2)$. From $(U_n-v_n)^2\ge0$,
$$
\int U_n^2\,d\mu_n\ \ge\ 4\operatorname{Re}\!\int U_ne^{in\theta}q\,d\mu_n-2\int|q|^2d\mu_n-2\operatorname{Re}\!\int e^{2in\theta}q^2\,d\mu_n .
$$
By (P2), Lemma 6.1, and Lemma 6.2 (as in the third term above), the right side tends to $2\operatorname{Re}\int Zq\,d\mu-2\int|q|^2d\mu$. Hence
$$
\liminf_n n\sum_i\|u_{n,i}\|^2\ \ge\ 2\operatorname{Re}\!\int Zq\,d\mu-2\int|q|^2d\mu\qquad\text{for all }q\in C_c(\Omega). \tag{6.1}
$$
The right side is maximized at $q=\bar Z/2$, where it equals $\frac12\int|Z|^2$. We reach that value by approximation.

Fix compact sets $\mathsf K\subset\operatorname{int}\mathsf K'\subset\mathsf K'\subset\Omega$ and $\chi\in C_c(\Omega)$ with $0\le\chi\le1$, $\chi=1$ on $\mathsf K$, $\operatorname{supp}\chi\subset\mathsf K'$. By [E3] choose $q_j\in C_c(\Omega)$ with $q_j\to\frac12\bar Z1_{\mathsf K}$ in $L^2(\mu)$. Lemma 6.4 gives $Z1_{\mathsf K}\in L^2(\mu)$. Then $\chi q_j\to\frac12\bar Z1_{\mathsf K}$ in $L^2(\mu)$, with supports in $\mathsf K'$. Since $Z\in L^2(\mathsf K',\mu)$, the right side of (6.1) at $q=\chi q_j$ tends to $\frac12\int_{\mathsf K}|Z|^2d\mu$.

Exhaust $\Omega$ by the compact sets $\mathsf K_m=\{\theta,\phi\in[\frac1m,\pi-\frac1m],\ |\theta-\phi|\ge\frac1m,\ |t|\le m\}$ and apply monotone convergence. $\square$

### 6.5 The phase law

**Proposition 6.7 (P4).** For $\nu$-a.e. $(\phi,t,\eta)$,
$$
tF^*(\phi)=-i\sin\phi\;\eta .\tag{P4}
$$
Consequently, $\nu$-a.e.: $t^2|F^*(\phi)|^2=\sin^2\phi$, $\eta=itF^*(\phi)/\sin\phi$, and $\eta^2=-F^*(\phi)^2/|F^*(\phi)|^2$.

*Proof.* By (P3) and Tonelli, for $\nu$-a.e. $\omega=(\phi,t,\eta)$ we have $\int_0^\pi|Z(\theta,\omega)|^2\sin\theta\,d\theta<\infty$.

Let $E\subset(0,\pi)$ be the set of Lebesgue points of $F^*\in L^1_{\rm loc}(0,\pi)$ at which the Lebesgue value, still written $F^*(\phi)$, is nonzero. By [E4] and Lemma 5.2(3), $E$ has full measure, so $\{\phi\in E\}$ has full $\nu$-measure.

Fix such an $\omega$ with $\phi\in E$, and suppose $N_0:=tF^*(\phi)+i\sin\phi\,\eta\ne0$. Write $N(\theta)$ for the numerator of $Z(\theta,\omega)$. The map $\theta\mapsto\sin\frac{\theta+\phi}2e^{-i(\theta-\phi)/2}$ is 1-Lipschitz and equals $\sin\phi$ at $\theta=\phi$. So
$$
|N(\theta)-N_0|\le|t|\,|F^*(\theta)-F^*(\phi)|+|\theta-\phi| .
$$
Since $\phi$ is a Lebesgue point, there is $r_0>0$ such that for $r<r_0$,
$$
(2r)^{-1}\int_{\phi-r}^{\phi+r}|N-N_0|\,d\theta\le|N_0|/4 .
$$
By Chebyshev's inequality, $|N|\ge|N_0|/2$ on a set $S_r\subset(\phi-r,\phi+r)$ of measure at least $r$. On $S_r$ we also have $|\cos\theta-\cos\phi|\le|\theta-\phi|<r$ and, for small $r$, $\sin\theta\ge\frac12\sin\phi$. Hence
$$
\int_0^\pi|Z|^2\sin\theta\,d\theta\ \ge\ \int_{S_r}\frac{|N_0|^2/4}{r^2}\cdot\frac{\sin\phi}2\,d\theta\ \ge\ \frac{|N_0|^2\sin\phi}{8r}\xrightarrow[r\to0]{}\infty,
$$
a contradiction. So $N_0=0$. Taking moduli, with $|\eta|=1$, gives $|t||F^*|=\sin\phi$. Solving for $\eta$ and squaring gives the rest. $\square$

---

## 7. The reciprocal envelope and the Poisson representation of $\log|F|$

**Lemma 7.1.** $B:=(1-z^2)/F$ belongs to $H^2$, with $B^*(\theta)=(1-e^{2i\theta})/F^*(\theta)$. In particular $\int_0^\pi\sin^2\theta/|F^*|^2\,d\theta=\frac14\int_0^\pi|B^*|^2<\infty$.

*Proof.* Partial fractions give $1/W_n(x)=\sum_ib_i/(x-x_i)$. With $x=(z+z^{-1})/2$ we have $x-x_i=(1-2x_iz+z^2)/(2z)$ and $W_n(x)=F_n(z)/(2z^n)$. The Chebyshev generating function gives $(1-z^2)/(1-2xz+z^2)=1+2\sum_{k\ge1}T_k(x)z^k$. Hence, for $|z|<1$,
$$
B_n(z):=\frac{1-z^2}{F_n(z)}=z^{1-n}\sum_ib_i\Bigl(1+2\sum_{k\ge1}T_k(x_i)z^k\Bigr).
$$
The left side is analytic at $0$, so the coefficients of negative powers vanish. (Equivalently, $\sum_ib_iT_k(x_i)=0$ for $k\le n-2$, by comparing leading coefficients in interpolation.) For $j\ge0$,
$$
[z^j]B_n=2\sum_ib_iT_{n-1+j}(x_i)=2\operatorname{Re}\!\int t\,\eta\,e^{i(j-1)\phi}\,d\nu_n .
$$
Since $F_n\to F$ locally uniformly and $F$ is zero-free, $B_n\to B$ locally uniformly, and the coefficients converge. The integrand has linear growth in $t$, so Lemma 5.3 gives $[z^j]B=2\operatorname{Re}\int t\eta e^{i(j-1)\phi}d\nu$.

By (P4), $\nu$-a.e. $t\bar\eta=-i\sin\phi/F^*(\phi)$. So $2e^{i\phi}t\bar\eta=\beta(\phi):=(1-e^{2i\phi})/F^*(\phi)$. Therefore
$$
[z^j]B=\operatorname{Re}\!\int\beta(\phi)e^{-ij\phi}d\nu=\frac1\pi\operatorname{Re}\!\int_0^\pi\beta(\phi)e^{-ij\phi}d\phi .
$$
Here $\int_0^\pi|\beta|^2d\phi/\pi=\int4t^2d\nu\le4C_1$, since $|\beta|=2|t|$ $\nu$-a.e. Extend $\beta$ to $(-\pi,0)$ by $\beta(-\phi)=\overline{\beta(\phi)}$. Then $[z^j]B=\hat\beta(j)$ for $j\ge0$, and Bessel's inequality gives $\sum_j|[z^j]B|^2\le(2\pi)^{-1}\int|\beta|^2<\infty$. So $B\in H^2$. Its radial limits are $(1-e^{2i\theta})/F^*$ wherever $F^*$ exists and is nonzero, which is a.e. $\square$

**Lemma 7.2.**

1. $A$ is outer, so $\log|A(z)|=P[\log|A^*|](z)$ (Poisson integral).
2. $H:=\log|F^*|\in L^2(\mathbb T)$ is even, and $\log|F(z)|=P[H](z)$.
3. $\log F=\sum_{k\ge1}L_kz^k$ with real $L_k$ and $\sum L_k^2<\infty$, and $H=\sum_{k\ge1}L_k\cos k\theta$ in $L^2$.
4. $\|\log|A(r\,\cdot)|-\log|A^*|\|_{L^2(\mathbb T)}\to0$ as $r\uparrow1$.

*Proof.*

*Step 1: $O_0:=AB=(1-z^2)^{3/2}$ is outer.* $O_0=e^g$ with $g=\frac32\log(1-z^2)=-\frac32\sum z^{2k}/k\in H^2$. The real part of an $H^2$ function is the Poisson integral of its boundary values. So $\log|O_0|=P[\log|O_0^*|]$. Hence $O_0$ equals the outer function with modulus $|O_0^*|$ times a unimodular constant, since two zero-free analytic functions with the same modulus differ by such a constant.

*Step 2: $A$ and $B$ are outer.* By [E7], $A=I_AO_A$ and $B=I_BO_B$ with $I$ inner and $O$ outer. Uniqueness of the factorization of $O_0=I_AI_B\,O_AO_B$ makes $I_AI_B$ a unimodular constant. Since $|I_A|,|I_B|\le1$ on $\mathbb D$, $|I_A|\equiv1$. By the maximum principle $I_A$ is constant. The same holds for $I_B$. This proves item 1.

*Step 3: $H\in L^2$.* We have $(\log^+|A^*|)^2\le|A^*|^2$. Also $\log^-|A^*|=\log^+\bigl(|B^*|/|1-e^{2i\theta}|^{3/2}\bigr)\le|B^*|+\frac32\bigl|\log|1-e^{2i\theta}|\bigr|$. So $\log|A^*|\in L^2$. Since $\log|1-e^{2i\theta}|\in L^2$, $H=\log|A^*|-\frac12\log|1-e^{2i\theta}|\in L^2$.

*Step 4: items 2 and 3.* The function $\log|1-z^2|=\operatorname{Re}\log(1-z^2)$ is the Poisson integral of its boundary values, by the same $H^2$ argument as in Step 1. Subtracting gives $\log|F|=P[H]$. $H$ is even because $F$ has real coefficients. Since $F$ is zero-free with $F(0)=1$, $\log F$ is analytic with $\log F(0)=0$ and real coefficients $L_k$. Comparing $\operatorname{Re}\sum L_kr^ke^{ik\theta}$ with $P[H](re^{i\theta})=\sum_k\hat H(k)r^{|k|}e^{ik\theta}$ gives $\hat H(\pm k)=L_k/2$ and $\hat H(0)=0$.

*Step 5: item 4.* This follows from item 1, since $P_r*h\to h$ in $L^2$ for $h\in L^2$. $\square$

---

## 8. Legendre and Christoffel asymptotics

For $j\ge1$ let $N_j=j+\frac12$, $\Phi_j(\theta)=N_j\theta-\pi/4$, $Q(\theta)=1/(4\sin^2\theta)$, and $u_j(\theta)=\sqrt{N_j\sin\theta}\,P_j(\cos\theta)$. Write $\vartheta=\min(\theta,\pi-\theta)$.

**The Liouville form.** Let $y(\theta)=P_j(\cos\theta)$. By [E10], $y''+\cot\theta\,y'+j(j+1)y=0$. Put $v=\sqrt{\sin\theta}\,y$. Then $y=s^{-1/2}v$, and a direct differentiation gives
$$
s^{1/2}(y''+\cot\theta\,y')=v''+\Bigl(\tfrac12+\tfrac{\cos^2\theta}{4\sin^2\theta}\Bigr)v .
$$
Using $\frac{\cos^2\theta}{4\sin^2\theta}=Q-\frac14$,
$$
u_j''+(N_j^2+Q)\,u_j=0. \tag{8.1}
$$
Since $P_j(-x)=(-1)^jP_j(x)$, we have $u_j(\pi-\theta)=(-1)^ju_j(\theta)$. Also $\cos\Phi_j(\pi-\theta)=(-1)^j\cos\Phi_j(\theta)$ and $\sin\Phi_j(\pi-\theta)=-(-1)^j\sin\Phi_j(\theta)$. So every estimate below on $(0,\pi/2]$ transfers to $[\pi/2,\pi)$.

**Lemma 8.1 (data at $\pi/2$).** There is an absolute constant $C$ such that for all $j\ge1$,
$$
\Bigl|u_j(\tfrac\pi2)-\sqrt{\tfrac2\pi}\cos\Phi_j(\tfrac\pi2)\Bigr|+\Bigl|\tfrac{u_j'(\pi/2)}{N_j}+\sqrt{\tfrac2\pi}\sin\Phi_j(\tfrac\pi2)\Bigr|\le\frac{C}{j^2}.
$$

*Proof.* At $\pi/2$, $u_j=\sqrt{N_j}P_j(0)$ and $u_j'/N_j=-P_j'(0)/\sqrt{N_j}$. By [E11], $g_m=(\pi m)^{-1/2}(1-\frac1{8m}+O(m^{-2}))$.

- $j=2m$: $P_{2m}(0)=(-1)^mg_m$, $P'_{2m}(0)=0$, $\Phi_j(\pi/2)=m\pi$. So we need $\sqrt{2m+\frac12}\,g_m=\sqrt{2/\pi}\,(1+O(m^{-2}))$. This holds because $\sqrt{2m+\frac12}=\sqrt{2m}\,(1+\frac1{8m}+O(m^{-2}))$.
- $j=2m+1$: $P_{2m+1}(0)=0$, $\Phi_j(\pi/2)=m\pi+\pi/2$. From $(1-x^2)P_j'=j(P_{j-1}-xP_j)$ at $x=0$, $P'_{2m+1}(0)=(2m+1)(-1)^mg_m$. We need $(2m+1)g_m/\sqrt{2m+\frac32}=\sqrt{2/\pi}\,(1+O(m^{-2}))$. This holds because $(2m+1)(2m+\frac32)^{-1/2}=\sqrt{2m}\,(1+\frac1{8m}+O(m^{-2}))$.

Finitely many small $j$ are absorbed into $C$. $\square$

**Proposition 8.2 (first order, every degree).** There is an absolute constant $C_3$ such that for all $j\ge1$ and all $\theta$ with $1/N_j\le\vartheta$,
$$
\Bigl|u_j-\sqrt{\tfrac2\pi}\cos\Phi_j\Bigr|+\Bigl|\tfrac{u_j'}{N_j}+\sqrt{\tfrac2\pi}\sin\Phi_j\Bigr|\le\frac{C_3}{N_j\vartheta},\qquad |u_j|+\frac{|u_j'|}{N_j}\le C_3 .
$$

*Proof.* Take $\theta\in[1/N,\pi/2]$ with $N=N_j$. Let $u_0$ be the solution of $u_0''+N^2u_0=0$ with the same data as $u=u_j$ at $\pi/2$. Then
$$
u(\theta)=u_0(\theta)+\int_\theta^{\pi/2}\frac{\sin N(\theta-\tau)}{N}Q(\tau)u(\tau)\,d\tau .
$$
To check this, differentiate twice. The integral term $w$ satisfies $w''+N^2w=-Qu$ and $w(\pi/2)=w'(\pi/2)=0$, so $u_0+w$ solves (8.1) with the right data. Differentiating once also gives
$$
\frac{u'}{N}=\frac{u_0'}{N}+\int_\theta^{\pi/2}\frac{\cos N(\theta-\tau)}{N}Qu\,d\tau .
$$
Next, $|u_0|\le V_0^{1/2}$ with $V_0=u(\frac\pi2)^2+(u'(\frac\pi2)/N)^2\le C$. By Grönwall [E13], $|u(\theta)|\le V_0^{1/2}\exp(N^{-1}\int_\theta^{\pi/2}Q)$. We have $\int_\theta^{\pi/2}Q=\frac14\cot\theta\le\frac1{4\theta}\le\frac N4$, so $|u|\le C$. Hence the two integral terms are at most $CN^{-1}\cdot\frac1{4\theta}$.

Finally, $u_0$ differs from $\sqrt{2/\pi}\cos\Phi_j$, and $u_0'/N$ from $-\sqrt{2/\pi}\sin\Phi_j$, by at most the data error $C/j^2\le C'/(N\theta)$ of Lemma 8.1. Here we used the identity $\cos\alpha\cos N(\theta-\frac\pi2)-\sin\alpha\sin N(\theta-\frac\pi2)=\cos\Phi_j(\theta)$ for $\alpha=\Phi_j(\pi/2)$. Reflection gives the other half. $\square$

**Lemma 8.3 (the energy estimate).** Let $V_j=u_j^2+(u_j'/N_j)^2$. For each compact $\mathcal K\subset(0,\pi)$,
$$
\sup_{\theta\in\mathcal K}\Bigl|V_j(\theta)-\frac2\pi\Bigr|\le\frac{C_{\mathcal K}}{j^2}.
$$

*Proof.* By (8.1), $V_j'=2u_ju_j'+2u_j'u_j''/N^2=-2Qu_ju_j'/N^2=-Q(u_j^2)'/N^2$. Integrating from $\theta\in\mathcal K\cap(0,\pi/2]$ to $\pi/2$ and integrating by parts,
$$
V_j(\theta)=V_j(\tfrac\pi2)+N^{-2}\Bigl([Qu_j^2]_\theta^{\pi/2}-\int_\theta^{\pi/2}Q'u_j^2\,d\tau\Bigr).
$$
On $[\min\mathcal K,\pi/2]$, $Q$ and $|Q'|=|\cos\tau|/(2\sin^3\tau)$ are bounded by constants depending on $\mathcal K$, and $|u_j|\le C_3$ by Proposition 8.2. So the bracket is $O_{\mathcal K}(N^{-2})$.

By Lemma 8.1, $V_j(\pi/2)=\frac2\pi+O(j^{-2})$: one of the two ideal values vanishes, and the other has square $2/\pi$. Reflection handles $\theta>\pi/2$, because $V_j(\pi-\theta)=V_j(\theta)$. $\square$

**The Christoffel function.** Let $K_{n-1}(x,y)=\sum_{j<n}\varphi_j(x)\varphi_j(y)$ and $\lambda_n(x)=1/K_{n-1}(x,x)$. By Christoffel–Darboux [E10],
$$
\sum_{j<n}(2j+1)P_j^2=n(P_n'P_{n-1}-P_{n-1}'P_n).
$$
Insert $P_{n-1}=xP_n+(1-x^2)P_n'/n$. Differentiating this with the Legendre equation gives $P_{n-1}'=xP_n'-nP_n$. Together,
$$
K_{n-1}(x,x)=\tfrac12\bigl[(1-x^2)P_n'(x)^2+n^2P_n(x)^2\bigr].
$$
Next, $dy/d\theta=-\sin\theta\,P_n'(\cos\theta)$ and $\sqrt{\sin\theta}\,dy/d\theta=v'-\frac12\cot\theta\,v$. In terms of $u=u_n$ and $N=N_n$,
$$
K_{n-1}(\cos\theta,\cos\theta)=\frac{(u'-\frac12\cot\theta\,u)^2+n^2u^2}{2Ns}. \tag{8.2}
$$
Expand the numerator with $n^2=N^2-N+\frac14$ and $\frac14\cot^2\theta+\frac14=Q$:
$$
2Ns\,K_{n-1}=N^2V-Nu^2-\cot\theta\,uu'+Qu^2. \tag{8.3}
$$

**Proposition 8.4.** There is an absolute constant $C_L$ such that for all $n\ge1$,
$$
\Bigl|\lambda_n(\cos\theta)-\frac{\pi\sin\theta}n\Bigr|\le\frac{C_L}{n^2}\qquad(0\le\theta\le\pi). \tag{L1}
$$
For each compact $\mathcal K\subset(0,\pi)$,
$$
\lambda_n(\cos\theta)=\frac{\pi\sin\theta}n+\frac{\pi\cos2n\theta}{2n^2}+O_{\mathcal K}(n^{-3})\quad\text{uniformly on }\mathcal K. \tag{L2}
$$

*Proof of (L1).* By symmetry take $\theta\le\pi/2$.

*Region $\theta\ge C_6/n$.* Here $C_6\ge2$ is fixed below. By Proposition 8.2, $u=\sqrt{2/\pi}\cos\Phi+O(1/(n\theta))$ and $u'/N=-\sqrt{2/\pi}\sin\Phi+O(1/(n\theta))$, with $u,u'/N$ bounded. So $V=\frac2\pi+O(1/(n\theta))$. Dividing (8.3) by $N^2$, the other terms are $O(1/N)$, $O(1/(N\theta))$ and $O(1/(N\theta)^2)$. Hence
$$
K_{n-1}=\frac{N}{\pi s}\bigl(1+O(1/(n\theta))\bigr)=\frac{n}{\pi s}\bigl(1+\rho\bigr),\qquad|\rho|\le\frac{C_7}{n\theta}.
$$
Choose $C_6=\max(2,2C_7)$, so that $|\rho|\le\frac12$. Then $|\lambda_n-\pi s/n|\le\frac{\pi s}n\cdot2|\rho|\le\frac{2\pi C_7}{n^2}$, using $s\le\theta$.

*Region $\theta<C_6/n$.* By [E9] and $|P_j|\le1$, $|P_j'|\le j^2$. So $|P_j(\cos\theta)-1|\le j^2(1-\cos\theta)\le j^2\theta^2/2\le\frac12$ for $j\le n/C_6$. Hence
$$
K_{n-1}\ge\tfrac14\sum_{j\le n/C_6}(j+\tfrac12)\ge\tfrac18(n/C_6)^2 .
$$
So $\lambda_n\le8C_6^2/n^2$, while $\pi s/n\le\pi C_6/n^2$.

Finitely many $n$ are absorbed into $C_L$. $\square$

*Proof of (L2).* On $\mathcal K$, Lemma 8.3 gives $N^2V=\frac{2N^2}\pi+O_{\mathcal K}(1)$. In the bounded terms of (8.3) use the first-order forms with error $O_{\mathcal K}(1/N)$: $u^2=\frac2\pi\cos^2\Phi+O(1/N)$ and $uu'/N=-\frac1\pi\sin2\Phi+O(1/N)$. Dividing by $2Ns$,
$$
K_{n-1}=\frac{N}{\pi s}-\frac{1+\cos2\Phi}{2\pi s}+\frac{\cot\theta\,\sin2\Phi}{2\pi s}+O_{\mathcal K}(n^{-1})
=\frac{n}{\pi s}+\frac{-\cos2\Phi+\cot\theta\sin2\Phi}{2\pi s}+O_{\mathcal K}(n^{-1}).
$$
Since $2\Phi=(2n+1)\theta-\pi/2$, we have $\cos2\Phi=\sin(2n+1)\theta$ and $\sin2\Phi=-\cos(2n+1)\theta$. So
$$
-\cos2\Phi+\cot\theta\sin2\Phi=-\frac{\sin(2n+1)\theta\sin\theta+\cos(2n+1)\theta\cos\theta}{\sin\theta}=-\frac{\cos2n\theta}{\sin\theta}.
$$
Thus $K_{n-1}=\frac n{\pi s}\bigl(1-\frac{\cos2n\theta}{2ns}+O_{\mathcal K}(n^{-2})\bigr)$. Inverting gives (L2). $\square$

**Corollary 8.5 (T2).** Fix $k\ge0$ and compact $\mathcal K\subset(0,\pi)$. Uniformly for $\theta\in\mathcal K$,
$$
n\lambda_n(\cos\theta)\varphi_{n-1-k}(\cos\theta)=\sqrt{2\pi\sin\theta}\,\operatorname{Re}\bigl(e^{in\theta}e^{-i(k+\frac12)\theta-i\pi/4}\bigr)+O_{\mathcal K,k}(n^{-1}).
$$
In particular, at a node, the left side equals $g_k(\phi_i,\eta_i)+O_{\mathcal K,k}(1/n)$, where $g_k(\phi,\eta):=\sqrt{2\pi\sin\phi}\,\operatorname{Re}(\eta e^{-i(k+\frac12)\phi-i\pi/4})$ is continuous on $[0,\pi]\times S^1$.

*Proof.* Proposition 8.2 with $j=n-1-k$ gives $\varphi_j(\cos\theta)=s^{-1/2}u_j=\sqrt{2/(\pi s)}\cos((n-k-\frac12)\theta-\frac\pi4)+O_{\mathcal K}(1/n)$. Multiply by $n\lambda_n=\pi s+O(1/n)$ from (L1). $\square$

---

## 9. The low-frequency sine deficit

Define $\Delta_n=2n-\pi\sum_i\sin\phi_i$, and recall $\sigma_k=\sum_i\cos k\phi_i$.

**Lemma 9.1 (D1).** For every node set,
$$
\Delta_n=-\frac12\int_0^1(1+r^{-2})\log\bigl(F_n(r)F_n(-r)\bigr)\,dr. \tag{D1}
$$

*Proof.* The cosine series $\sin\phi=\frac2\pi-\frac4\pi\sum_{k\ge2\text{ even}}\frac{\cos k\phi}{k^2-1}$ gives $\Delta_n=4\sum_{k\text{ even}}\sigma_k/(k^2-1)$. On $\mathbb D$, $\log F_n(z)=\sum_i[\log(1-e^{i\phi_i}z)+\log(1-e^{-i\phi_i}z)]=-2\sum_{k\ge1}\sigma_kz^k/k$. So $\log F_n(r)+\log F_n(-r)=-4\sum_{k\text{ even}}\sigma_kr^k/k$. Also
$$
\int_0^1(1+r^{-2})r^k\,dr=\frac1{k+1}+\frac1{k-1}=\frac{2k}{k^2-1}\qquad(k\ge2).
$$
Termwise integration is justified by Tonelli, since $\sum_k|\sigma_k|\cdot4/(k^2-1)\le4n\sum_k(k^2-1)^{-1}<\infty$. $\square$

**Lemma 9.2.** Along $\mathcal N'$, $\Delta_n\to\Delta:=-\frac12\int_0^1(1+r^{-2})\log(F(r)F(-r))\,dr$, and the integral converges absolutely.

*Proof.* We bound the integrand uniformly in $n$ and use dominated convergence.

*Near $r=0$.* $F$ is zero-free on $|z|\le\frac34$, so $\min_{|z|\le3/4}|F|>0$. Since $F_n\to F$ uniformly there, $F_n/F\to1$ uniformly, and for large $n$, $\log F_n=\log F+\operatorname{Log}(F_n/F)$ on $|z|\le\frac34$. Both sides are analytic and vanish at 0, so the branches agree. Hence $|\log F_n|\le C$ there, and by Cauchy's estimates $|[z^k]\log F_n|\le C(4/3)^k$. The function $\log F_n(r)+\log F_n(-r)$ is even and vanishes at $0$. So it is at most $2C\sum_{k\ge2}(4r/3)^k\le C'r^2$ for $r\le\frac12$. This bound is uniform for large $n\in\mathcal N'$; it uses the subsequence through $F_n\to F$. The integrand is therefore bounded on $(0,\frac12]$.

*Near $r=1$.* For $r\in[\frac12,1)$:

- Upper bound: $|F_n(\pm r)|=|A_n(\pm r)|/(1-r^2)^{1/2}\le\|A_n\|_{H^2}/(1-r^2)\le C/(1-r)$.
- Lower bound: put $y_r=(r+r^{-1})/2>1$. Interpolating $T_{n-1}$ and using $l_i(y)=b_iW_n(y)/(y-x_i)$ and Lemma 5.1,
$$
\frac{r^{-(n-1)}}2\le|T_{n-1}(y_r)|\le|W_n(y_r)|\frac{\sum|b_i|}{y_r-1}\le\frac{\sqrt{C_1}\,|F_n(r)|}{2r^n(y_r-1)} .
$$
Since $y_r-1=(1-r)^2/(2r)$, this gives $F_n(r)\ge(1-r)^2/(2\sqrt{C_1})$. At $-r$ use $|T_{n-1}(-y_r)|=|T_{n-1}(y_r)|$, $|-y_r-x_i|\ge y_r-1$ and $F_n(-r)=2(-r)^nW_n(-y_r)$.
- Both values are positive, since $1\mp2x_ir+r^2\ge(1-r)^2$.

So $|\log(F_n(r)F_n(-r))|\le C(1+|\log(1-r)|)$, which is integrable, and the same bounds pass to $F$. Pointwise convergence holds because $F_n\to F$ locally uniformly. $\square$

**Lemma 9.3 (D2).** $\Delta=\int_0^\pi H\,\Lambda s\,d\theta$, where $s=|\sin|$ on $\mathbb T$. Note $\Lambda s\in L^2$, since $s$ is Lipschitz.

*Proof.* By Lemma 7.2, $\log F(r)+\log F(-r)=2\sum_{k\text{ even}}L_kr^k$. So
$$
\Delta=-\sum_{k\text{ even}}L_k\frac{2k}{k^2-1}.
$$
Termwise integration is justified because $\sum|L_k|\frac{2k}{k^2-1}\le(\sum L_k^2)^{1/2}(\sum(\frac{2k}{k^2-1})^2)^{1/2}<\infty$. On the other side, $\hat s(\pm k)=-\frac2\pi(k^2-1)^{-1}$ for even $k\ge2$ and $0$ for odd $k$. With $\hat H(\pm k)=L_k/2$, Parseval gives
$$
\int_0^\pi H\Lambda s=\frac12\cdot2\pi\sum_k\hat H(k)\,|k|\,\hat s(k)=-\sum_{k\text{ even}}L_k\frac{2k}{k^2-1}.\qquad\square
$$

---

## 10. The top Legendre modes

Let $r_i=l_i-\lambda_n(x_i)K_{n-1}(\cdot,x_i)$. Since $\langle l_i,K_{n-1}(\cdot,x_i)\rangle=l_i(x_i)=1$, $\|r_i\|^2=\|l_i\|^2-\lambda_n(x_i)$. So
$$
E_n:=\sum_i\|r_i\|^2=I-\sum_i\lambda_n(x_i)\ge0,\qquad
n(2-I)=\Delta_n-\sum_i\bigl(n\lambda_n(x_i)-\pi\sin\phi_i\bigr)-nE_n. \tag{10.1}
$$
By (L1), $|\sum_i(n\lambda_n(x_i)-\pi\sin\phi_i)|\le C_L$. Under (H), $n(2-I)\ge0$, so $nE_n\le\Delta_n+C_L=O(1)$ along $\mathcal N'$.

**Lemma 10.1 (T1).** For $x\in[-1,1]$ let $\alpha_k(x)=[z^k]\,A(z)/(1-2xz+z^2)$. For each fixed $k\ge0$,
$$
\max_{1\le i\le n}\Bigl|\frac{\langle l_i,\varphi_{n-1-k}\rangle}{b_i}-\sqrt\pi\,\alpha_k(x_i)\Bigr|\to0 .\tag{T1}
$$

*Proof.* $R_i(x):=l_i/b_i=W_n(x)/(x-x_i)$ is a polynomial of degree $n-1$. Write $R_i=\sum_{j<n}c_j\varphi_j$, so that $c_j=\langle l_i,\varphi_j\rangle/b_i$. With $x=(z+z^{-1})/2$,
$$
z^{n-1}R_i(x)=\frac{F_n(z)}{1-2x_iz+z^2}\qquad\text{(a polynomial in }z).
$$
From $(1-2xz+z^2)^{-1/2}=(1-e^{i\theta}z)^{-1/2}(1-e^{-i\theta}z)^{-1/2}$ we get $P_j(\cos\theta)=\sum_{b=0}^jg_bg_{j-b}e^{i(j-2b)\theta}$. Hence
$$
\Pi_j(z):=z^j\varphi_j(x)=\sqrt{j+\tfrac12}\sum_{b=0}^jg_bg_{j-b}z^{2b} .
$$
Let $\pi_m(j)=[z^m]\Pi_j$. This vanishes for odd $m$, and $\pi_{2b}(j)=\sqrt{j+\frac12}\,g_bg_{j-b}$. Comparing coefficients of $z^k$ for $k<n$:
$$
\gamma^{(n)}_k(x_i):=[z^k]\frac{F_n(z)}{1-2x_iz+z^2}=\sum_{k'=0}^{k}c_{n-1-k'}\;\pi_{k-k'}(n-1-k'). \tag{10.2}
$$
As $j\to\infty$ with $b$ fixed, $\sqrt{j+\frac12}\,g_{j-b}\to\pi^{-1/2}$ [E11]. So $\pi_{2b}(n-1-k')\to g_b/\sqrt\pi$, and the diagonal limit is $\pi_0^\infty=1/\sqrt\pi\ne0$.

Also $\gamma^{(n)}_k(x)=\sum_{p\le k}[z^p]F_n\,U_{k-p}(x)$ with $|U_m|\le m+1$ on $[-1,1]$. So $\gamma^{(n)}_k\to\gamma_k(x):=[z^k]F/(1-2xz+z^2)$ uniformly on $[-1,1]$.

Solving the triangular system (10.2) inductively shows that $c_{n-1-k}\to a_k(x_i)$ uniformly in $i$. The limits satisfy $\sum_{k'\le k}a_{k'}g_{(k-k')/2}/\sqrt\pi=\gamma_k$, with $g_{m/2}:=0$ for odd $m$. That is, $\bigl(\sum a_kz^k\bigr)(1-z^2)^{-1/2}/\sqrt\pi=F(z)/(1-2xz+z^2)$ as formal power series. Hence $\sum a_kz^k=\sqrt\pi A(z)/(1-2xz+z^2)$. $\square$

**Lemma 10.2 (boundary identity).** Let $f_j(z)=\sum_{p>j}A_pz^{p-j}\in H^2$ for $j\ge0$. Then for a.e. $\theta\in(0,\pi)$ and every $k\ge0$,
$$
\sin\theta\;\alpha_k(\cos\theta)=\operatorname{Im}\bigl(e^{i(k+1)\theta}\overline{A^*(\theta)}\bigr)+\operatorname{Im}f^*_{k+1}(\theta).
$$

*Proof.* $[z^m](1-2\cos\theta\,z+z^2)^{-1}=U_m(\cos\theta)=\sin((m+1)\theta)/\sin\theta$. So $\sin\theta\,\alpha_k=\operatorname{Im}\bigl(e^{i(k+1)\theta}\sum_{p\le k}A_pe^{-ip\theta}\bigr)$. In $L^2(\mathbb T)$, with real $A_p$,
$$
e^{i(k+1)\theta}\overline{A^*}-e^{i(k+1)\theta}\sum_{p\le k}A_pe^{-ip\theta}=\sum_{p>k}A_pe^{-i(p-k-1)\theta}=\overline{A_{k+1}+f^*_{k+1}} .
$$
Taking imaginary parts, and using that $A_{k+1}$ is real, gives the claim a.e. No pointwise convergence of a Fourier series is used. $\square$

**Proposition 10.3 (T3).**
$$
\liminf_n\,nE_n\ \ge\ \mathcal E:=\int_0^\pi\frac{\sum_{j\ge1}(\operatorname{Im}f^*_j)^2}{|F^*|^2}\,d\theta .\tag{T3}
$$
In particular $\mathcal E<\infty$.

*Proof.* Since $r_i\in\operatorname{span}\{\varphi_0,\dots,\varphi_{n-1}\}$ and $\langle K_{n-1}(\cdot,x_i),\varphi_j\rangle=\varphi_j(x_i)$, for every $K\le n$
$$
nE_n\ge\frac1n\sum_i\sum_{k<K}\bigl(n\langle r_i,\varphi_{n-1-k}\rangle\bigr)^2,\qquad
n\langle r_i,\varphi_{n-1-k}\rangle=t_i\frac{\langle l_i,\varphi_{n-1-k}\rangle}{b_i}-n\lambda_n(x_i)\varphi_{n-1-k}(x_i).
$$
Define the continuous function $h_k(\phi,t,\eta)=\sqrt\pi\,t\,\alpha_k(\cos\phi)-g_k(\phi,\eta)$ on $\mathsf X$. Fix a compact $\mathcal K\subset(0,\pi)$ and $R>0$. By (T1) and Corollary 8.5,
$$
n\langle r_i,\varphi_{n-1-k}\rangle=h_k(\phi_i,t_i,\eta_i)+\epsilon_{n,i},
$$
with $\max\{|\epsilon_{n,i}|:\phi_i\in\mathcal K,|t_i|\le R\}\to0$.

Take $\psi\in C_c((0,\pi)\times\mathbb R)$ with $0\le\psi\le1$ and support in $\mathcal K\times[-R,R]$. Expanding the squares, with $h_k$ bounded on the support,
$$
nE_n\ge\int\psi\sum_{k<K}h_k^2\,d\nu_n+o(1)\to\int\psi\sum_{k<K}h_k^2\,d\nu .
$$
Let $\psi\uparrow1$ (monotone convergence), then $K\to\infty$. This gives $\liminf nE_n\ge\int\sum_{k\ge0}h_k^2\,d\nu$.

Only now do we substitute (P4). For $\nu$-a.e. $\omega$, $\eta=itF^*(\phi)/\sin\phi$, and by (5.1), $F^*=A^*e^{-i(\phi/2-\pi/4)}/\sqrt{2\sin\phi}$. So
$$
\eta e^{-i(k+\frac12)\phi-i\pi/4}=\frac{it}{\sin\phi}\cdot\frac{A^*e^{-i(k+1)\phi}}{\sqrt{2\sin\phi}},
\quad\text{hence}\quad
g_k=\frac{\sqrt\pi\,t}{\sin\phi}\operatorname{Im}\bigl(e^{i(k+1)\phi}\overline{A^*}\bigr).
$$
By Lemma 10.2, $h_k=\sqrt\pi\,t\operatorname{Im}f^*_{k+1}(\phi)/\sin\phi$. With $t^2=\sin^2\phi/|F^*|^2$ from (P4), $h_k^2=\pi(\operatorname{Im}f^*_{k+1})^2/|F^*|^2$. This depends only on $\phi$, and the $\phi$-marginal is $d\phi/\pi$, which gives (T3). Finiteness follows from $nE_n=O(1)$. $\square$

**Proposition 10.4 (T4).**
$$
\limsup_{n\in\mathcal N'}n(2-I(X_n))\ \le\ \Delta+\frac12\int_0^\pi\operatorname{Re}\frac{F^*(\theta)^2}{|F^*(\theta)|^2}\,d\theta-\mathcal E .\tag{T4}
$$

*Proof.* Use (10.1). Fix $\varepsilon\in(0,\pi/4)$ and $\psi_\varepsilon\in C[0,\pi]$ with $0\le\psi_\varepsilon\le1$, $\psi_\varepsilon=1$ on $[2\varepsilon,\pi-2\varepsilon]$, and $\psi_\varepsilon=0$ within $\varepsilon$ of the endpoints.

*Endpoint strips.* By (L1), $\bigl|\sum_i(1-\psi_\varepsilon(\phi_i))(n\lambda_n(x_i)-\pi\sin\phi_i)\bigr|\le C_L\int(1-\psi_\varepsilon)\,d\nu_n\to C_L\pi^{-1}\int(1-\psi_\varepsilon)\le4C_L\varepsilon/\pi$. Only (L1) is used near the endpoints; no second-order endpoint asymptotic is needed.

*Interior.* By (L2) on $[\varepsilon,\pi-\varepsilon]$ and $\cos2n\phi_i=\operatorname{Re}\eta_i^2$,
$$
\sum_i\psi_\varepsilon(\phi_i)(n\lambda_n(x_i)-\pi\sin\phi_i)=\frac\pi2\int\psi_\varepsilon\operatorname{Re}(\eta^2)\,d\nu_n+O_\varepsilon(n^{-1})\to\frac\pi2\int\psi_\varepsilon\operatorname{Re}(\eta^2)\,d\nu .
$$
By (P4) the limit equals $-\frac12\int_0^\pi\psi_\varepsilon\operatorname{Re}(F^{*2}/|F^*|^2)\,d\theta$.

Combining with Lemma 9.2 and (T3), then letting $\varepsilon\to0$ by dominated convergence (the phase term has modulus at most 1), gives (T4). $\square$

---

## 11. Smoothing, the cancellation identity, and the positive-kernel bound

Throughout, $A$, $F$, $B$, $H$, $f_j$, $\mathcal E$ are the limit objects. They satisfy $A\in H^2$ with real coefficients and $A(0)=1$, $A$ outer (Lemma 7.2), $B\in H^2$ (Lemma 7.1), and $\mathcal E<\infty$ (T3). On $(0,\pi)$ we write $s=\sin\theta$, $z=e^{i\theta}$, and drop the stars on boundary values.

**Lemma 11.1 (S1).** $Bf_j\in H^2$ for all $j\ge1$, and $\sum_{j\ge1}\|Bf_j\|_{H^2}^2<\infty$.

*Proof.* From $f_j=z(A_{j+1}+f_{j+1})$, on the circle
$$
s\operatorname{Re}f_{j+1}=\operatorname{Im}f_j-\cos\theta\operatorname{Im}f_{j+1}-sA_{j+1}.
$$
So for $j\ge1$, $s^2|f_{j+1}|^2\le3(\operatorname{Im}f_j)^2+4(\operatorname{Im}f_{j+1})^2+3s^2A_{j+1}^2$. Also $s^2|f_1|^2\le2s^2A_2^2+2s^2|f_2|^2$. Dividing by $|F|^2$, summing, and integrating over $(0,\pi)$,
$$
\int_0^\pi\frac{s^2\sum_{j\ge1}|f_j|^2}{|F|^2}\le C\mathcal E+C\Bigl(\sum A_p^2\Bigr)\int_0^\pi\frac{s^2}{|F|^2}<\infty,
$$
using Lemma 7.1.

$Bf_j$ is a product of two $H^2$ functions, hence in $H^1$. Its boundary function $B^*f_j^*$ has modulus $2s|f_j|/|F|$, which lies in $L^2$. By [E8], $Bf_j\in H^2$. By evenness of moduli,
$$
\sum_j\|Bf_j\|^2_{H^2}=\frac1\pi\int_0^\pi\frac{4s^2\sum_j|f_j|^2}{|F|^2}<\infty.\qquad\square
$$

For $0<r<1$ define
$$
A^{(r)}(z)=A(rz),\quad F^{(r)}=A^{(r)}/(1-z^2)^{1/2},\quad f^{(r)}_j(z)=\sum_{p>j}r^pA_pz^{p-j}=r^jf_j(rz).
$$
Then $A^{(r)}$ is analytic on $|z|<1/r$, has real coefficients, and $A^{(r)}(0)=1$. It is zero-free on $\overline{\mathbb D}$, since $A=(1-z^2)^{1/2}F$ is zero-free on $\mathbb D$.

**Lemma 11.2 (S2).** For every $\beta\in C_c((0,\pi))$ with $\beta\ge0$,
$$
\lim_{r\uparrow1}\int_0^\pi\beta\frac{\sum_{j\ge1}(\operatorname{Im}f^{(r)}_j)^2}{|F^{(r)}|^2}\,d\theta=\int_0^\pi\beta\frac{\sum_{j\ge1}(\operatorname{Im}f_j)^2}{|F|^2}\,d\theta .
$$

*Proof.* Write $h_j=Bf_j$. Since $1/A(rz)=B(rz)/(1-r^2z^2)^{3/2}$,
$$
\frac{f^{(r)}_j}{F^{(r)}}(z)=r^jm_r(z)\,h_j(rz),\qquad m_r(z)=\frac{(1-z^2)^{1/2}}{(1-r^2z^2)^{3/2}} .
$$
On $\operatorname{supp}\beta\subset[\delta',\pi-\delta']$, $|1-\rho e^{2i\theta}|^2\ge2\rho(1-\cos2\delta')$ for $\rho\in[\frac12,1]$. So $m_r$ is bounded uniformly for $r^2\ge\frac12$, and $m_r\to m_1=(1-z^2)^{-1}$ uniformly there.

By [E6] and $r^j\to1$, $\|r^jh_j(r\cdot)-h_j\|_{L^2(\mathbb T)}\to0$ for each $j$. Also $\|r^jh_j(r\cdot)-h_j\|^2\le4\|h_j\|^2_{H^2}\cdot2\pi$, which is summable by (S1). Dominated convergence in $j$ gives $(r^jh_j(r\cdot))_j\to(h_j)_j$ in $L^2(\mathbb T;\ell^2)$. Hence $Y_r:=(f^{(r)}_j/F^{(r)})_j\to Y:=(m_1h_j)_j=(f_j/F)_j$ in $L^2(\operatorname{supp}\beta;\ell^2)$.

Let $\omega_r=F^{(r)}/|F^{(r)}|$ and $\omega=F/|F|$. Radial limits of $A$ give $\omega_r\to\omega$ a.e. Then $\|Y_r\omega_r-Y\omega\|\le\|Y_r-Y\|+\|Y(\omega_r-\omega)\|\to0$, the second term by dominated convergence. Since $\operatorname{Im}f^{(r)}_j/|F^{(r)}|=\operatorname{Im}\bigl((f^{(r)}_j/F^{(r)})\,\omega_r\bigr)$, the imaginary parts converge in $L^2(\operatorname{supp}\beta;\ell^2)$, and $\beta$ is bounded. $\square$

From here to the end of §11, **$\beta\in C_c^\infty((0,\pi))$ with $0\le\beta\le1$**. Lemma 11.2 holds for continuous $\beta$, but the pairing below uses smoothness.

**Lemma 11.3 (S3: cancellation identity).** Fix $r$ and suppress the superscript $(r)$. Let $p=|A|^2$ on $\mathbb T$, a smooth even function. Then for every $\theta\in(0,\pi)$,
$$
\frac{\sum_{j\ge1}(\operatorname{Im}f_j)^2}{|F|^2}=s\operatorname{Re}\frac{zF'}{F}+\frac12\operatorname{Re}\frac{F^2}{|F|^2}+\frac{-\Lambda p+\cot\theta\,\mathcal Hp}{4|F|^2}. \tag{S3}
$$

*Proof.* All series below converge absolutely, because $A_p=O(\rho^p)$ for some $\rho<1$. Let $w=e^{i\theta}$ with $w^2\ne1$.

*(i) The sum of $|f_j|^2$.* $|f_j(w)|^2=\sum_{p,q>j}A_pA_qw^{p-q}$. Summing over $j\ge0$ counts each pair $(p,q)$ $\min(p,q)$ times. Write $\min(p,q)=\frac12(p+q-|p-q|)$. Using $\overline{A(w)}=\sum A_qw^{-q}$ and $\hat p(k)=\sum_{p-q=k}A_pA_q$, we get
$$
\sum_{j\ge0}|f_j(w)|^2=\operatorname{Re}\bigl(\overline{A}\,wA'\bigr)-\tfrac12\Lambda p .
$$

*(ii) The sum of $f_j^2$.* $f_j(w)^2=\sum_{p,q>j}A_pA_qw^{p+q-2j}$. For fixed $p,q$, the sum over $0\le j<\min(p,q)$ of $w^{p+q-2j}$ equals $\frac{w^2}{1-w^2}(w^{|p-q|}-w^{p+q})$. Let $L=\hat p(0)+2\sum_{k\ge1}\hat p(k)w^k$. Then $\sum A_pA_qw^{|p-q|}=L$, and since $L=p+i\mathcal Hp$ on the circle,
$$
\sum_{j\ge0}f_j(w)^2=\frac{w^2}{1-w^2}\bigl(L-A^2\bigr).
$$

*(iii) Combine.* We have $\frac{w^2}{1-w^2}=-\frac12+\frac i2\cot\theta$ and $(\operatorname{Im}f)^2=\frac12(|f|^2-\operatorname{Re}f^2)$. Subtract the $j=0$ term $(\operatorname{Im}f_0)^2=(\operatorname{Im}A)^2=\frac12p-\frac12\operatorname{Re}A^2$, using that $A_0$ is real. This gives
$$
\sum_{j\ge1}(\operatorname{Im}f_j)^2=\tfrac12\operatorname{Re}(\overline AwA')-\tfrac p4+\tfrac14\bigl(\operatorname{Re}A^2-\cot\theta\operatorname{Im}A^2\bigr)+\tfrac14\bigl(-\Lambda p+\cot\theta\,\mathcal Hp\bigr).
$$

*(iv) Rewrite in terms of $F$.* From $A=(1-w^2)^{1/2}F$: $wA'/A=-\frac{w^2}{1-w^2}+wF'/F$, and $\operatorname{Re}\bigl(-\frac{w^2}{1-w^2}\bigr)=\frac12$. So $\frac12\operatorname{Re}(\overline AwA')=\frac p4+\frac p2\operatorname{Re}(wF'/F)$. Also $p=2s|F|^2$ by (5.1). Finally,
$$
\operatorname{Re}X-\cot\theta\operatorname{Im}X=\operatorname{Re}\bigl((1+i\cot\theta)X\bigr),\qquad (1+i\cot\theta)(1-w^2)=(1+i\cot\theta)(-2is\,w)=2 .
$$
So $\operatorname{Re}A^2-\cot\theta\operatorname{Im}A^2=2\operatorname{Re}F^2$. Dividing by $|F|^2$ gives (S3). $\square$

**Lemma 11.4 (S4 and the symmetric pairing).** Keep $r$ fixed. Put $G(x)=|F^{(r)}(e^{i\arccos x})|^2$ for $|x|<1$ and $G=0$ otherwise. Put $b(x)=\beta(\arccos x)\sqrt{1-x^2}$ and $v=b/G$, both extended by zero. Then
$$
\int_0^\pi\beta\,\frac{\Lambda p-\cot\theta\,\mathcal Hp}{4|F^{(r)}|^2}\,d\theta=\frac12\int_{\mathbb R}v\,\Lambda_{\mathbb R}G\,dx=\frac1{4\pi}\iint_{\mathbb R^2}\frac{(v(x)-v(y))(G(x)-G(y))}{(x-y)^2}\,dx\,dy. \tag{S4}
$$
The double integral converges absolutely.

*Proof.* *Regularity.* $G=p/(2\sqrt{1-x^2})$ is smooth and positive on $(-1,1)$, and $G\le C_r(1-x^2)^{-1/2}$, so $G\in L^1(\mathbb R)$. Also $v\in C_c^\infty((-1,1))$.

*Change of variables.* Use $\mathcal Hp(\theta)=(2\pi)^{-1}\mathrm{pv}\!\int_{-\pi}^{\pi}p(\phi)\cot\frac{\theta-\phi}2\,d\phi$. Fold by evenness, using $\cot\frac{\theta-\phi}2+\cot\frac{\theta+\phi}2=\frac{2\sin\theta}{\cos\phi-\cos\theta}$. Then substitute $y=\cos\phi$, with $p(\arccos y)=2\sqrt{1-y^2}\,G(y)$:
$$
\frac{\mathcal Hp(\theta)}{\sin\theta}=\frac1\pi\mathrm{pv}\!\int_0^\pi\frac{p(\phi)\,d\phi}{\cos\phi-\cos\theta}=\frac2\pi\mathrm{pv}\!\int_{\mathbb R}\frac{G(y)\,dy}{y-\cos\theta}=-2\,\mathcal H_{\mathbb R}G(\cos\theta).
$$
A symmetric excision in $\phi$ corresponds to an excision in $y$ that is symmetric up to a set of width $O(\varepsilon^2)$. The integrand is $O(1/\varepsilon)$ there and $G$ is smooth, so the two principal values agree.

*The local identity.* Differentiate $\mathcal Hp=-2\sin\theta\,\mathcal H_{\mathbb R}G(\cos\theta)$ in $\theta$, using $\Lambda=\frac{d}{d\theta}\mathcal H$ and $\Lambda_{\mathbb R}=\frac{d}{dx}\mathcal H_{\mathbb R}$:
$$
\Lambda p=-2\cos\theta\,\mathcal H_{\mathbb R}G+2\sin^2\theta\,\Lambda_{\mathbb R}G .
$$
Hence $\Lambda p-\cot\theta\,\mathcal Hp=2\sin^2\theta\,\Lambda_{\mathbb R}G(\cos\theta)$. With $d\theta=dx/\sqrt{1-x^2}$ and $|F^{(r)}|^2=G$, this gives the first equality in (S4).

*Hypersingular form.* For $x$ in a neighborhood $U\Subset(-1,1)$ of $\operatorname{supp}v$,
$$
\Lambda_{\mathbb R}G(x)=\frac1\pi\,\mathrm{pv}\!\int\frac{G(x)-G(y)}{(x-y)^2}\,dy .
$$
To see this, split $G=G\chi+G(1-\chi)$ with $\chi\in C_c^\infty((-1,1))$ equal to 1 on $U$. For $G\chi$ this is the standard formula. For $G(1-\chi)$, which vanishes on $U$, differentiate under the integral sign. On $\operatorname{supp}v$ the truncations at $|x-y|>\varepsilon$ converge uniformly with error $O(\varepsilon)$, by Taylor's theorem.

*Symmetrization.* For fixed $\varepsilon$, the integrals $\iint_{|x-y|>\varepsilon}|v(x)||G(x)-G(y)|(x-y)^{-2}$ and the same with $v(y)$ are finite. They are bounded by $\varepsilon^{-2}(\|v\|_1\|G\|_{L^\infty(U)}+\|v\|_\infty\|G\|_1)$ and by the analogous bound. Exchanging $x\leftrightarrow y$ gives
$$
\iint_{|x-y|>\varepsilon}\frac{v(x)(G(x)-G(y))}{(x-y)^2}=\frac12\iint_{|x-y|>\varepsilon}\frac{(v(x)-v(y))(G(x)-G(y))}{(x-y)^2}.
$$
The symmetric integrand is absolutely integrable on $\mathbb R^2$:

- Near the diagonal inside $U\times U$ it is at most $\|v'\|_\infty\|G'\|_{L^\infty(U)}$.
- If one variable lies in $\operatorname{supp}v$ and the other outside $U$, then $|x-y|\ge\operatorname{dist}(\operatorname{supp}v,U^c)>0$ and $G\in L^1$.
- If both variables lie outside $\operatorname{supp}v$, it vanishes.

Let $\varepsilon\to0$ by dominated convergence. $\square$

**Lemma 11.5 (S5: AM–GM).** In the setting of Lemma 11.4,
$$
\frac1{4\pi}\iint\frac{(v(x)-v(y))(G(x)-G(y))}{(x-y)^2}\le c[\beta]:=\frac1{4\pi}\Bigl[\sqrt b\Bigr]^2 .\tag{S5}
$$
The bound $c[\beta]$ depends only on $\beta$, not on $r$ or $A$.

*Proof.* The numerator equals $b(x)+b(y)-\bigl(v(x)G(y)+v(y)G(x)\bigr)$, and $v,G\ge0$.

- Where $G(x)G(y)>0$, AM–GM gives $v(x)G(y)+v(y)G(x)\ge2\sqrt{v(x)G(x)v(y)G(y)}=2\sqrt{b(x)b(y)}$.
- Where $G(x)=0$ or $G(y)=0$, we have $b(x)b(y)=0$, and the inequality is trivial.

Hence the numerator is at most $(\sqrt{b(x)}-\sqrt{b(y)})^2$. $\square$

**Proposition 11.6 (S6).** For every $\beta\in C_c^\infty((0,\pi))$ with $0\le\beta\le1$,
$$
\mathcal E\ \ge\ \int_0^\pi\beta\frac{\sum_{j\ge1}(\operatorname{Im}f_j)^2}{|F|^2}\,d\theta\ \ge\ \int_0^\pi H\,\Lambda(\beta s)\,d\theta+\frac12\int_0^\pi\beta\operatorname{Re}\frac{F^2}{|F|^2}\,d\theta-c[\beta]. \tag{S6}
$$
Here $\beta s$ is extended evenly to $\mathbb T$, where it is smooth.

*Proof.* The first inequality holds because $\beta\le1$. Multiply (S3) by $\beta$, integrate, and use (S4)–(S5). At fixed $r$ this gives
$$
\int_0^\pi\beta\frac{\sum_{j\ge1}(\operatorname{Im}f^{(r)}_j)^2}{|F^{(r)}|^2}\ \ge\ \int_0^\pi\beta s\operatorname{Re}\frac{z(F^{(r)})'}{F^{(r)}}+\frac12\int_0^\pi\beta\operatorname{Re}\frac{(F^{(r)})^2}{|F^{(r)}|^2}-c[\beta].
$$
Now let $r\uparrow1$.

*Left side.* Converges by (S2).

*Phase term.* Converges by dominated convergence, since $\omega_r\to\omega$ a.e.

*Derivative term.* Let $u_r(\theta)=\log|F^{(r)}(e^{i\theta})|=\log|A(re^{i\theta})|-\frac12\log|1-e^{2i\theta}|\in L^2(\mathbb T)$. Let $\Psi$ be any smooth function on $\mathbb T$ supported away from $\{0,\pi\}$. We claim
$$
\int_{\mathbb T}\Psi\operatorname{Re}\frac{w(F^{(r)})'}{F^{(r)}}\,d\theta=\int_{\mathbb T}u_r\,\Lambda\Psi\,d\theta .
$$
For the term $\log|A(rw)|=\operatorname{Re}g$, with $g$ analytic across the circle and $g=\sum c_kw^k$, we have $\Lambda\operatorname{Re}g=\operatorname{Re}(wg')$ termwise. For the term $q=-\frac12\log(1-w^2)$, apply the same identity to $q(\rho w)$ with $\rho<1$. We have $\operatorname{Re}(\rho w\,q'(\rho w))=\operatorname{Re}\frac{\rho^2w^2}{1-\rho^2w^2}\to-\frac12=\operatorname{Re}\frac{w^2}{1-w^2}$ uniformly on $\operatorname{supp}\Psi$. Also $\operatorname{Re}q(\rho\cdot)\to\operatorname{Re}q$ in $L^2$, since its coefficients $1/(2k)$ are square-summable.

Apply the claim with $\Psi$ the even extension of $\beta s$. Both sides are even, so
$$
\int_0^\pi\beta s\operatorname{Re}\frac{z(F^{(r)})'}{F^{(r)}}=\int_0^\pi u_r\,\Lambda(\beta s).
$$
By Lemma 7.2(4), $u_r\to H$ in $L^2(\mathbb T)$, and $\Lambda(\beta s)\in C^\infty$. Hence the right side tends to $\int_0^\pi H\Lambda(\beta s)$. $\square$

---

## 12. Removing the endpoint cutoff; the constant

Fix $\chi_1\in C^\infty([0,\infty))$ with $0\le\chi_1\le1$, $\chi_1=0$ on $[0,1]$, and $\chi_1=1$ on $[2,\infty)$. For $0<\delta<\frac18$ let $\chi_\delta(\theta)=\chi_1(\min(\theta,\pi-\theta)/\delta)$ and $\beta_\delta=\chi_\delta^2\in C_c^\infty((0,\pi))$. Let $g(x)=(1-x^2)_+^{1/4}$. Then
$$
\sqrt{b_\delta}(x)=\chi_\delta(\arccos x)\,g(x).
$$

**Lemma 12.1.** $\int_0^\pi H\Lambda(\beta_\delta s)\,d\theta\to\int_0^\pi H\Lambda s\,d\theta=\Delta$ as $\delta\to0$.

*Proof.* On $\mathbb T$, $\|\Lambda h\|_{L^2}=\|h'\|_{L^2}$ by Parseval. Let $h=(\beta_\delta-1)s$. Then $h'=\beta_\delta's+(\beta_\delta-1)s'$ is supported where $\min(|\theta|,\pi-|\theta|)\le2\delta$, a set of measure $8\delta$. There $|\beta'_\delta s|\le(2\|\chi_1'\|_\infty/\delta)\cdot2\delta$ and $|(\beta_\delta-1)s'|\le1$. So $\|\Lambda h\|_{L^2}=O(\sqrt\delta)$, and
$$
\Bigl|\int_0^\pi H\Lambda h\Bigr|=\frac12\Bigl|\int_{\mathbb T}H\Lambda h\Bigr|\le\frac12\|H\|_{L^2}\|\Lambda h\|_{L^2}\to0 .
$$
The limit equals $\Delta$ by Lemma 9.3. $\square$

**Lemma 12.2 ($H^{1/2}$ bound for power profiles).** Let $\varrho$ be continuous on $\mathbb R$, vanishing on $(-\infty,0]\cup[2,\infty)$, and locally absolutely continuous on $(0,\infty)$. Suppose that for a.e. $u\in(0,2)$,
$$
|\varrho(u)|\le Ku^{1/4},\qquad |\varrho'(u)|\le Ku^{-3/4}.
$$
Then $[\varrho]^2\le50K^2$.

*Proof.* By symmetry $[\varrho]^2=2\iint_{u>v}$. Note $|\varrho'(w)|\le Kw^{-3/4}$ for a.e. $w>0$, since $\varrho'=0$ on $(2,\infty)$. Split the pairs $u>v$ into three cases.

- **Comparable, $u/2<v<u$.** Here $|\varrho(u)-\varrho(v)|\le K(u-v)(u/2)^{-3/4}$. So $\int_{u/2}^u(\varrho(u)-\varrho(v))^2(u-v)^{-2}dv\le K^2(u/2)^{-1/2}$. If $u>4$, then $\varrho(u)=\varrho(v)=0$. The total over $u\in(0,4]$ is at most $4\sqrt2\,K^2$.
- **Separated, $v\le u/2$, $u>0$.** Here $u-v\ge u/2$. Use $(\varrho(u)-\varrho(v))^2\le2\varrho(u)^2+2\varrho(v)^2$. For the first part, $\int_{v\le u/2}(u-v)^{-2}dv=2/u$, so it contributes at most $\int_0^24K^2u^{-1/2}du=8\sqrt2K^2$. For the second part, $\varrho(v)\ne0$ needs $v\in(0,2)$, and $\int_{u\ge2v}(u-v)^{-2}du=1/v$, so it contributes at most $\int_0^22K^2v^{-1/2}dv=4\sqrt2K^2$.
- **$u\le0$.** Both values vanish.

The total is $2\cdot16\sqrt2K^2<50K^2$. $\square$

**Lemma 12.3.** $c[\beta_\delta]\to\frac1{4\pi}[g]^2$ as $\delta\to0$.

*Proof.* Write $\sqrt{b_\delta}=g+e_\delta^++e_\delta^-$, where $e_\delta^\pm=(\chi_\delta(\arccos x)-1)g(x)\,1_{\{\pm x>0\}}$. By the triangle inequality for $[\cdot]$, it suffices to show $[e^\pm_\delta]^2=O(\delta)$.

Consider $e^+_\delta$. Substitute $x=1-\delta^2u$ and put $\varrho_\delta(u)=\delta^{-1/2}e^+_\delta(1-\delta^2u)$. For $0<u<\delta^{-2}$, that is $0<x<1$,
$$
\varrho_\delta(u)=\bigl(\chi_\delta(\arccos(1-\delta^2u))-1\bigr)\bigl(u(2-\delta^2u)\bigr)^{1/4}.
$$
$\varrho_\delta$ vanishes for $u\le0$ (where $g=0$) and for $u\ge\delta^{-2}$ (where the indicator $1_{\{x>0\}}$ vanishes). It also vanishes for $(1-\cos2\delta)/\delta^2\le u<\delta^{-2}$, because there $\arccos x\in[2\delta,\pi/2)$ and $\chi_\delta=1$. The threshold $(1-\cos2\delta)/\delta^2=2\sin^2\delta/\delta^2$ is at most 2. The seminorm is invariant under $x\mapsto1-\delta^2u$: $dx\,dy$ and $(x-y)^2$ both scale by $\delta^4$. Hence $[e^+_\delta]^2=\delta[\varrho_\delta]^2$.

Now check the hypotheses of Lemma 12.2 with $K$ independent of $\delta$. On $0<u<2$ we have $\delta^2u\le\frac12$.

- $|\varrho_\delta|\le(2u)^{1/4}$.
- $\frac{d}{du}\arccos(1-\delta^2u)=\delta/\sqrt{u(2-\delta^2u)}\le\delta u^{-1/2}$. Since $|\chi_\delta'|\le\|\chi_1'\|_\infty/\delta$, the cutoff factor has derivative at most $\|\chi_1'\|_\infty u^{-1/2}$. Multiplied by $(2u)^{1/4}$, this is at most $2^{3/4}\|\chi_1'\|_\infty u^{-3/4}$, using $u\le2$.
- $\frac{d}{du}(u(2-\delta^2u))^{1/4}\le\frac12u^{-3/4}$.

So $K=2^{1/4}+\frac12+2^{3/4}\|\chi_1'\|_\infty$ works. Lemma 12.2 gives $[e^+_\delta]^2\le50K^2\delta$. Reflection $x\mapsto-x$ handles $e^-_\delta$. $\square$

**Lemma 12.4 (the constant).** $\frac1{4\pi}[g]^2=c_*$.

*Proof.* By Plancherel, $\int(g(x+h)-g(x))^2dx=(2\pi)^{-1}\int|e^{ih\xi}-1|^2|\hat g(\xi)|^2d\xi$. Also $\int_{\mathbb R}|e^{ih\xi}-1|^2h^{-2}dh=2\pi|\xi|$. By Tonelli, $[g]^2=\int_{\mathbb R}|\xi|\,|\hat g(\xi)|^2d\xi$.

By [E12, 10.9.4] with $\nu=\frac34$, $\hat g(\xi)=\int_{-1}^1(1-x^2)^{1/4}\cos(x\xi)\,dx=\sqrt\pi\,\Gamma(\frac54)(2/|\xi|)^{3/4}J_{3/4}(|\xi|)$. Hence
$$
[g]^2=2\pi\,\Gamma(\tfrac54)^2\,2^{3/2}\int_0^\infty t^{-1/2}J_{3/4}(t)^2\,dt .
$$
By [E12, 10.22.57] with $\mu=\nu=\frac34$ and $\lambda=\frac12$, the integral equals
$$
\frac{\Gamma(\frac12)\Gamma(1)}{2^{1/2}\Gamma(\frac34)^2\Gamma(\frac32)}=\frac{\sqrt2}{\Gamma(\frac34)^2}.
$$
So $\frac1{4\pi}[g]^2=2\Gamma(\frac54)^2/\Gamma(\frac34)^2$. Since $\Gamma(\frac54)=\frac14\Gamma(\frac14)$ and $\Gamma(\frac34)=\pi\sqrt2/\Gamma(\frac14)$ [E11], this equals $\Gamma(\frac14)^4/(16\pi^2)=c_*$. $\square$

**The integration domain.** The double integral in (S5) is over $\mathbb R^2$. Pairs with one point outside $[-1,1]$ contribute exactly
$$
\frac1{4\pi}\cdot2\int_{-1}^1g^2\Bigl(\frac1{1-x}+\frac1{1+x}\Bigr)dx=\frac1{4\pi}\cdot4\int_{-1}^1\frac{dx}{\sqrt{1-x^2}}=1 .
$$
So the $[-1,1]^2$ part equals $c_*-1=0.0942\ldots$. So $c_*$ can equivalently be written as $1+\frac1{4\pi}\iint_{[-1,1]^2}(g(x)-g(y))^2(x-y)^{-2}\,dx\,dy$.

**Proposition 12.5.** $\Delta+\frac12\int_0^\pi\operatorname{Re}(F^{*2}/|F^*|^2)\,d\theta-\mathcal E\le c_*$.

*Proof.* Apply (S6) with $\beta=\beta_\delta$:
$$
\Delta+\frac12\int_0^\pi\operatorname{Re}\frac{F^{*2}}{|F^*|^2}-\mathcal E\ \le\ \Bigl(\Delta-\int_0^\pi H\Lambda(\beta_\delta s)\Bigr)+\frac12\int_0^\pi(1-\beta_\delta)\operatorname{Re}\frac{F^{*2}}{|F^*|^2}+c[\beta_\delta].
$$
As $\delta\to0$, the first term tends to 0 by Lemma 12.1, the second tends to 0 by dominated convergence, and the third tends to $c_*$ by Lemmas 12.3–12.4. $\square$

---

## 13. Proof of Theorem A(c), and what "uniform" means

Let $\kappa_n=\max_Xn(2-I(X))$, which exists by Lemma 1.1, and let $L=\limsup_n\kappa_n$. By Theorem A(b), $L\le807$.

Suppose $L>c_*$. Choose an infinite $\mathcal N$ with $\kappa_n\to L$ along $\mathcal N$, and maximizers $X_n$. Since $n(2-I(X_n))\to L>0$, we have $I(X_n)<2$ for large $n$, so (H) holds. Sections 5–10 produce $\mathcal N'\subset\mathcal N$ and limit objects with
$$
\lim_{\mathcal N'}n(2-I(X_n))\le\Delta+\frac12\int_0^\pi\operatorname{Re}\frac{F^{*2}}{|F^*|^2}-\mathcal E
$$
(Proposition 10.4). By Proposition 12.5 the right side is at most $c_*$. The left side equals $L$, a contradiction. Hence $L\le c_*$.

**Remarks on the quantifiers.**

1. The constant $c_*$ in Proposition 12.5 does not depend on the limit envelope $F$. This is why one extracted subsequence suffices.
2. The statement "$I(X)\ge2-c_*/n+o(1/n)$ uniformly in $X$" means exactly this: there is a single null sequence $\varepsilon_n=\max(0,\kappa_n-c_*)$ with $I(X)\ge2-(c_*+\varepsilon_n)/n$ for every $X$ of size $n$.
3. Compactness gives no effective rate for $\varepsilon_n$. The uniform effective statement is $I\ge2-807/n$, and the constant $\frac{20}3+80\pi^2<797$ from §4 is also admissible.
4. With the companion upper bound, $\kappa_n\to c_*$, that is, $m_n=2-c_*/n+o(1/n)$. $\blacksquare$

**Numerical corroboration (not used in the proof).** Numerical checks confirm the following.

- The closed form of $K_{n-1}(x,x)$ before (8.2) holds to $4\times10^{-15}$ relative error at $n=40,160$.
- (S3) holds to $1.5\times10^{-13}$ for a random real-coefficient $A$.
- The Weber–Schafheitlin value $\sqrt2/\Gamma(3/4)^2$ holds to $1.4\times10^{-6}$.
- The exterior contribution in §12 equals 1.

A second, independent set of checks covers §§4, 5, 7, 8, 10 and 12:

- Legendre asymptotics (§8): on dense grids, $j^2$ times the data error of Lemma 8.1 is at most $0.05$; $N\vartheta$ times the error of Proposition 8.2 is at most $0.17$ on $\vartheta\ge1/N$; $j^2\max_{[0.4,\pi-0.4]}|V_j-2/\pi|\le0.53$; (8.2) and (8.3) hold to rounding; $n^2\max|\lambda_n-\pi\sin\theta/n|\le1.99$; and $n^3\max_{[0.4,\pi-0.4]}$ of the (L2) remainder is $1.70,1.90,1.93,1.92$ at $n=40,160,640,2560$.
- Node estimates (§§4, 7, 9): on the numerical minimizers for $n=32,\dots,256$ and on Gauss–Legendre and Chebyshev nodes, Lemmas 4.1, 4.2 and 4.4 hold with ratios at most $3\times10^{-4}$, $0.021$ and $0.133$; $\frac1n\sum\mathcal L_n(\phi_i)<1.72$; $\sum_ib_iT_{n-1}(x_i)=\frac12$; the coefficient formula of Lemma 7.1 holds to $10^{-14}$; and $F_n(\pm r)$ exceeds the lower bound of Lemma 9.2 by a factor of at least $4.5$.
- Identities (§§10, 11): (S3) and Lemma 10.2 hold to rounding, and the Weber–Schafheitlin integral matches to $10^{-7}$.
- Cutoffs (§12): $[e^+_\delta]^2/\delta\approx10.27$ for $\delta=0.1,\dots,0.005$, within the bound of Lemma 12.2. Further tests are consistent with every step: per-mode residuals against the (T3) integrals, (P4) on the near-optimal nodes, (S4) against direct quadrature, and $c[\beta_\delta]-c_*=O(\delta)$.

---

## References

- P. Erdős, J. Szabados, A. K. Varma, P. Vértesi, *On an interpolation theoretical extremal problem*, Studia Sci. Math. Hungar. 29 (1994), 55–60.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999.
- P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995.
- J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978.
- P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press, 1970.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
- G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23, 1975.
- NIST Digital Library of Mathematical Functions (DLMF), Chapters 5, 10, 18.
