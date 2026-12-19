# Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632>
- **Source problem:** arXiv:2612.11396
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25106897>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000220](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
\title[Minimum Support on Grassmann Graphs]{Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs}

\author{Linh V. H. Le}
\address{Unaffiliated, USA}
\email{vhlinhle@gmail.com}

## Abstract

We prove the conjecture of Filmus and Ihringer (`arXiv:2612.11396`, Section~7), originating in Kiermaier, Mannaert, and Wassermann (2025, Remark~4.5): for every prime power $q \ge 2$ and all integers $n \ge 2k \ge 0$ and $0 \le d \le k$, the minimum support size of a nonempty Boolean function of degree at most~$d$ on the Grassmann graph $J_q(n,k)$ is $\qbin{n-d}{k-d}$. In fact, we establish the sharp $\ell_1/\ell_\infty$ inequality for all nonnegative real functions of degree at most~$d$ and a $d$-intersecting equality criterion that classifies all minimizers via the Complete Intersection Theorem for Vector Spaces. The proof constructs a stabilizer-invariant fractional $q$-Steiner dual certificate whose tail weights solve a $d \times d$ upper-triangular system shown strictly positive by a division-free adjacent-row Gaussian absorption argument.

## Introduction and Main Result

In the Johnson scheme ($q = 1$), a nonempty Boolean function of bounded degree can have strictly smaller support than a star: Kiermaier, Mannaert, and Wassermann~\cite[Remark~4.12]{KMW2025} noted that $m_1(6,3,2) = 2 < \binom{4}{1}$. Over a finite field $\F_q$ ($q \ge 2$), however, they asked in~\cite[Remark~4.5]{KMW2025} for the corresponding minimum support size $m_q(n,k,d)$ on the Grassmann ($q$-Johnson) scheme $J_q(n,k)$, and Filmus and Ihringer~\cite[Section~7]{FI2026} conjectured that the star bound $\qbin{n-d}{k-d}$ is always attained for $n \ge 2k \ge 0$ and $0 \le d \le k$.

Let $V = \F_q^n$ ($q \ge 2$ a prime power), write $\Omega_r(V)$ for its $r$-subspaces, and denote the Gaussian binomial coefficient by $\qbin{a}{b} = \prod_{i=1}^b \frac{q^{a-i+1}-1}{q^i-1}$ for $0 \le b \le a$ ($\qbin{a}{0} = 1$, and $0$ otherwise). Following~\cite[Section~2.2]{FI2026}, for $n \ge 2k \ge 0$ and $0 \le d \le k$, $f : \Omega_k(V) \to \R$ has *degree at most~$d$* if $f \in \im_{\R}(C^n_{kd}) = \spn_{\R}\{[A] : A \in \Omega_d(V)\} = V_0^{nk} \oplus \cdots \oplus V_d^{nk}$, where $[A]$ is the indicator of the $d$-subspace star $S_A = \{Y \in \Omega_k(V) : A \le Y\}$. Thus $m_q(n,k,d) \le |S_A| = \qbin{n-d}{k-d}$. Prior work proved equality for $d = 1$ (Blokhuis, De Boeck, and D'haeseleer~\cite[Lemma~4.1]{BDBD2019}), when $\gcd_{0 \le i \le d} \qbin{n-i}{k-i} = \qbin{n-d}{k-d}$ via signed integral $d$-designs~\cite[Theorem~4.7 and Lemma~4.11]{KMW2025}, and for fixed $q, d$ with $k, n-k$ sufficiently large via hypercontractivity and density Hales--Jewett~\cite[Theorem~1.8 and Section~7]{FI2026}. We settle the conjecture in full generality via a sharp $\ell_1/\ell_\infty$ inequality.

**Theorem.** 
Let $q \ge 2$ be a prime power, let $n \ge 2k \ge 0$ and $0 \le d \le k$ be integers, and set $M = \qbin{n-d}{k-d}$.

- Every nonnegative function $f \in \im_{\R}(C^n_{kd})$ satisfies
\begin{equation}
\sum_{Y \in \Omega_k(V)} f(Y) \ge \qbin{n-d}{k-d} \max_{X \in \Omega_k(V)} f(X).
\end{equation}

- Every nonempty family $S \subseteq \Omega_k(V)$ with $\one_S \in \im_{\R}(C^n_{kd})$ satisfies $|S| \ge M$, with equality for every $d$-subspace star $S_A$ ($A \in \Omega_d(V)$); hence $m_q(n,k,d) = \qbin{n-d}{k-d}$.

- If $1 \le d \le k$ and a nonempty family $S \subseteq \Omega_k(V)$ with $\one_S \in \im_{\R}(C^n_{kd})$ attains $|S| = M$, then $\dim(X \cap Y) \ge d$ for all $X, Y \in S$.

Combining Theorem~(thm:main)(3) with the Complete Intersection Theorem for Vector Spaces of Frankl and Wilson~\cite{FW1986} and Tanaka~\cite[Theorem~1]{Tanaka2006} classifies every minimizing family.

**Corollary.** 
Under the hypotheses of Theorem~(thm:main), a nonempty family $S \subseteq \Omega_k(V)$ with $\one_S \in \im_{\R}(C^n_{kd})$ has size $\qbin{n-d}{k-d}$ if and only if: $d=0$ and $S = \Omega_k(V)$; $d=k$ and $S = \{X\}$ for some $X \in \Omega_k(V)$; or $1 \le d < k$ and either $S = \{Y \in \Omega_k(V) : A \le Y\}$ for some $A \in \Omega_d(V)$, or $n = 2k$ and $S = \{Y \in \Omega_k(V) : Y \le B\}$ for some $B \in \Omega_{2k-d}(V)$.

The mechanism behind Theorem~(thm:main) is a nonnegative dual counterpart to the signed integral $d$-designs of~\cite{KMW2025}. For a fixed $X \in \Omega_k(V)$, we seek a nonnegative $\Stab_{\mathrm{GL}(n,q)}(X)$-invariant weight function $h_X = \one_{\{X\}} + g_X$ on $\Omega_k(V)$ supported on $\{X\} \cup \{Y : \dim(X \cap Y) < d\}$ such that $\langle h_X, [A] \rangle = 1$ for every $A \in \Omega_d(V)$---a fractional $q$-Steiner system $S_q(d,k,n)$ pinned at $X$. Since the uniform vector $M^{-1}\one_{\Omega_k(V)}$ also has inner product $1$ with every $[A]$, linearity on $\im_{\R}(C^n_{kd})$ immediately yields $M^{-1}\sum_Y f(Y) = \langle h_X, f \rangle = f(X) + \langle g_X, f \rangle \ge f(X)$. In the Bose--Mesner algebra of $J_q(n,k)$~\cite{Delsarte1976}, the matrix $H = I + \sum_{s=0}^{d-1} w_s A_{k-s}$ satisfies $(H - M^{-1}J)|_{V_0^{nk} \oplus \cdots \oplus V_d^{nk}} = 0$: whereas Frankl and Wilson's Erd\H{o}s--Ko--Rado bound exploits spectral nonnegativity on $V_{d+1}^{nk} \oplus \cdots \oplus V_k^{nk}$, Theorem~(thm:main) exploits entrywise positivity $w_s > 0$ on the $d$ tail distances. By $\Stab_{\mathrm{GL}(n,q)}(X)$-invariance, the condition $(C^n_{kd})^\top h_X = \one_{\Omega_d(V)}$ reduces to a $d \times d$ upper-triangular linear system $\sum_{s=r}^{d-1} C_{r,s} w_s = 1$. Rather than inverting this system explicitly, we show $w_r > 0$ by backward induction using a single Gaussian absorption identity between adjacent rows.

## Intersection Counts and Triangular Positivity

Standard subspace counting in $\F_q^n$ gives $|\Omega_b(W)| = \qbin{a}{b}$ for any $a$-dimensional $\F_q$-space $W$ and $0 \le b \le a$, and more generally $|\{I \in \Omega_b(W) : U_0 \le I\}| = \qbin{a-r}{b-r}$ for any $r$-subspace $U_0 \le W$ (via a complement of $U_0$ in $W$). In particular, every $d$-subspace star satisfies $|S_A| = \qbin{n-d}{k-d} = M$. We first evaluate the intersection-slice counts entering the stabilizer-invariant system.

**Lemma.** 
Assume $n \ge 2k$ and $1 \le d < k$, and set $m = k - d \ge 1$. Fix $X \in \Omega_k(V)$ and $A \in \Omega_d(V)$ with $r = \dim(A \cap X) < d$. For every integer $s$ with $r \le s \le d-1$, the number of subspaces $Y \in \Omega_k(V)$ satisfying $A \le Y$ and $\dim(X \cap Y) = s$ depends only on $(r,s)$ and equals
\begin{equation}
C_{r,s} = q^{(k-s)(m-s+r)} \qbin{k-r}{s-r} \qbin{n-k-d+r}{m-s+r}.
\end{equation}
In particular, $C_{r,s} = 0$ whenever $s - r > m$, and $C_{r,r} = q^{(k-r)m}\qbin{n-k-d+r}{m} > 0$ for every $0 \le r \le d-1$.

**Proof.** 
Put $j = s - r \ge 0$. For any $Y \in \Omega_k(V)$ with $A \le Y$ and $\dim(X \cap Y) = s$, the intersection $I = X \cap Y$ belongs to $\Omega_s(X)$ and contains $A \cap X$, so there are $\qbin{k-r}{s-r}$ choices for $I$. Fix such an $I$, and set $U = A + I$ and $E = A + X$. Because $I \le X$, we have $A \cap I = A \cap X$, whence $\dim U = d + s - r = d + j$ and $\dim E = d + k - r$. Moreover, $U \cap X = I$: clearly $I \le U \cap X$, and any $a + x_I \in X$ with $a \in A$ and $x_I \in I \le X$ satisfies $a \in A \cap X \le I$. It follows that for every $Y \in \Omega_k(V)$,
\[
A \le Y \text{ and } X \cap Y = I \iff E \cap Y = U.
\]
Indeed, if $A \le Y$ and $X \cap Y = I$, then $U = A + I \le E \cap Y$, and any $y = a + x \in E \cap Y$ ($a \in A$, $x \in X$) satisfies $x = y - a \in X \cap Y = I$, so $y \in U$; conversely, if $E \cap Y = U$, then $A \le U \le Y$ and $X \cap Y = X \cap (E \cap Y) = X \cap U = I$.

If $j > m$, then $\dim U = d + j > k$, so no $Y \in \Omega_k(V)$ satisfies $E \cap Y = U$, matching $C_{r,s} = 0$ in~(eq:Crs). Assume now that $0 \le j \le m$. Then $\dim E - \dim U = k - s$, $k - \dim U = m - j$, and $n - \dim E = n - k - d + r \ge m \ge m - j$ (using $n \ge 2k$). By Lemma~2.2(i) of Filmus and Ihringer~\cite{FI2026}, the number of $k$-subspaces $Y \in \Omega_k(V)$ with $E \cap Y = U$ is
\[
q^{(\dim E - \dim U)(k - \dim U)} \qbin{n - \dim E}{k - \dim U} = q^{(k-s)(m-j)} \qbin{n-k-d+r}{m-j}.
\]
Multiplying by the $\qbin{k-r}{s-r}$ choices for $I$ gives~(eq:Crs). Finally, when $s = r$ we have $j = 0$ and $n - k - d + r = m + (n - 2k + r) \ge m \ge 1$, so $C_{r,r} > 0$.

We now show that the upper-triangular system governed by $(C_{r,s})$ has a strictly positive solution. The key observation is that eliminating $w_{r+1}$ between rows $r$ and $r+1$ produces exclusively positive constant terms and nonnegative higher-index coefficients, because $(C_{r,s})$ satisfies both step-$1$ diagonal dominance ($C_{r,r+1} < C_{r+1,r+1}$) and $2 \times 2$ total positivity ($C_{r,s} C_{r+1,r+1} \le C_{r,r+1} C_{r+1,s}$).

**Lemma.** 
For every integer $q \ge 2$ and all integers $n \ge 2k$ and $1 \le d < k$, the upper-triangular linear system
\begin{equation}
\sum_{s=r}^{d-1} C_{r,s}\, w_s = 1 \qquad (0 \le r \le d-1)
\end{equation}
admits a unique solution $(w_0, \dots, w_{d-1}) \in \Q^d$, and $w_r > 0$ for every $0 \le r \le d-1$.

**Proof.** 
Set $m = k - d \ge 1$. Since $C_{r,r} > 0$ for every $0 \le r \le d-1$ by Lemma~(lem:counts), back-substitution uniquely determines $(w_0,\dots,w_{d-1}) \in \Q^d$, starting with $w_{d-1} = 1 / C_{d-1,d-1} > 0$. Fix an index $r \in \{0, \dots, d-2\}$ and assume inductively that $w_{r+1}, \dots, w_{d-1} > 0$. Put $N = n - k - d + r \ge m \ge 1$.

For all integers $1 \le b \le a$, peeling off the $i=1$ numerator factor and the $i=b$ denominator factor in the definition of $\qbin{a}{b}$ gives the Gaussian absorption identity
\begin{equation}
(q^b - 1)\qbin{a}{b} = (q^a - 1)\qbin{a-1}{b-1}.
\end{equation}
For any $s = r + j \le d - 1$ with $1 \le j \le m$, we have $1 \le j \le m < k - r$ and $1 \le m - j + 1 \le m \le N < N + 1$. Applying~(eq:absorb) to $(a,b) = (k-r, j)$ and to $(a,b) = (N+1, m-j+1)$ yields
\begin{align*}
\MoveEqLeft (q^j - 1)(q^{N+1} - 1)\, C_{r,s} \\
&= q^{(k-s)(m-j)} \bigl((q^j - 1)\qbin{k-r}{j}\bigr)
   \bigl((q^{N+1} - 1)\qbin{N}{m-j}\bigr) \\
&= q^{(k-s)(m-j)} \bigl((q^{k-r} - 1)\qbin{k-r-1}{j-1}\bigr)
   \bigl((q^{m-j+1} - 1)\qbin{N+1}{m-j+1}\bigr) \\
&= q^{-(k-s)} (q^{k-r} - 1)(q^{m-j+1} - 1)\, C_{r+1,s},
\end{align*}
and therefore the division-free adjacent-row identity
\begin{equation}
q^{k-s}(q^j - 1)(q^{N+1} - 1)\, C_{r,s} = (q^{k-r} - 1)(q^{m-j+1} - 1)\, C_{r+1,s}
\end{equation}
for all $s = r + j \le d - 1$ with $1 \le j \le m$.

Setting $j = 1$ ($s = r + 1$) in~(eq:adj) gives
\begin{equation}
q^{k-r-1}(q - 1)(q^{N+1} - 1)\, C_{r,r+1} = (q^{k-r} - 1)(q^m - 1)\, C_{r+1,r+1}.
\end{equation}
Because $q \ge 2$ and $N + 1 = m + (n - 2k + r + 1) \ge m + 1$, we have $q^m - 1 \ge 1$, $q^{k-r} > q^{k-r-1}$, and $q - 1 \ge 1$, whence
\begin{align*}
(q^{k-r} - 1)(q^m - 1)
&= q^{k-r+m} - q^{k-r} - (q^m - 1) \\
&< q^{k-r+m} - q^{k-r-1}
 = q^{k-r-1}(q^{m+1} - 1) \\
&\le q^{k-r-1}(q - 1)(q^{N+1} - 1).
\end{align*}
Since $C_{r+1,r+1} > 0$, identity~(eq:step1) forces $C_{r,r+1} < C_{r+1,r+1}$.

Next, let $s = r + j \le d - 1$ with $j \ge 2$. If $j > m$, then $C_{r,s} = 0$, so $C_{r,s} C_{r+1,r+1} \le C_{r,r+1} C_{r+1,s}$ holds immediately. If $2 \le j \le m$, multiply~(eq:adj) by $q^{j-1}(q - 1)(q^m - 1)\, C_{r+1,r+1}$, replace $(q^{k-r} - 1)(q^m - 1)\, C_{r+1,r+1}$ on the right-hand side via~(eq:step1), and cancel the positive common factor $q^{k-r-1}(q - 1)(q^{N+1} - 1)$ (noting $q^{j-1} q^{k-s} = q^{k-r-1}$) to obtain
\begin{equation}
(q^j - 1)(q^m - 1)\, C_{r,s}\, C_{r+1,r+1} = q^{j-1}(q - 1)(q^{m-j+1} - 1)\, C_{r,r+1}\, C_{r+1,s}.
\end{equation}
Because $q \ge 2$ and $2 \le j \le m$, we have $q^{j-1}(q - 1) = q^j - q^{j-1} < q^j - 1$ and $0 < q^{m-j+1} - 1 < q^m - 1$. Multiplying these two inequalities shows that the coefficient on the right of~(eq:tp2) is strictly smaller than that on the left, so $C_{r,s}\, C_{r+1,r+1} \le C_{r,r+1}\, C_{r+1,s}$.

Finally, taking $C_{r+1,r+1}$ times row~$r$ minus $C_{r,r+1}$ times row~$r+1$ in~(eq:tri) eliminates $w_{r+1}$ and yields
\[
C_{r,r}\, C_{r+1,r+1}\, w_r = (C_{r+1,r+1} - C_{r,r+1}) + \sum_{s=r+2}^{d-1} (C_{r,r+1}\, C_{r+1,s} - C_{r,s}\, C_{r+1,r+1})\, w_s.
\]
Here $C_{r+1,r+1} - C_{r,r+1} > 0$, and every term in the sum is nonnegative by the $2 \times 2$ inequality and the induction hypothesis. Since $C_{r,r} C_{r+1,r+1} > 0$, it follows that $w_r > 0$, completing the backward induction.

## Proof of Theorem~(thm:main
 and Corollary~\ref{cor:classification)}

**Proof (Proof of Theorem~(thm:main)).** 
We first settle the boundary degrees $d = 0$ and $d = k$. When $d = 0$, the unique $0$-subspace is $\{0\}$, so $\im_{\R}(C^n_{k0}) = \R\one_{\Omega_k(V)}$ and $M = \qbin{n}{k} = |\Omega_k(V)|$; every nonnegative $f = c\one_{\Omega_k(V)}$ ($c \ge 0$) satisfies $\sum_Y f(Y) = Mc = M \max_X f(X)$, and the only nonempty Boolean family is $S = \Omega_k(V)$, proving~(1) and~(2). When $d = k$, we have $M = \qbin{n-k}{0} = 1$; every nonnegative $f$ satisfies $\sum_Y f(Y) \ge \max_X f(X)$, any singleton $\{X\}$ has indicator $[X] \in \im_{\R}(C^n_{kk})$ and size $1 = M$, and when $k \ge 1$ any family of size $1$ satisfies $\dim(X \cap X) = k = d$, establishing~(1)--(3).

Assume henceforth that $1 \le d < k$, and let $(w_0,\dots,w_{d-1}) \in \Q_{>0}^d$ be the strictly positive solution from Lemma~(lem:positivity). For any fixed $X \in \Omega_k(V)$, define $g_X, h_X : \Omega_k(V) \to \R_{\ge 0}$ by
\[
g_X(Y) =
\begin{cases}
w_{\dim(X \cap Y)} & \text{if } \dim(X \cap Y) < d, \\
0 & \text{if } \dim(X \cap Y) \ge d,
\end{cases}
\qquad
h_X = \one_{\{X\}} + g_X.
\]
With respect to the standard inner product $\langle u, v \rangle = \sum_{Y \in \Omega_k(V)} u(Y)v(Y)$, we verify that $\langle h_X, [A] \rangle = 1$ for every $A \in \Omega_d(V)$. If $A \le X$, then $\one_{\{X\}}(X)[A](X) = 1$, while every $Y \in \Omega_k(V)$ with $A \le Y$ satisfies $A \le X \cap Y$ and hence $\dim(X \cap Y) \ge d$ and $g_X(Y) = 0$; thus $\langle h_X, [A] \rangle = 1$. If $A \not\le X$, then $r = \dim(A \cap X) \in \{0,\dots,d-1\}$ and $\langle \one_{\{X\}}, [A] \rangle = 0$; partitioning $\{Y \in \Omega_k(V) : A \le Y,\ \dim(X \cap Y) < d\}$ by $s = \dim(X \cap Y) \in \{r,\dots,d-1\}$ and applying Lemma~(lem:counts) together with~(eq:tri) gives
\[
\langle h_X, [A] \rangle = \sum_{s=r}^{d-1} C_{r,s}\, w_s = 1.
\]

On the other hand, $\langle M^{-1}\one_{\Omega_k(V)}, [A] \rangle = |S_A|/M = 1$ for every $A \in \Omega_d(V)$. Since $\{[A] : A \in \Omega_d(V)\}$ spans $\im_{\R}(C^n_{kd})$, linearity yields, for every $f \in \im_{\R}(C^n_{kd})$ and every $X \in \Omega_k(V)$,
\begin{equation}
\frac{1}{M}\sum_{Y \in \Omega_k(V)} f(Y)
= \langle h_X, f \rangle
= f(X) + \sum_{\substack{Y \in \Omega_k(V) \\ \dim(X \cap Y) < d}} w_{\dim(X \cap Y)}\, f(Y).
\end{equation}
If $f \ge 0$, every summand on the right-hand side of~(eq:dual-id) is nonnegative, so $\sum_Y f(Y) \ge M f(X)$ for all $X \in \Omega_k(V)$; choosing $X$ maximizing $f(X)$ proves~(1). Applying~(1) to $f = \one_S$ for a nonempty family $S \subseteq \Omega_k(V)$ of degree at most $d$ gives $|S| \ge M$, while each star $S_A$ ($A \in \Omega_d(V)$) has indicator $[A] \in \im_{\R}(C^n_{kd})$ and size $M$, proving~(2). Finally, if $f = \one_S \in \im_{\R}(C^n_{kd})$ is nonempty with $|S| = M$, then for every $X \in S$ equation~(eq:dual-id) reduces to
\[
1 = 1 + \sum_{\substack{Y \in S \\ \dim(X \cap Y) < d}} w_{\dim(X \cap Y)}.
\]
Because $w_s > 0$ strictly for every $0 \le s \le d-1$ by Lemma~(lem:positivity), the index set of the sum must be empty; hence $\dim(X \cap Y) \ge d$ for all $X, Y \in S$, proving~(3).

**Proof (Proof of Corollary~(cor:classification)).** 
The cases $d = 0$ and $d = k$ were verified in the proof of Theorem~(thm:main). For $1 \le d < k$, both stated families have size $\qbin{n-d}{k-d}$ (since $\qbin{2k-d}{k} = \qbin{2k-d}{k-d}$) and degree at most $d$~\cite[Section~2.2, eq.~(2)]{FI2026}. Conversely, any nonempty family $S \subseteq \Omega_k(V)$ of degree at most $d$ and size $\qbin{n-d}{k-d}$ is $d$-intersecting by Theorem~(thm:main)(3), so by the Complete Intersection Theorem for Vector Spaces of Frankl and Wilson~\cite{FW1986} and Tanaka~\cite[Theorem~1]{Tanaka2006}, $S$ must be of one of the two stated forms.

**Remark.** 
By orthogonal-complement duality $m_q(n,k,d) = m_q(n,n-k,d)$~\cite[Remark~4.5]{KMW2025}, Theorem~(thm:main)(2) yields $m_q(n,k,d) = \qbin{n-d}{\min(k,n-k)-d}$ for all $0 \le k \le n$ and $0 \le d \le \min(k,n-k)$. Moreover, the hypothesis $q \ge 2$ is essential and $w_r(q)$ admits no single product formula in Gaussian binomials: at $(n,k,d) = (6,3,2)$, solving~(eq:tri) gives $w_1(q) = \frac{1}{q^2(q+1)}$ and
\[
w_0(q) = \frac{q^3 - q - 1}{q^5(q+1)},
\]
whose numerator is irreducible over $\Q$ with unique real root $\approx 1.3247 \in (1,2)$. Thus $w_0(1) = -1/2 < 0$, matching the set-system counterexample $m_1(6,3,2) = 2 < \binom{4}{1}$ in~\cite[Remark~4.12]{KMW2025}.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25106897>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000220`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1>).

## References

- **[BDBD2019]** A.~Blokhuis, M.~De~Boeck, and J.~D'haeseleer,
*Cameron--Liebler sets of $k$-spaces in $\mathrm{PG*(n,q)$},
Des.\ Codes Cryptogr.\ **87** (2019), no.~8, 1839--1856.

- **[Delsarte1976]** P.~Delsarte,
*Association schemes and $t$-designs in regular semilattices*,
J.~Combin.\ Theory Ser.~A **20** (1976), no.~2, 230--243.

- **[FI2026]** Y.~Filmus and F.~Ihringer,
*The structure of low degree Boolean functions on Grassmann graphs*,
`arXiv:2612.11396`, 2026.

- **[FW1986]** P.~Frankl and R.~M.~Wilson,
*The Erd\H{o*s--Ko--Rado theorem for vector spaces},
J.~Combin.\ Theory Ser.~A **43** (1986), no.~2, 228--236.

- **[KMW2025]** M.~Kiermaier, J.~Mannaert, and A.~Wassermann,
*The degree of functions in the Johnson and $q$-Johnson schemes*,
J.~Combin.\ Theory Ser.~A **212** (2025), 105979.

- **[Tanaka2006]** H.~Tanaka,
*Classification of subsets with minimal width and dual width in Grassmann, bilinear forms and dual polar graphs*,
J.~Combin.\ Theory Ser.~A **113** (2006), no.~5, 903--910.
