# Relative Tate–Shafarevich groups in prime-degree cyclic extensions

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean verification](../lean/README.md)

This AI-collaborative preprint has not been peer reviewed. It separates the finite-level results from the two preprint hypotheses.

## Scope of both theorems

Fix a number field $`K`$, a prime $`\ell`$, $`m\ge1`$ nonzero abelian varieties $`A_i/K`$ and realizable local data on a fixed finite set $`S`$ containing the infinite, bad and $`\ell`$-adic places. Count cyclic degree-$`\ell`$ extensions once by absolute discriminant at most $`X`$, for all sufficiently large $`X`$. Put $`T=\log\log X`$. Use $`Z`$ unconditionally for fixed data and assume P2 for $`U,D,Y`$. For moving data assume R, Corollary A.1. Prescribe complete splitting or inertness without ramification at $`b\le c_0\sqrt{T\log X}`$ distinct primes outside $`S`$ of norm at most $`X^{A_0}`$, with $`A_0>0`$ fixed. Take $`t`$ in a fixed compact subset of $`\mathbb R^m`$, $`D_0>0`$ fixed, $`y\in\mathrm{im}\,B`$ with $`\|y-\nabla K_{\mathcal P}(t)\|\le D_0\sqrt T`$, and a sufficiently large fixed radius $`R_0`$. We claim no radius-zero or uncorrected $`W`$ window.

All primes are primes of the base field unless indicated. All logarithms are natural apart from the specified base. Local data may be empty. We equip the fields meeting the fixed conditions with uniform probability and condition further on the moving pattern. Write $`G=\mathrm{Gal}(L/K)`$, $`C=A^t`$ and $`B_L=\ker(N:\mathrm{Res}_{L/K} A_L\to A)`$. The map $`\phi`$ adds the diagonal copy of $`A`$ and $`B_L`$ in the Weil restriction. Coordinatewise the quantities are

```math
\begin{aligned}
r&=(\mathrm{rk}\,A(L)-\mathrm{rk}\,A(K))/(\ell-1),\\
Z&=\dim_{\mathbb F_\ell}(\mathrm{Sha}(C/L)[\ell]^G),\\
U&=v_\ell\#(\mathrm{Sha}(C/L)^G),\\
D&=\dim_{\mathbb F_\ell}\mathrm{coker}\,\mathrm{Sha}(\phi/K),\\
Y&=\log_\ell\frac{\#\mathrm{Sha}(A/L)}
 {\#\mathrm{Sha}(A/K)\,\#\mathrm{Sha}(B_L/K)}.
\end{aligned}
```

Choose any allowed statistic $`W`$ in each coordinate. At $`\ell=2`$ one may also take the dimension of the entire two-torsion of $`\mathrm{Sha}(C/L)`$. The norm indices $`h_A=\log_\ell[A(K):NA(L)]`$ and $`h_C`$ are bounded. With $`\Delta_{\mathrm{all}}`$ the sum of the dimensions of the local restriction kernels for $`C`$, we obtain under P2

```math
Y=\Delta_{\mathrm{all}}-r+\mathrm{rk}\,A(K)-h_A-h_C.
```

The ratio uses all prime factors. Its logarithm can be negative.

## Moving patterns and probabilities

Let $`M=K(\mu_\ell,A_1^t[\ell],\ldots,A_m^t[\ell])`$, $`\Gamma=\mathrm{Gal}(M/K)`$ and $`\Gamma_1=\mathrm{Gal}(M/K(\mu_\ell))`$. For each conjugacy class $`c`$ of $`\Gamma`$ contained in $`\Gamma_1`$, the column $`b_c`$ of $`B`$ lists fixed-space dimensions on the dual torsion modules. Put $`d_*=\mathrm{rank}_{\mathbb R}B`$, $`W^+=W+r`$, and let $`j`$ count inert prescriptions among the $`b`$ primes in $`\mathcal P`$.

```math
\begin{aligned}
C_0&=16(1+\log\ell),\qquad c_0=(32\sqrt{(\ell-1)C_0(1+\log\ell)})^{-1},\\
\lambda_c&=(\ell-1)\sum_{\substack{Nv\le X^{1/(\ell-1)},\,v\notin S\cup\mathcal P\\ \mathrm{Frob}_v\in c}}(Nv)^{-1},\\
K_{\mathcal P}(t)&=\sum_c\lambda_c(e^{t\cdot b_c}-1).
\end{aligned}
```

Theorem 2 gives positive density on the stated scale and a conditional fixed-width estimate, in any fixed norm.

```math
\begin{aligned}
\mathbb P(\mathcal A_{\mathcal P})&\asymp
 \ell^{-b}(\ell-1)^j
 \prod_{\substack{v\in\mathcal P\\ Nv\equiv1\bmod\ell}}
 \left(1+\frac{\ell-1}{Nv}\right)^{-1},\\
\mathbb P_{\mathcal P}(\|W^+-y\|\le R_0)&\asymp
 T^{-d_*/2}\exp(K_{\mathcal P}(t)-t\cdot y).
\end{aligned}
```

The constants may depend on the fixed data, compact set, norm and fixed radii. They are uniform in the permitted primes and pattern. In one coordinate take $`y=K'_{\mathcal P}(t)`$ and $`\sigma=\pm1`$ with $`\sigma t\ge0`$. The inclusive tail has scale

```math
\mathbb P_{\mathcal P}(\sigma(W^+-y)\ge0)
 \asymp \frac{\exp(K_{\mathcal P}(t)-ty)}{1+|t|\sqrt T}.
```

Both directions apply at zero. Two-sided comparisons do not assert a limiting ratio of one. There is no central limit claim from a bounded log-moment error.

## Deviation scales and inputs

Theorem 1 gives the joint large-deviation rate by minimizing a sum of Poisson relative entropies, and the moderate-deviation rate by a quadratic form on the covariance image. Theorem 2 preserves both rates for $`W^+`$ throughout the moving range. For $`W`$ the log-moment error $`O(T/\log T)`$ holds for $`b=O(T)`$, the large-deviation statement for $`b=o(T\log T)`$, and the moderate-deviation statement for $`b=o(h\sqrt T\log T)`$ when $`h\to\infty`$, $`h=o(\sqrt T)`$. The rank input uses [Smith II, Theorem 2.6, Remark 2.8 and Example 3.9](https://arxiv.org/abs/2207.05143v2).

- [P2, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L165-L179) supplies finiteness over number fields.
- [R, Corollary A.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11501-L11522) supplies a smoothed prime estimate for growing fields. Fixed data use classical Chebotarev.

## Mixed moments and orbits

Put $`Q_i=\ell^{W_i}`$. For $`W=Z`$, this is the number of fixed classes of order dividing $`\ell`$, including zero. For $`W=Y`$, this is the complete order quotient under P2. For fixed nonnegative integer orders $`n=(n_i)`$, let $`V_n=\prod_i(A_i^t[\ell])^{n_i}`$ with the diagonal action. In the fixed family, Corollary 3 gives

```math
\begin{aligned}
a_n&=\frac{\ell-1}{[K(\mu_\ell):K]}
\left(\#(\Gamma_1\backslash V_n)-1\right),\\
M_n=\mathbb E\prod_i Q_i^{n_i}
&=(\log X)^{a_n+O_n(1/\log T)},\\
\mathbb E\prod_i(\ell^{r_i} Q_i)^{n_i}
&\asymp_n(\log X)^{a_n}.
\end{aligned}
```

For $`W=Z`$ and $`n\ne0`$, set $`M_n^\circ=\mathbb E\prod_i(Q_i-1)^{n_i}`$. Among all pairs consisting of a field and an ordered tuple, the fraction with at least one trivial entry is

```math
\frac{M_n-M_n^\circ}{M_n}=(\log X)^{-d_n+O_n(1/\log T)},\qquad
d_n=a_n-\max_{i:n_i>0}a_{n-e_i}\ge1.
```

Here $`e_i`$ is a unit vector. Repetitions are allowed. Both the unadjusted mixed-moment estimate and the fraction estimate persist under R for $`b=O(T)`$. For one elliptic curve with all two-torsion rational, $`\ell=2`$ gives $`a_n=4^n-1`$.

## Rebuild

In a clean directory containing only the source, with Tectonic 0.17.0 and the matching cached bundle, run

```sh
SOURCE_DATE_EPOCH=1797724800 tectonic -C --keep-logs main.tex
```

Bundle digest `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.
