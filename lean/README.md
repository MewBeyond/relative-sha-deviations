# Relative Tate–Shafarevich groups · verification guide

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Paper](../paper/main.pdf) · [Statement guide](Conventions.lean) · [Verification record](verify.log) · [Checksums](files.sha256)

This is a companion to an AI-collaborative preprint that has not been peer reviewed. Lean checks the deductions from specified arithmetic inputs. The application of those inputs to number fields and abelian varieties is in the paper.

## Scope of both theorems

Fix a number field $`K`$, a prime $`\ell`$, $`m\ge1`$ nonzero abelian varieties $`A_i/K`$ and realizable local data on a fixed finite set $`S`$ containing the infinite, bad and $`\ell`$-adic places. Count cyclic degree-$`\ell`$ extensions once by absolute discriminant at most $`X`$, for all sufficiently large $`X`$. Put $`T=\log\log X`$. Use $`Z`$ unconditionally for fixed data and assume P2 for $`U,D,Y`$. For moving data assume R, Corollary A.1. Prescribe complete splitting or inertness without ramification at $`b\le c_0\sqrt{T\log X}`$ distinct primes outside $`S`$ of norm at most $`X^{A_0}`$, with $`A_0>0`$ fixed. Take $`t`$ in a fixed compact subset of $`\mathbb R^m`$, $`D_0>0`$ fixed, $`y\in\mathrm{im}\,B`$ with $`\|y-\nabla K_{\mathcal P}(t)\|\le D_0\sqrt T`$, and a sufficiently large fixed radius $`R_0`$. We claim no radius-zero or uncorrected $`W`$ window.

The finite local conditions may be empty. All logarithms are natural unless the base is displayed. As in the paper, put

```math
C_0=16(1+\log\ell),\qquad
c_0=\frac{1}{32\sqrt{(\ell-1)C_0(1+\log\ell)}},\qquad
x=X^{1/(\ell-1)}.
```

## What the hypotheses encode

[Family](Relative/Family.lean) uses a type of field labels and finite sets of those labels. Each field occurs once. The index can encode both the cutoff and the entire local prescription. A proper filter describes passage to infinity, for example along all allowed indices with $`X`$ above a threshold. Bounds quantified after `∀ᶠ` are simultaneous over all parameters quantified inside it. Varying arithmetic data are supplied at each index, with constants fixed across indices.

- In [Frobenius](Relative/Frobenius.lean) the type `Γ` indexes the elements of $`\Gamma_1`$, the subgroup fixing the roots of unity. The full group has order $`[K(\mu_\ell):K]\,|\Gamma_1|`$. The type `κ` indexes conjugacy classes of the full group contained in that subgroup. Each column gives the fixed-space dimensions on $`A_i^t[\ell]`$. The identity contributes positively in every coordinate.
- [Reading](Relative/Reading.lean) tags the actual group quantity on each coordinate. `Z` uses the fixed classes of order dividing $`\ell`$. `fullTwo` allows all two-torsion in degree two. `U` uses base finiteness. `D` and `Y` use the finite groups and adjoint pairings of the norm isogeny. The application uses [P2, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L165-L179) for these finiteness inputs. With $`C=A^t`$ and $`B_L`$ the norm kernel, the full signed logarithm is

```math
Y=\log_\ell\frac{\#\mathrm{Sha}(A/L)}
 {\#\mathrm{Sha}(A/K)\,\#\mathrm{Sha}(B_L/K)}.
```

- [Descent.Laws](Relative/DescentData.lean) supplies Kummer data, the two Greenberg–Wiles identities before subtraction, inflation–restriction, the point quotient and the lattice Herbrand identity. [Dual.Square](Relative/DualSquare.lean) uses the ambient cohomology sequence and Shapiro maps. [Isogeny.Laws](Relative/PrimalData.lean) supplies the functorial pairings, local annihilators and Kummer maps on the other side. The real places remain in the exceptional set. [Sheet.Groups](Relative/Reading.lean) reads off the local dimensions place by place and bounds only fixed groups and exceptional places.
- [Evidence](Relative/Evidence.lean) combines a [prime table](Relative/PrimeTable.lean) of ordinary fixed-field estimates with the [archive](Relative/Archive.lean) of arithmetic data. These include the field-to-character correspondence, conductor cutoff, local marks and [idèle coordinates](Relative/Presentation.lean). The graph for a prescribed restriction is specified before deciding whether a global extension exists. [ClassFibre](Relative/ClassFibre.lean) derives solvability and the exact number of lifts on nonempty supports.
- [Sourcing](Relative/Sourcing.lean) separates fixed and moving primes. [Letters.fixed_source](Relative/ArithmeticScope.lean) identifies the empty case with the fixed-field prime estimate. The moving branch supplies the unit and class group sequence, Kummer pairing, local different bounds, residue-degree data and [R, Corollary A.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11501-L11522) at $`\eta=1`$. [Classes.R](Relative/Smoothed.lean) uses one smooth test and the degree-one prime sums for its dilates. Its finite summation set may extend to $`2x`$ even though the character alphabet ends at $`x`$. No sharp moving prime sum is supplied.
- [SmithInputs](Relative/SmithFamily.lean) adds the height representation of all twist characters, the finite list of quotient layers, their rank bounds and integer Selmer moments from [Smith II, Theorem 2.6, Remark 2.8 and Example 3.9](https://arxiv.org/abs/2207.05143v2). The quotient attaining a maximal product of invariant orders is selected in [Favored](Relative/Favored.lean). The total-rank bound is proved for $`1\le s\le c\log T`$ in [RankAtScale](Relative/RankAtScale.lean).

Neither a weighted field count nor a window probability is an input. The deep arithmetic hypotheses are ordinary parameters, confined to the branches that use them. The formal statements are abstract implications. They do not construct the actual Galois cohomology, prove P2 or R, or certify the arithmetic sources.

## What the proofs establish

The numerical valuation `v` takes the exponent of a prime in a finite order. A torsion group killed by that prime has order the prime raised to this exponent. For finite groups, complex multiplicative characters represent the usual dual into $`\mathbb Q/\mathbb Z`$ by the exponential identification. [ActualDual](Relative/ActualDual.lean) constructs the additive equivalence and evaluates it on a representative. With $`r=(\mathrm{rk}\,A(L)-\mathrm{rk}\,A(K))/(\ell-1)`$, [OrderRatio](Relative/OrderRatio.lean) proves

```math
Y=\Delta_{\mathrm{all}}-r+\mathrm{rk}\,A(K)
  -\log_\ell[A(K):NA(L)]-\log_\ell[C(K):NC(L)].
```

[Conventions](Conventions.lean) collects the main deductions in `Relative.Article`.

| Declaration | Conclusion |
| --- | --- |
| `arithmetic`, `complete_orders` | Uniform field comparison, exact equality when the two base Selmer groups vanish, signed power for the full order quotient |
| `scale`, `intensity` | Quantifiers on the cutoff and moving places, and the true prime sum after deletions |
| `fixed` | Compact log moments and the two deviation principles with and without the rank |
| `configuration` | Realization and the density including the reciprocal local product |
| `windows` | Uniform log moments and the two-sided fixed-width bound in any fixed norm |
| `adjusted`, `rank_removal` | Full moving range for the adjusted rates and the three separate restrictions for removing the rank |

In particular the coefficients $`\lambda_c`$ sum $`(\ell-1)/Nv`$ over the remaining allowed primes of class $`c`$ with $`Nv\le x`$. The center uses their actual values.

```math
\begin{aligned}
K_{\mathcal P}(t)&=\sum_c\lambda_c(e^{t\cdot b_c}-1),\qquad W^+=W+r,\\
\mathbb P_{\mathcal P}(\|W^+-y\|\le R_0)
&\asymp T^{-\mathrm{rank}(B)/2}\exp(K_{\mathcal P}(t)-t\cdot y).
\end{aligned}
```

[SetComparison](Relative/SetComparison.lean) compares all sets using closed neighborhoods with an arbitrarily small exponential remainder. [Marginals](Relative/Marginals.lean) proves inclusive one-coordinate tails with denominator $`1+|t|\sqrt T`$ at the derivative of the marginal cumulant. It includes both signs at zero. See [Torsors](Relative/Torsors.lean) for exact periods, [OrderMean](Relative/OrderMean.lean) for the unlogged quotient and [QuadraticTheorem](Relative/QuadraticTheorem.lean) for the rational two-torsion example. The identification of that example with real quadratic fields split at two is in the paper.

[Trial.Principle](Relative/Law.lean) uses compact rate sublevels, exponential upper bounds on closed sets and exponential lower bounds on open sets, with arbitrary strict slack. This avoids assigning a finite number to the logarithm of an impossible event. [PoissonRate](Relative/PoissonDual.lean) expresses the entropy minimum by a feasible witness in a closed sublevel. [NormalRate](Relative/ClassDeviation.lean) uses the covariance image and the [four Moore–Penrose identities](Relative/Penrose.lean). An empty sublevel at every finite threshold expresses infinite cost.

The large-deviation speed is $`T`$. For $`h\to\infty`$ with $`h=o(\sqrt T)`$, the moderate-deviation speed is $`h^2`$ and the centering is $`T\mu`$. For the unadjusted vector, the $`O(T/\log T)`$ log-moment error requires $`b=O(T)`$. The large- and moderate-deviation conclusions respectively require $`b=o(T\log T)`$ and $`b=o(h\sqrt T\log T)`$. No estimate here asserts a point mass, a limiting ratio of one or a central limit theorem.

## Integer moments and tuples containing a trivial class

Let $`n=(n_1,\ldots,n_m)`$ have nonnegative integer entries. Put $`V_n=\prod_i(A_i^t[\ell])^{n_i}`$. Count orbits of the diagonal action of the subgroup fixing the roots of unity. The zero tuple is included in the orbit count.

```math
a_n=\frac{\ell-1}{[K(\mu_\ell):K]}
\left(\#(\Gamma_1\backslash V_n)-1\right).
```

[Orbits](Relative/Orbits.lean) uses the action on each finite torsion set, the fixed-point cardinalities $`\ell^{b_{\gamma,i}}`$ and the divisibility of $`\ell-1`$ by the cyclotomic degree. Burnside's lemma in Mathlib gives the integer exponent. [OrbitMoments](Relative/OrbitMoments.lean) proves both mixed log-moment bounds for the fixed family. In coordinate $`i`$, $`Q_i=\ell^{W_i}`$ is the count including the zero class for $`Z_i`$, and the complete order quotient for $`Y_i`$ under P2.

For $`W=Z`$ and $`n\ne0`$, let $`M_n`$ be the mean of $`\prod_i Q_i^{n_i}`$, and let $`M_n^\circ`$ use $`Q_i-1`$ instead. [TrivialEntry](Relative/TrivialEntry.lean) gives

```math
\log\frac{M_n-M_n^\circ}{M_n}
=-d_n T+O(T/\log T),\qquad
d_n=a_n-\max_{i:n_i>0}a_{n-e_i}\ge1.
```

The fraction counts pairs of a field and an ordered tuple, with at least one trivial entry, among all such pairs. It is a ratio of totals. Repeated entries are allowed. The result uses no P2 and also holds for moving patterns with $`b=O(T)`$ under R. [TupleEstimates](Relative/TupleEstimates.lean) identifies the nonzero classes with the elements of exact period $`\ell`$.

## Independent verification

Use Lean 4.24.0 with prebuilt Mathlib v4.24.0 and its dependencies on `LEAN_PATH`. Exclude any previously compiled project modules. The driver accepts `-Lean` for the compiler and `-MathlibPath` for a search path. From this directory in PowerShell 7 or Windows PowerShell 5.1 run

```powershell
.\verify.ps1 -HashesOnly
.\verify.ps1 -Jobs 3
```

The first command checks the relative SHA-256 inventory of every other file. The second also compiles all 210 proof modules including `Conventions` with `--trust=0 -DwarningAsError=true`. It creates an empty build directory under the sibling `work` directory, checks its location before removal, and compares the transcript byte for byte. `-Jobs 1` serializes compilation. Independent modules may finish in any order. The log follows a fixed dependency order.

[Check.lean](Check.lean) prints 384 definitions and structures, checks 900 named theorem signatures and reports each theorem's foundations. The driver matches the names against a separate scan of the sources. [Kernel.lean](Kernel.lean) starts a fresh environment with only the library imports at trust level zero. It replays 2,927 distinct declarations. Among 1,804 theorem entries there are nine exact repeats, accepted only when universe parameters, type and proof agree. The union of the foundations used throughout is exactly `propext`, `Classical.choice` and `Quot.sound`.

For a deliberate source revision, `-Refresh` regenerates the transcript and inventory after a successful build. Use the default verification mode to audit a distributed copy. See the [notices](../THIRD_PARTY_NOTICES.md) for driver provenance.
