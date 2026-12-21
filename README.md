# Relative Tate–Shafarevich Groups in Prime-Degree Cyclic Extensions

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。结论严格区分条件边界：在固定局部规格下，有限层不变 $`\ell`$-挠维数 $`Z`$（及 $`\ell = 2`$ 时的全二挠维数 $`Z_{\mathrm{full}}`$）**无条件**成立；完整群不变 $`\ell`$-主部赋值 $`U`$、范数同源余核维数 $`D`$ 及完整相对阶比对数 $`Y`$ 依赖数域阿贝尔簇 Tate–Shafarevich 群有限性假设（`P2`，Theorem 1.1）；对移动局部分裂/惰性条件（$`b \le c_0\sqrt{T\log X}`$）的强化结论额外依赖 Dedekind zeta 广义 Riemann 猜想的短区间光滑素理想推论（`R`，Corollary A.1，固定数据 $`\mathcal{P} = \varnothing`$ 时仅用经典 Chebotarev 定理，无需 `R`）。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). Hypothesis boundaries are separated explicitly: for fixed local data, the finite-level invariant $`\ell`$-torsion dimension $`Z`$ (and full $`2`$-torsion dimension $`Z_{\mathrm{full}}`$ when $`\ell = 2`$) is **unconditional**; the invariant valuation $`U`$, norm-isogeny cokernel dimension $`D`$, and complete relative order logarithm $`Y`$ assume finiteness of Tate–Shafarevich groups over number fields (`P2`, Theorem 1.1); moving local splitting specifications ($`b \le c_0\sqrt{T\log X}`$) additionally assume `R`, Corollary A.1 (for empty moving data $`\mathcal{P} = \varnothing`$, classical Chebotarev suffices without `R`).*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（20 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

**共同适用范围 / Common Scope：** 固定数域 $`K`$、素数 $`\ell`$、$`m \ge 1`$ 个非零阿贝尔簇 $`A_1, \ldots, A_m/K`$，以及在包含无穷位、坏约化位与 $`\ell`$-进位的固定有限集 $`S`$ 上的一组全局可实现的局部数据（允许为空）。对充分大的 $`X`$，按绝对判别式 $`|D_L| \le X`$ 对每个循环 $`\ell`$ 次扩张 $`L/K`$ 计一次（赋予均匀概率），记 $`L_0 = \log X`$、$`T = \log\log X`$、$`x = X^{1/(\ell - 1)}`$、$`G = \mathrm{Gal}(L/K)`$、$`C = A^t`$、$`R_L = \mathrm{Res}_{L/K} A_L`$、$`B_L = \ker(N: R_L \to A)`$ 与 $`\phi: A \times B_L \to R_L`$，$`(a, b) \mapsto \mathrm{diag}(a) + b`$。在各坐标上定义

```math
\begin{aligned}
r &= \frac{\mathrm{rk}\,A(L) - \mathrm{rk}\,A(K)}{\ell - 1}, &
Z &= \dim_{\mathbb{F}_\ell}\bigl(\mathrm{Sha}(C/L)[\ell]^G\bigr), \\
U &= v_\ell \#\bigl(\mathrm{Sha}(C/L)^G\bigr), &
D &= \dim_{\mathbb{F}_\ell}\mathrm{coker}\,\mathrm{Sha}(\phi/K), \\
Y &= \log_\ell \frac{\#\mathrm{Sha}(A/L)}{\#\mathrm{Sha}(A/K)\,\#\mathrm{Sha}(B_L/K)},
\end{aligned}
```

以及固定扭点域 $`M = K(\mu_\ell, A_1^t[\ell], \ldots, A_m^t[\ell])`$、$`\Gamma = \mathrm{Gal}(M/K)`$、$`\Gamma_1 = \mathrm{Gal}(M/K(\mu_\ell))`$、列向量 $`b_\gamma = (\dim_{\mathbb{F}_\ell}\ker(\gamma - 1 \mid A_i^t[\ell]))_{i=1}^m`$、列矩阵 $`B = (b_c)_{c \in \mathcal{C}}`$（$`\mathcal{C}`$ 为包含于 $`\Gamma_1`$ 的 $`\Gamma`$-共轭类全体）、$`d_* = \mathrm{rank}_{\mathbb{R}} B`$ 与 $`\Delta = \sum_{v \notin S,\ v\text{ ram}} b_{\mathrm{Frob}_v}`$。

* **Theorem 1（固定局部数据下的逐域比较、对数矩母函数与联合大/中偏差 / Fixed local data）**：对任一可用统计量 $`W`$（$`Z`$ 以及 $`\ell = 2`$ 时的全二挠 $`Z_{\mathrm{full}}`$ 无条件；$`U, D, Y`$ 在 `P2` 下）与秩修正统计量 $`W^+ = W + r`$：
  1. 逐域一致成立 $`W = \Delta - r + O(1)`$；在 `P2` 下完整相对阶比为 $`\ell`$ 的整数次幂且精确满足

     ```math
     Y = \Delta_{\mathrm{all}} - r + \mathrm{rk}\,A(K) - h_A - h_C,
     ```

     其中 $`h_A = \log_\ell[A(K) : N A(L)]`$、$`h_C = \log_\ell[C(K) : N C(L)]`$；若 $`\mathrm{Sel}_\ell(A/K) = \mathrm{Sel}_\ell(C/K) = 0`$，则全部可用统计量严格等于 $`\Delta_{\mathrm{all}} - r`$。
  2. 对任意固定紧集中的 $`t \in \mathbb{R}^m`$ 一致有（记 $`a = (\ell - 1)/|\Gamma|`$，$`\Lambda(t) = a \sum_{\gamma \in \Gamma_1} (e^{t \cdot b_\gamma} - 1)`$）：

     ```math
     \log \mathbb{E} e^{t \cdot W^+} = T\Lambda(t) + O(1), \qquad
     \log \mathbb{E} e^{t \cdot W} = T\Lambda(t) + O(T / \log T).
     ```

  3. 对 $`V = W`$ 或 $`V = W^+`$，$`V/T`$ 以速度 $`T`$ 满足好速率函数 $`I(z)`$（Poisson 相对熵下确界）的联合大偏差原理；对任意 $`h = h(X) \to \infty`$ 且 $`h = o(\sqrt{T})`$，$`(V - T\mu)/(h\sqrt{T})`$ 以速度 $`h^2`$ 满足好速率函数 $`J(z) = \frac{1}{2} z^\top \Sigma^+ z`$（像空间外为 $`+\infty`$）的联合中偏差原理。

* **Theorem 2（移动局部分裂规格与固定宽度局部窗口概率 / Prescribed splitting and fixed-width windows）**：固定 $`A_0 > 0`$，取 $`C_0 = 16(1 + \log\ell)`$ 与 $`c_0 = (32\sqrt{(\ell - 1) C_0 (1 + \log\ell)})^{-1}`$。在 $`S`$ 外任取 $`b \le c_0 \sqrt{T\log X}`$ 个范数 $`\le X^{A_0}`$ 的互异素理想构成 $`\mathcal{P}`$，逐一指定不分歧且完全分裂或惰性（记 $`j`$ 个惰性），并在移动情形下假设 `R`, Corollary A.1（$`\mathcal{P} = \varnothing`$ 时无需 `R`）。保留真实截断和 $`\lambda_c = (\ell - 1) \sum_{Nv \le x,\ v \notin S \cup \mathcal{P},\ \mathrm{Frob}_v \in c} (Nv)^{-1}`$ 与 $`K_{\mathcal{P}}(t) = \sum_c \lambda_c(e^{t \cdot b_c} - 1)`$：
  1. 配置事件 $`\mathcal{A}_{\mathcal{P}}`$ 对充分大 $`X`$ 一致非空，且所占比例满足

     ```math
     \mathbb{P}(\mathcal{A}_{\mathcal{P}}) \asymp \ell^{-b}(\ell - 1)^j \prod_{\substack{v \in \mathcal{P} \\ Nv \equiv 1 \bmod \ell}} \left(1 + \frac{\ell - 1}{Nv}\right)^{-1}.
     ```

  2. 对任意固定紧集中的 $`t \in \mathbb{R}^m`$、固定 $`D_0 > 0`$、任意 $`y \in \mathrm{im}\,B`$ 满足 $`\|y - \nabla K_{\mathcal{P}}(t)\| \le D_0\sqrt{T}`$ 及任意充分大的**固定**半径 $`R_0`$（对 $`\mathbb{R}^m`$ 上任意固定范数一致，不宣称半径为零或未修正 $`W`$ 的窗口，亦不宣称比值趋于 $`1`$）：

     ```math
     \log \mathbb{E}_{\mathcal{P}} e^{t \cdot W^+} = K_{\mathcal{P}}(t) + O(1), \qquad
     \mathbb{P}_{\mathcal{P}}\bigl(\|W^+ - y\| \le R_0\bigr) \asymp T^{-d_*/2} \exp\bigl(K_{\mathcal{P}}(t) - t \cdot y\bigr),
     ```

     单坐标上对 $`y = K'_{\mathcal{P}}(t)`$ 与 $`\sigma = \pm 1`$（$`\sigma t \ge 0`$，$`t = 0`$ 双侧皆可）有含端点的精确单边尾界

     ```math
     \mathbb{P}_{\mathcal{P}}\bigl(\sigma(W^+ - y) \ge 0\bigr) \asymp \frac{\exp(K_{\mathcal{P}}(t) - ty)}{1 + |t|\sqrt{T}}.
     ```

  3. $`W^+`$ 在全部移动范围 $`b \le c_0\sqrt{T\log X}`$ 保持双速偏差；对未修正 $`W`$，$`O(T/\log T)`$ 对数矩界在 $`b = O(T)`$ 保持，大偏差在 $`b = o(T\log T)`$ 保持，中偏差在 $`b = o(h\sqrt{T}\log T)`$ 保持。

* **Corollaries 1–3（量化挠子下界、实二次基准例与 Burnside 轨道混合矩）**：
  - **Corollary 1**：对任意 $`0 < q < \mu_i`$，$`\mathbb{P}(Z_i < qT) = (\log X)^{-I_i(q) + o(1)}`$（$`I_i(q) > 0`$），在该例外集外存在至少 $`(\log X)^{q\log\ell} - 1`$ 个非平凡、局部可解、$`G`$-不变的周期 $`\ell`$ 的 $`A_i^t`$-挠子。
  - **Corollary 2**：取 $`K = \mathbb{Q}`$、$`\ell = 2`$、$`E: y^2 = x^3 - x`$ 与 $`2`$ 全分裂的实二次域，在 $`b`$ 个移动素数 $`X < p < X^2`$ 上条件化（密度 $`\asymp 2^{-b}`$），对 $`W = Z_{\mathrm{full}}`$（无 `P2`）或 $`W = Y`$（含 `P2`）及固定 $`q > 1`$，有 $`\mathbb{P}_{\mathcal{P}}(W + \mathrm{rk}\,E(L) - \mathrm{rk}\,E(\mathbb{Q}) \ge 2q\lambda) \asymp_q \lambda^{-1/2}\exp(-\lambda(1 - q + q\log q))`$。
  - **Corollary 3**：令 $`Q_i = \ell^{W_i}`$、$`V_n = \prod_i (A_i^t[\ell])^{n_i}`$，轨道整指数 $`a_n = \frac{\ell - 1}{[K(\mu_\ell) : K]}(\#(\Gamma_1 \backslash V_n) - 1)`$ 精确刻画混合整数矩 $`M_n = \mathbb{E}\prod_i Q_i^{n_i} = (\log X)^{a_n + O_n(1/\log T)}`$ 与秩修正矩 $`\mathbb{E}\prod_i (\ell^{r_i} Q_i)^{n_i} \asymp_n (\log X)^{a_n}`$；对 $`W = Z`$（无 `P2`）与 $`n \ne 0`$，全部有序元组中至少含一个平凡项的比例满足 $`(M_n - M_n^\circ)/M_n = (\log X)^{-d_n + O_n(1/\log T)}`$，其中 $`d_n = a_n - \max_{i: n_i > 0} a_{n - e_i} \ge 1`$（在 `R` 下对 $`b = O(T)`$ 保持）。

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**212** 个 Lean 源文件（**17,300** 总行；**210** 个证明模块含 `Conventions.lean`、**384** 个显式定义/结构、**900** 份具名证明依赖清单、**2,927** 条独立声明与 **1,804** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 2,927 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化从明示的算术与解析接口（`Descent.Laws`、`Isogeny.Laws`、`Family.Archive`、`Family.Evidence`、`Letters.Sourcing` 以及仅用于秩移除的 `Family.SmithInputs`）出发，在内核中**完整证明**了双交换图与乘 $`\ell`$ 余项核、余核字符群与限制像的显式加法同构、精确双范数缺陷公式 $`Y = \Delta_{\mathrm{all}} - r + r_0 - h_A - h_C`$、Idèle 泛函延拓与纤维计数、双侧 Euler 界、`R` Cor. A.1 平滑去壳、Rankin 光滑尾击败 $`2b\log\ell`$、配置密度、显式余项 Stirling 与主列取整（任意固定范数下的固定宽度窗口与过零双尾）、Smith 商模选择与可变阶 Hölder 秩移除、显式 Moore–Penrose 四恒等式、熵与奇异协方差凸对偶、Gärtner–Ellis 双速偏差原理、Burnside 轨道混合矩及含零元组比例损失（详见论文第 10 节与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3
```

校验脚本自动检查全部 **217** 个文件的相对 SHA-256 清单、在临时空目录以 `--trust=0 -DwarningAsError=true` 编译全部 210 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 20 页 A4 论文与 212 个 Lean 4.24.0 源文件（17,300 行，900 条核验证明，2,927 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 20-page A4 preprint and 212 Lean 4.24.0 source files (17,300 lines, 900 audited proofs, 2,927 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
