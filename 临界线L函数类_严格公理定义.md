# 临界线 L 函数类 L_CR：严格公理定义

> **名称说明**：不称「满足 RH 的 Selberg 类」，因为该类并非 Selberg 类的子集刻画，而是以**广义 Li 正性**为第六条公理所定义的、相对基底类 B 的临界线函数类，记为 **L_CR(B)**，简写 **L_CR**（Critical-Line L-functions）。

> **排版说明**：本文件不含任何 LaTeX 公式语法（无美元符号公式、无反斜杠命令、无公式围栏），全部公式以等宽纯文本写出，在 Typora、GitHub、记事本等任何编辑器中显示一致，无需开启 MathJax。

---

## 0. 辖域与前提（严格陈述）

本定义只对**具有对称函数方程的复变函数**有意义：临界线 Re s = 1/2 并非外加的先验概念，而是由公理 (iii) 的对称轴 s ↔ 1 − conj(s) 导出的。因此：

- 定义域是满足下列公理 (i)–(v) 的基底类 B（标准 Selberg 类 S 或其自然扩张 S^♯♭_0 均在其中）；
- 无此对称性的函数（如 QCD 配分函数、一般随机 Dirichlet 级数）不属于 B，也不存在本意义下的「临界线」；
- 下文定理 1 的成立**以额外定理为前提**，该前提精确包含三条：
  1. Smajlović (2010) 的广义 Li 系数存在性（Thm. 4.1）与 Li 判据（Thm. 4.3）适用于 B（即 B ⊆ S^♯♭_0 且满足其全部参数条件）；
  2. λ_F(n) 取为由零点对称极限定义的**真实**广义 Li 系数（等价于不含零点的局部显式式，其中 γ_F(k) 为真实的第二类广义 Euler–Stieltjes 常数）；
  3. 零点按重数计，函数方程中的完成函数取公理 (iii) 所给者。

在这三条前提下，L_CR 与「B 中全部非平凡零点在 Re s = 1/2 的函数集合」**集合相等**（充要）。

---

## 1. 记号

| 记号 | 含义 |
|---|---|
| s | 复变量，s = σ + it；conj(s) 为复共轭 |
| Z(F) | 完成函数 ξ_F 的全部零点（按重数计） |
| Re s | 实部；临界线为 Re s = 1/2，临界带为 0 < Re s < 1 |
| ψ(z) = Γ′(z)/Γ(z) | digamma 函数；ψ^(k) 为其 k 阶导数 |
| γ_F(k) | 第二类广义 Euler–Stieltjes 常数，即 F′/F 在 s = 1 处 Laurent 展开的正则部分系数（精确定义见公理 (vi)） |
| C(n, ℓ) | 二项式系数；正整数集记为 ℕ |

---

## 2. 六条公理（逐条分列）

### 公理 (i)：普通 Dirichlet 级数

```text
F(s) = Σ_{n=1}^{∞} a_F(n) · n^(−s),      a_F(1) = 1,
```

在半平面 Re s > 1 内绝对收敛且全纯。

### 公理 (ii)：有限阶亚纯延拓与 F(0) ≠ 0

存在整数 m ≥ 0，使 (s − 1)^m · F(s) 为整个复平面上的**有限阶整函数**；满足该条件的最小整数记为 m_F（F 在 s = 1 的极点阶）。此外要求

```text
F(0) ≠ 0 .
```

「有限阶」即：存在 C > 0 与 k ∈ ℕ，使对一切 s ∈ ℂ，

```text
|(s − 1)^{m_F} · F(s)| ≤ C · e^{|s|^k} .
```

### 公理 (iii)：Γ 型对称函数方程

定义完成函数

```text
ξ_F(s) = s^{m_F} · (1 − s)^{m_F} · F(s) · Q_F^s · Π_{j=1}^{r} Γ(λ_j s + μ_j),
```

参数满足

```text
Q_F > 0,   r ≥ 0,   λ_j > 0,   Re μ_j > −1/4,   Re(λ_j + 2μ_j) > 0      (j = 1,…,r).
```

存在 w ∈ ℂ，|w| = 1，使对一切 s ∈ ℂ：

```text
【对称函数方程】  ξ_F(s) = w · conj( ξ_F(1 − conj(s)) )
```

并定义次数与导子不变量 d_F = 2 Σ_{j=1}^r λ_j、λ = Π_{j=1}^r λ_j^(2λ_j)。由该对称性，Z(F) 关于临界线对称：ρ ∈ Z(F) ⟺ 1 − conj(ρ) ∈ Z(F)。

### 公理 (iv)：Euler 积

在 Re s > 1 内（p 遍历全体素数），

```text
F(s) = Π_{p 素数} Π_{i=1}^{d_p} ( 1 − α_{p,i} · p^(−s) )^(−1).
```

### 公理 (v)：Ramanujan 界

存在实数 θ < 1/2，使对一切素数 p 与一切 i：

```text
|α_{p,i}| ≤ p^θ .
```

（强形式：Σ_p Σ_i |α_{p,i}|² · p^(−1−2θ) < ∞。）

### 公理 (vi)：Li 正性（临界线公理）

**第一步：真实的第二类广义 Euler–Stieltjes 常数。** 由 (ii)，F′/F 在 s = 1 至多有极点，且主部为 −m_F/(s − 1)；故存在 R > 0，在去心圆盘 0 < |s − 1| < R 内有收敛的 Laurent 展开

```text
F′/F (s) = − m_F/(s − 1) + Σ_{k=0}^{∞} γ_F(k) · (s − 1)^k .
```

这列唯一的系数 γ_F(k) ∈ ℂ 称为第二类广义 Euler–Stieltjes 常数（对 ζ 有 γ_ζ(0) = γ_E，欧拉常数）。

**第二步：真实的广义 Li 系数。** 令

```text
λ_F(n) = lim_{T→∞}  Σ_{ρ∈Z(F), |Im ρ| ≤ T}  [ 1 − (1 − 1/ρ)^n ],      n ∈ ℕ .
```

零点按重数计，对称极限存在性由 Smajlović Thm. 4.1 保证。由 (iii) 的对称性有 λ_F(−n) = conj(λ_F(n))，因此实部可由**不含零点**的局部显式式（Mazhouda–Smajlović, arXiv:1511.04603, Lemma 1, 公式 (12)）计算：

```text
λ_F(−n) = m_F + Σ_{ℓ=1}^{n} C(n, ℓ) · γ_F(ℓ − 1)
        + n · log Q_F + n · Σ_{j=1}^{r} λ_j ψ(λ_j + μ_j)
        + Σ_{j=1}^{r} Σ_{ℓ=2}^{n} C(n, ℓ) · [ λ_j^ℓ / (ℓ − 1)! ] · ψ^{(ℓ−1)}(λ_j + μ_j).
```

**公理要求**：对**一切**正整数 n，

```text
【Li 正性公理】  Re λ_F(n) ≥ 0      (所有 n ≥ 1)
```

特别地 n = 1 时 λ_F(−1) = m_F + γ_F(0) + log Q_F + Σ_j λ_j ψ(λ_j + μ_j)；对 ζ(s)（m_F = 1，Q_F = π^(−1/2)，λ_1 = 1/2，μ_1 = 0）由 ψ(1/2) = −2 log 2 − γ_E 得 λ_ζ(−1) = 1 + γ_E/2 − log(2√π) ≈ 0.0231 > 0（已在 Lean 中用 `Complex.digamma_one_half` 严格符号验证）。

---

## 3. 定义与充要性定理

**定义**：满足公理 (i)–(vi) 的函数全体称为**临界线 L 函数类** L_CR(B)。

**定理 1（充要性，第 0 节三条前提下成立）**：

```text
F ∈ L_CR(B)   ⟺   对一切 ρ ∈ Z(F)，Re ρ = 1/2 .
```

这是**集合相等**，而非仅充分或仅必要。依据：X.-J. Li (1997) 对 ζ 的原始判据；L. Smajlović, *J. Number Theory* **130** (2010), 828–851, Thm. 4.1 / 4.3 对 S^♯♭_0 的广义判据。

**最小公理化**：Li 判据只需 (i) Dirichlet 级数、(ii) 有限阶亚纯延拓、(iii′) 对称函数方程 ξ_F(s) = w · conj(ξ_F(1 − conj(s)))、对数导数 Euler 和 −F′/F(s) = Σ_{n≥2} c_F(n) n^(−s)（Re s > 1 绝对收敛）、F(0) ≠ 0，再加 (vi)；**Euler 积 (iv) 与 Ramanujan 界 (v) 可以删去**。

**公理 (vi) 的等价替换**（各自适用条件见引用文献）：

| 形式 | 条件 |
|---|---|
| Chebyshev 矩：Re λ_F(n) = Σ_{ρ=σ+iγ} [1 − T_n((4γ²−1)/(4γ²+1))] ≥ 0 | S^♯♭_0，T_n 为第一类 Chebyshev 多项式 |
| Volchkov 积分：γ_F(0) = 3m_F + (2/π) ∫₀^∞ x·arg F(1/2+ix)/(x²+1/4)² dx | 实系数、无非平凡实零点、S^♯♭_(1/√3) |
| Landau 单侧显式公式：−F′/F(s) = Σ_{n≥1} Λ_F(n) n^(−s)，Σ_{n≤x} Λ_F(n) ≤ m_F·x + C_ε·x^(1/2+ε) | 按 m_F 调整主项并附正则条件 |

---

## 4. 严格边界

1. **不唯一性**：任何与「全部零点在临界线」等价的解析条件都可作为定义；(vi) 的价值是把全局零点位置等价地改写为 s = 1 一点附近局部不变量的非负性，从而不出现零点引用、可计算、可形式化，并与 Selberg 公理化精神一致。
2. **不刻画算术起源**：记 S_auto 为可由朗兰兹逆定理重建自守表示的子类，S 为 Selberg 类。在 2026 年 12 月反例成立的条件下有严格包含
   S_auto ⊊ L_CR(B) ⊊ S。
   左端真包含由 Gu–Iskander 的 Theorem 14.1（每个实数 d > 4 存在全部零点在临界线上的非整数度成员，标准自守 L 的度必为整数）给出；右端真包含由 Henriksson 的 degree 25 离线零点成员给出。**两份反例均为「Lean 核验、命题待人类独立核读」**，故上述严格包含关系同样待核读确认；但「整数度 + 正交性」不足以刻画临界线这一点已被它们动摇。
3. **不越过基底类**：L_CR 只回答「B 内函数的零点在哪」，不回答谱算子（Hilbert–Pólya）或物理能谱问题；无对称函数方程的对象不在辖域内。
4. **认证状态**：定理 1 的解析内容（Smajlović 判据）在 Lean 文件 `CriticalLineLFunctionClass.lean` 中显式隔离为单条 `axiom li_criterion`，未从 Mathlib 第一性原理形式化；`#print axioms selbergRH_iff` 输出 `[li_criterion, propext, Classical.choice, Quot.sound]`。其余部分（函数方程 ⇒ 零点对称、Landau 单侧逻辑、真实 Li 系数局部显式式、`n=1` 的 ζ 算式、平凡模型相容性）均无 `sorry`、无额外公理。

---

## 5. 与 `CriticalLineLFunctionClass.lean` 的逐条对照

| 公理 | Lean 结构 / 字段 |
|---|---|
| (i) | `coeff : ℕ → ℂ`、`a_one : coeff 1 = 1`、`dirichlet : ∀ s, 1 < s.re → HasSum … (F s)` |
| (ii) | `mF : ℕ`、`entire : Differentiable ℂ (completed F mF arch)`、`finiteOrder : ∃ C k, …`、`nonzero_zero : F 0 ≠ 0` |
| (iii) | `arch : ArchimedeanData`（`hQ`、`hlam`、`hmu`、`hlam2` 完整参数约束）、`w`、`hw : ‖w‖ = 1`、`functionalEquation` |
| (iv) | `euler : EulerData`、`eulerProduct : ∀ s, 1 < s.re → HasProd (fun p => localFactor euler p s) (F s)` |
| (v) | `EulerData.θ`、`EulerData.hθ : θ < 1/2`、`EulerData.ramanujan` |
| (vi) | `IsEulerStieltjes`（真实 Laurent 系数谓词）、`γStieltjes`、`γ_spec : IsEulerStieltjes … γStieltjes`、`liLocalOf` / `generalizedLi`（公式 (12) 的唯一确定实现）、`li_nonneg : ∀ n, 0 ≤ (generalizedLi … (n+1)).re` |

**严格性修复说明**：早期版本把 `li : ℕ → ℂ` 与 `γStieltjes : ℕ → ℂ` 作为自由字段，仅锁定 `n = 1`，等价于把「这是真实 Li 系数」 tacitly 打包进判据公理。本版本已删除自由的 `li` 字段：Li 系数由 `generalizedLi` 按公式 (12) 唯一确定，`γStieltjes` 必须满足 `IsEulerStieltjes`（F′/F + m_F/(s−1) 的 Laurent 系数），`li_criterion` 的前提收紧为 `(hγ : IsEulerStieltjes B γ)`。因此不再允许任意指定数列来「满足」公理 (vi)。
