# 临界线 L 函数类 $\mathcal L_{\mathrm{CR}}$：严格公理定义

> **名称说明**：不称「满足 RH 的 Selberg 类」，因为该类并非 Selberg 类的子集刻画，而是以**广义 Li 正性**为第六条公理所定义的、相对基底类 $\mathcal B$ 的临界线函数类，记为 $\mathcal L_{\mathrm{CR}}(\mathcal B)$，简写 $\mathcal L_{\mathrm{CR}}$（Critical-Line L-functions）。

---

## 0. 辖域与前提（严格陈述）

本定义只对**具有对称函数方程的复变函数**有意义：临界线 $\operatorname{Re}s=1/2$ 并非外加的先验概念，而是由公理 (iii) 的对称轴 $s\leftrightarrow1-\overline s$ 导出的。因此：

- 定义域是满足下列公理 (i)–(v) 的基底类 $\mathcal B$（标准 Selberg 类 $\mathcal S$ 或其自然扩张 $\mathcal S^{\sharp\flat}_0$ 均在其中）；
- 无此对称性的函数（如 QCD 配分函数、一般随机 Dirichlet 级数）不属于 $\mathcal B$，也不存在本意义下的「临界线」；
- 下文定理 1 的成立**以额外定理为前提**，该前提精确包含三条：
  1. Smajlović (2010) 的广义 Li 系数存在性（Thm. 4.1）与 Li 判据（Thm. 4.3）适用于 $\mathcal B$（即 $\mathcal B\subseteq\mathcal S^{\sharp\flat}_0$ 且满足其全部参数条件）；
  2. $\lambda_F(n)$ 取为由零点对称极限定义的**真实**广义 Li 系数（等价于不含零点的局部显式式，其中 $\gamma_F(k)$ 为真实的第二类广义 Euler–Stieltjes 常数）；
  3. 零点按重数计，函数方程中的完成函数取公理 (iii) 所给者。

在这三条前提下，$\mathcal L_{\mathrm{CR}}$ 与「$\mathcal B$ 中全部非平凡零点在 $\operatorname{Re}s=1/2$ 的函数集合」**集合相等**（充要）。

---

## 1. 记号

| 记号 | 含义 |
|---|---|
| $s$ | 复变量，$s=\sigma+it$；$\overline s$ 为复共轭 |
| $Z(F)$ | 完成函数 $\xi_F$ 的全部零点（按重数计） |
| $\operatorname{Re}s$ | 实部；临界线为 $\operatorname{Re}s=\tfrac12$，临界带为 $0<\operatorname{Re}s<1$ |
| $\psi(z)=\Gamma'(z)/\Gamma(z)$ | digamma 函数；$\psi^{(k)}$ 为其 $k$ 阶导数 |
| $\gamma_F(k)$ | 第二类广义 Euler–Stieltjes 常数，即 $F'/F$ 在 $s=1$ 处 Laurent 展开的正则部分系数（精确定义见公理 (vi)） |
| $\binom n\ell$ | 二项式系数；$\mathbb N=\{1,2,3,\dots\}$ |

---

## 2. 六条公理（逐条分列）

### 公理 (i)：普通 Dirichlet 级数

$$
F(s)=\sum_{n=1}^{\infty}a_F(n)\,n^{-s},\qquad a_F(1)=1,
$$
在半平面 $\operatorname{Re}s>1$ 内绝对收敛且全纯。

### 公理 (ii)：有限阶亚纯延拓与 $F(0)\neq0$

存在整数 $m\ge0$，使 $(s-1)^mF(s)$ 为整个复平面上的**有限阶整函数**；满足该条件的最小整数记为 $m_F$（$F$ 在 $s=1$ 的极点阶）。此外要求

$$
F(0)\neq0.
$$

「有限阶」即：存在 $C>0$ 与 $k\in\mathbb N$，使对一切 $s\in\mathbb C$，
$\bigl|(s-1)^{m_F}F(s)\bigr|\le C\,e^{|s|^k}$。

### 公理 (iii)：$\Gamma$ 型对称函数方程

定义完成函数

$$
\xi_F(s)=s^{m_F}(1-s)^{m_F}F(s)\,Q_F^{\,s}\prod_{j=1}^{r}\Gamma(\lambda_j s+\mu_j),
$$

参数满足

$$
Q_F>0,\quad r\ge0,\quad \lambda_j>0,\quad
\operatorname{Re}\mu_j>-\tfrac14,\quad
\operatorname{Re}(\lambda_j+2\mu_j)>0\qquad (j=1,\dots,r).
$$

存在 $w\in\mathbb C$，$|w|=1$，使对一切 $s\in\mathbb C$：

$$
\boxed{\ \xi_F(s)=w\,\overline{\xi_F(1-\overline s)}\ }
$$

并定义次数与导子不变量 $d_F=2\sum_{j=1}^{r}\lambda_j$、$\lambda=\prod_{j=1}^{r}\lambda_j^{2\lambda_j}$。由该对称性，$Z(F)$ 关于临界线对称：$\rho\in Z(F)\iff1-\overline\rho\in Z(F)$。

### 公理 (iv)：Euler 积

在 $\operatorname{Re}s>1$ 内，

$$
F(s)=\prod_{p\ \text{素数}}\ \prod_{i=1}^{d_p}\bigl(1-\alpha_{p,i}\,p^{-s}\bigr)^{-1}.
$$

### 公理 (v)：Ramanujan 界

存在实数 $\theta<\tfrac12$，使对一切素数 $p$ 与一切 $i$：

$$
|\alpha_{p,i}|\le p^{\theta}.
$$

（强形式：$\sum_p\sum_i|\alpha_{p,i}|^2p^{-1-2\theta}<\infty$。）

### 公理 (vi)：Li 正性（临界线公理）

**第一步：真实的第二类广义 Euler–Stieltjes 常数。** 由 (ii)，$F'/F$ 在 $s=1$ 至多有极点，且主部为 $-m_F/(s-1)$；故存在 $R>0$，在去心圆盘 $0<|s-1|<R$ 内有收敛的 Laurent 展开

$$
\frac{F'}{F}(s)=-\frac{m_F}{s-1}+\sum_{k=0}^{\infty}\gamma_F(k)\,(s-1)^k .
$$

这列唯一的系数 $\gamma_F(k)\in\mathbb C$ 称为第二类广义 Euler–Stieltjes 常数（对 $\zeta$ 有 $\gamma_\zeta(0)=\gamma_E$，欧拉常数）。

**第二步：真实的广义 Li 系数。** 令

$$
\lambda_F(n)=\lim_{T\to\infty}\sum_{\substack{\rho\in Z(F)\\|\operatorname{Im}\rho|\le T}}
\left(1-\Bigl(1-\frac1\rho\Bigr)^{\!n}\right),\qquad n\in\mathbb N ,
$$

零点按重数计，对称极限存在性由 Smajlović Thm. 4.1 保证。由 (iii) 的对称性有 $\lambda_F(-n)=\overline{\lambda_F(n)}$，因此实部可由**不含零点**的局部显式式（Mazhouda–Smajlović, arXiv:1511.04603, Lemma 1, 公式 (12)）计算：

$$
\lambda_F(-n)=m_F+\sum_{\ell=1}^{n}\binom n\ell\gamma_F(\ell-1)
+n\log Q_F+n\sum_{j=1}^{r}\lambda_j\psi(\lambda_j+\mu_j)
+\sum_{j=1}^{r}\sum_{\ell=2}^{n}\binom n\ell\frac{\lambda_j^{\,\ell}}{(\ell-1)!}\,\psi^{(\ell-1)}(\lambda_j+\mu_j).
$$

**公理要求**：对**一切**正整数 $n$，

$$
\boxed{\ \operatorname{Re}\lambda_F(n)\ge0\ }
$$

特别地 $n=1$ 时 $\lambda_F(-1)=m_F+\gamma_F(0)+\log Q_F+\sum_j\lambda_j\psi(\lambda_j+\mu_j)$；对 $\zeta(s)$（$m_F=1$，$Q_F=\pi^{-1/2}$，$\lambda_1=\tfrac12$，$\mu_1=0$）由 $\psi(\tfrac12)=-2\log2-\gamma_E$ 得 $\lambda_\zeta(-1)=1+\gamma_E/2-\log(2\sqrt\pi)\approx0.0231>0$（已在 Lean 中用 `Complex.digamma_one_half` 严格符号验证）。

---

## 3. 定义与充要性定理

**定义**：满足公理 (i)–(vi) 的函数全体称为**临界线 L 函数类** $\mathcal L_{\mathrm{CR}}(\mathcal B)$。

**定理 1（充要性，第 0 节三条前提下成立）**：

$$
F\in\mathcal L_{\mathrm{CR}}(\mathcal B)
\quad\Longleftrightarrow\quad
\forall\,\rho\in Z(F),\ \operatorname{Re}\rho=\tfrac12 .
$$

这是**集合相等**，而非仅充分或仅必要。依据：X.-J. Li (1997) 对 $\zeta$ 的原始判据；L. Smajlović, *J. Number Theory* **130** (2010), 828–851, Thm. 4.1 / 4.3 对 $\mathcal S^{\sharp\flat}_0$ 的广义判据。

**最小公理化**：Li 判据只需 (i) Dirichlet 级数、(ii) 有限阶亚纯延拓、(iii′) 对称函数方程 $\xi_F(s)=w\overline{\xi_F(1-\bar s)}$、对数导数 Euler 和 $-F'/F(s)=\sum_{n\ge2}c_F(n)n^{-s}$（$\operatorname{Re}s>1$ 绝对收敛）、$F(0)\neq0$，再加 (vi)；**Euler 积 (iv) 与 Ramanujan 界 (v) 可以删去**。

**公理 (vi) 的等价替换**（各自适用条件见引用文献）：

| 形式 | 条件 |
|---|---|
| Chebyshev 矩：$\operatorname{Re}\lambda_F(n)=\sum_{\rho=\sigma+i\gamma}\bigl[1-T_n\bigl(\tfrac{4\gamma^2-1}{4\gamma^2+1}\bigr)\bigr]\ge0$ | $\mathcal S^{\sharp\flat}_0$，$T_n$ 为第一类 Chebyshev 多项式 |
| Volchkov 积分：$\gamma_F(0)=3m_F+\frac{2}{\pi}\int_0^\infty\frac{x\arg F(1/2+ix)}{(x^2+1/4)^2}dx$ | 实系数、无非平凡实零点、$\mathcal S^{\sharp\flat}_{1/\sqrt3}$ |
| Landau 单侧显式公式：$-\frac{F'}{F}(s)=\sum_{n\ge1}\Lambda_F(n)n^{-s}$，$\sum_{n\le x}\Lambda_F(n)\le m_Fx+C_\varepsilon x^{1/2+\varepsilon}$ | 按 $m_F$ 调整主项并附正则条件 |

---

## 4. 严格边界

1. **不唯一性**：任何与「全部零点在临界线」等价的解析条件都可作为定义；(vi) 的价值是把全局零点位置等价地改写为 $s=1$ 一点附近局部不变量的非负性，从而不出现零点引用、可计算、可形式化，并与 Selberg 公理化精神一致。
2. **不刻画算术起源**：记 $\mathcal S_{\mathrm{auto}}$ 为可由朗兰兹逆定理重建自守表示的子类，$\mathcal S$ 为 Selberg 类。在 2026 年 12 月反例成立的条件下有严格包含
   $$\mathcal S_{\mathrm{auto}}\subsetneq\mathcal L_{\mathrm{CR}}(\mathcal B)\subsetneq\mathcal S .$$
   左端真包含由 Gu–Iskander 的 Theorem 14.1（每个实数 $d>4$ 存在全部零点在临界线上的非整数度成员，标准自守 $L$ 的度必为整数）给出；右端真包含由 Henriksson 的 degree 25 离线零点成员给出。**两份反例均为「Lean 核验、命题待人类独立核读」**，故上述严格包含关系同样待核读确认；但「整数度 + 正交性」不足以刻画临界线这一点已被它们动摇。
3. **不越过基底类**：$\mathcal L_{\mathrm{CR}}$ 只回答「$\mathcal B$ 内函数的零点在哪」，不回答谱算子（Hilbert–Pólya）或物理能谱问题；无对称函数方程的对象不在辖域内。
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

**严格性修复说明**：早期版本把 `li : ℕ → ℂ` 与 `γStieltjes : ℕ → ℂ` 作为自由字段，仅锁定 `n=1`，等价于把「这是真实 Li 系数」 tacitly 打包进判据公理。本版本已删除自由的 `li` 字段：Li 系数由 `generalizedLi` 按公式 (12) 唯一确定，`γStieltjes` 必须满足 `IsEulerStieltjes`（$F'/F+m_F/(s-1)$ 的 Laurent 系数），`li_criterion` 的前提收紧为 `(hγ : IsEulerStieltjes B γ)`。因此不再允许任意指定数列来「满足」公理 (vi)。
