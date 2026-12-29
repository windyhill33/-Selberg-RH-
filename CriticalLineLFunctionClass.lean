/-
# 临界线 L 函数类 L_CR 的 Lean 形式化（严格版）

对应文档 `临界线L函数类_严格定义.md` 的六条公理。

## 分层与诚实性说明

* 第 1、2、3、5、6 节的全部定理与定义（临界线、函数方程 ⇒ 零点对称、
  Landau 单侧逻辑、公理 (i)–(v) 的结构、广义 Li 系数局部显式式
  `generalizedLi`、平凡模型相容性、ζ 的 n = 1 符号计算）：
  **全部在 Mathlib 中完成，无 `sorry`、无额外 `axiom`**。
* 第 4 节的 `li_criterion` 是文献解析定理（L. Smajlović, J. Number Theory
  130 (2010), 828–851, Thm. 4.1 / 4.3；Mazhouda–Smajlović,
  arXiv:1511.04603, Lemma 1 / 公式 (12)），**显式声明为 `axiom`**。
  其前提严格限定为真实 Euler–Stieltjes 常数（`IsEulerStieltjes`），
  Li 系数不是自由字段，而是由局部解析公式 `generalizedLi` 唯一确定。
  因此不存在「任意指定一列数当作 Li 系数」的漏洞；`#print axioms` 可核验依赖。

运行：`lake env lean CriticalLineLFunctionClass.lean`
-/

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

open Complex Set Filter
open scoped BigOperators

noncomputable section

/-! ## 1. 临界线、函数方程对称性与单侧判据 -/

/-- 临界线 `Re s = 1/2`。 -/
def OnCriticalLine (s : ℂ) : Prop := s.re = (1 / 2 : ℝ)

/-- 临界线右侧 `Re s > 1/2`。 -/
def RightOfCriticalLine (s : ℂ) : Prop := (1 / 2 : ℝ) < s.re

/-- 完成函数零点集关于临界线的对称性：`s ∈ Z ↔ 1 - star s ∈ Z`。
    注：Mathlib 中复共轭即 `star`。 -/
def ZerosSymmetric (Z : Set ℂ) : Prop :=
  ∀ s, s ∈ Z ↔ (1 - star s) ∈ Z

lemma re_one_sub_star (s : ℂ) : (1 - star s).re = 1 - s.re := by
  simp

/-- 公理 (iii) 的对称函数方程推出零点集关于临界线对称（纯逻辑可证）。 -/
theorem zerosSymmetric_of_functional_equation {ξ : ℂ → ℂ} {w : ℂ}
    (hFE : ∀ s, ξ s = w * star (ξ (1 - star s))) :
    ZerosSymmetric {s | ξ s = 0} := by
  intro s
  constructor
  · intro hs
    have h := hFE (1 - star s)
    have hstar : 1 - star (1 - star s) = s := by simp
    rw [hstar, hs, star_zero, mul_zero] at h
    exact h
  · intro hs
    have h := hFE s
    rw [hs, star_zero, mul_zero] at h
    exact h

/-- Landau 单侧逻辑：对称性 + 无右侧零点 ⇒ 全部零点在临界线上。 -/
theorem onCriticalLine_of_symmetric_no_right {Z : Set ℂ} (hsym : ZerosSymmetric Z)
    (hnoRight : ∀ s ∈ Z, ¬ RightOfCriticalLine s) :
    ∀ s ∈ Z, OnCriticalLine s := by
  intro s hs
  have hle : s.re ≤ (1 / 2 : ℝ) := le_of_not_gt (hnoRight s hs)
  by_contra hne
  have hlt : s.re < (1 / 2 : ℝ) := lt_of_le_of_ne hle hne
  have hs' : (1 - star s) ∈ Z := (hsym s).mp hs
  have hgt : RightOfCriticalLine (1 - star s) := by
    unfold RightOfCriticalLine
    rw [re_one_sub_star]
    linarith
  exact hnoRight (1 - star s) hs' hgt

/-! ## 2. 基底类 B：公理 (i)–(v) 的 Lean 结构 -/

/-- 函数方程中的 Archimedean 数据 `Q^s ∏ Γ(λ_j s + μ_j)`，
    含 Smajlović / Mazhouda–Smajlović 要求的全部参数约束。 -/
structure ArchimedeanData where
  Q : ℝ
  factors : List (ℝ × ℂ)     -- 每对 (λ_j, μ_j)，λ_j > 0
  hQ : 0 < Q
  hlam : ∀ p ∈ factors, 0 < p.1
  hmu : ∀ p ∈ factors, -(1 / 4 : ℝ) < p.2.re
  hlam2 : ∀ p ∈ factors, 0 < p.1 + 2 * p.2.re

/-- Gamma 因子与导子因子。 -/
def gammaFactor (G : ArchimedeanData) (s : ℂ) : ℂ :=
  (G.Q : ℂ) ^ s * (G.factors.map (fun p => Gamma ((p.1 : ℂ) * s + p.2))).prod

/-- 次数 `d_F = 2 ∑ λ_j`。 -/
def selbergDegree (G : ArchimedeanData) : ℝ :=
  2 * (G.factors.map Prod.fst).sum

/-- Euler 积的局部因子数据 `α_{p,i}` 与 Ramanujan 界。 -/
structure EulerData where
  θ : ℝ
  hθ : θ < (1 / 2 : ℝ)
  α : {p : ℕ // p.Prime} → List ℂ
  ramanujan : ∀ p (x : ℂ), x ∈ α p → ‖x‖ ≤ (p : ℝ) ^ θ

/-- 单个素数的局部 Euler 因子。 -/
def localFactor (E : EulerData) (p : {p : ℕ // p.Prime}) (s : ℂ) : ℂ :=
  (E.α p).map (fun a => (1 - a / ((p : ℕ) : ℂ) ^ s)⁻¹) |>.prod

/-- 完成函数 `ξ_F(s) = s^m (1-s)^m F(s) γ_F(s)`。 -/
def completed (F : ℂ → ℂ) (m : ℕ) (G : ArchimedeanData) (s : ℂ) : ℂ :=
  s ^ m * (1 - s) ^ m * F s * gammaFactor G s

/-- 满足公理 (i)–(v) 的基底类对象 B。 -/
structure SelbergBase where
  F : ℂ → ℂ
  coeff : ℕ → ℂ
  a_one : coeff 1 = 1
  mF : ℕ
  arch : ArchimedeanData
  w : ℂ
  hw : ‖w‖ = 1
  euler : EulerData
  zeros : Set ℂ
  zeros_def : zeros = {s | completed F mF arch s = 0}
  -- (i) 普通 Dirichlet 级数，在 Re s > 1 绝对收敛到 F(s)
  dirichlet : ∀ s, 1 < s.re → HasSum (fun n => coeff n / ((n : ℂ) ^ s)) (F s)
  -- (ii) 完成函数为有限阶整函数
  entire : Differentiable ℂ (completed F mF arch)
  finiteOrder : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
    ∀ s, ‖completed F mF arch s‖ ≤ C * Real.exp (‖s‖ ^ k)
  -- (iii) 对称函数方程
  functionalEquation : ∀ s,
    completed F mF arch s = w * star (completed F mF arch (1 - star s))
  -- (iv) Euler 积
  eulerProduct : ∀ s, 1 < s.re → HasProd (fun p => localFactor euler p s) (F s)
  -- 附加：F(0) ≠ 0（广义 Li 系数存在性所需，属于 S^{♯♭}_0）
  nonzero_zero : F 0 ≠ 0

namespace SelbergBase

theorem hw_ne_zero (B : SelbergBase) : B.w ≠ 0 := by
  intro h
  have : ‖B.w‖ = (0 : ℝ) := by simp [h]
  linarith [B.hw]

/-- 完成函数零点集即 `B.zeros`。 -/
theorem mem_zeros_iff (B : SelbergBase) (s : ℂ) :
    s ∈ B.zeros ↔ completed B.F B.mF B.arch s = 0 := by
  rw [B.zeros_def]
  rfl

/-- 公理 (iii) ⇒ 零点关于临界线对称。 -/
theorem zerosSymmetric (B : SelbergBase) : ZerosSymmetric B.zeros := by
  rw [B.zeros_def]
  exact zerosSymmetric_of_functional_equation B.functionalEquation

/-- Landau 单侧判据的逻辑部分（公理 (iii) 的推论）。 -/
theorem onCriticalLine_of_noRight (B : SelbergBase)
    (h : ∀ s ∈ B.zeros, ¬ RightOfCriticalLine s) :
    ∀ s ∈ B.zeros, OnCriticalLine s :=
  onCriticalLine_of_symmetric_no_right B.zerosSymmetric h

end SelbergBase

/-- 全部（非平凡）零点在临界线上。 -/
def SatisfiesRH (B : SelbergBase) : Prop :=
  ∀ ρ ∈ B.zeros, OnCriticalLine ρ

/-! ## 3. 公理 (vi)：真实广义 Li 系数与局部显式式 -/

/-- 真实第二类广义 Euler–Stieltjes 常数：
    `F'/F(s) + m_F/(s-1) = Σ_{k≥0} γ(k) (s-1)^k` 在 `s = 1` 的去心邻域内收敛。
    即 `γ(k)` 是 `F'/F` 在 `s=1` 处 Laurent 展开的正则部分系数。
    这是文献（Odžak–Smajlović, Mazhouda–Smajlović）中的原始定义，
    不允许任意指定一列复数当作 Euler–Stieltjes 常数。 -/
def IsEulerStieltjes (B : SelbergBase) (γ : ℕ → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < R →
    HasSum (fun k : ℕ => γ k * (s - 1) ^ k)
      (deriv B.F s / B.F s + (B.mF : ℂ) / (s - 1))

/-- `n = 1` 时广义 Li 系数的局部显式式（Archimedean 数据版本）：
    `λ_F(-1) = m_F + γ_F(0) + log Q_F + ∑ λ_j ψ(λ_j + μ_j)`。 -/
def liOneOf (m : ℕ) (G : ArchimedeanData) (γ0 : ℂ) : ℂ :=
  (m : ℂ) + γ0 + (Real.log G.Q : ℂ) +
    (G.factors.map (fun p => (p.1 : ℂ) * digamma ((p.1 : ℂ) + p.2))).sum

/-- 针对具体 Selberg 对象的 `n = 1` Li 系数显式式。 -/
def liOne (B : SelbergBase) (γ0 : ℂ) : ℂ := liOneOf B.mF B.arch γ0

/-- 广义 Li 系数的局部显式式（Mazhouda–Smajlović, arXiv:1511.04603, 公式 (12)）：
    `λ_F(-n) = m_F + Σ_{ℓ=1}^n C(n,ℓ) γ_F(ℓ-1) + n log Q_F
               + n Σ_j λ_j ψ(λ_j+μ_j)
               + Σ_j Σ_{ℓ=2}^n C(n,ℓ) λ_j^ℓ/(ℓ-1)! · ψ^{(ℓ-1)}(λ_j+μ_j)`。
    由对称函数方程有 `Re λ_F(n) = Re λ_F(-n)`，故该式给出公理 (vi) 所需实部。
    高阶 polygamma `ψ^{(ℓ-1)}` 以 `iteratedDeriv` 表示；对 ζ 的 n = 1 特例由
    Mathlib 的 `Complex.digamma_one_half` 严格计算（第 6 节）。 -/
def liLocalOf (m : ℕ) (G : ArchimedeanData) (γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (m : ℂ)
    + (Finset.range n).sum (fun l => (n.choose (l + 1) : ℂ) * γ l)
    + (n : ℂ) * (Real.log G.Q : ℂ)
    + (n : ℂ) * (G.factors.map
        (fun p => (p.1 : ℂ) * digamma ((p.1 : ℂ) * 1 + p.2))).sum
    + (G.factors.map (fun p =>
        (Finset.Icc 2 n).sum (fun l =>
          (n.choose l : ℂ) * (p.1 : ℂ) ^ l / ((l - 1).factorial : ℂ)
            * iteratedDeriv (l - 1) digamma ((p.1 : ℂ) * 1 + p.2)))).sum

/-- 针对基底类对象的广义 Li 系数局部显式式。 -/
def generalizedLi (B : SelbergBase) (γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  liLocalOf B.mF B.arch γ n

/-- `n = 1` 时 `generalizedLi` 退化为 `m_F + γ_F(0) + log Q_F + Σ λ_j ψ(λ_j+μ_j)`。 -/
theorem generalizedLi_one (B : SelbergBase) (γ : ℕ → ℂ) :
    generalizedLi B γ 1 = liOne B (γ 0) := by
  simp [generalizedLi, liLocalOf, liOne, liOneOf]

/-- 满足公理 (vi) 的临界线 L 函数类 `L_CR`：
    不再含自由的 li 字段，Li 系数由 `generalizedLi` 唯一确定，
    且 `γStieltjes` 必须满足真实性谓词 `IsEulerStieltjes`。 -/
structure CriticalLineLFunction extends SelbergBase where
  γStieltjes : ℕ → ℂ
  γ_spec : IsEulerStieltjes toSelbergBase γStieltjes
  -- 公理 (vi)：∀ n ≥ 1，Re λ_F(n) ≥ 0（此处以 n+1 枚举全部正整数）
  li_nonneg : ∀ n : ℕ, 0 ≤ (generalizedLi toSelbergBase γStieltjes (n + 1)).re

/-! ## 4. 广义 Li 判据（文献定理，显式隔离为 axiom） -/

/-
来源：L. Smajlović, "On Li's criterion for the Riemann hypothesis for the
Selberg class", J. Number Theory 130 (2010), 828–851, Thm. 4.1 / 4.3,
DOI 10.1016/j.jnt.2009.10.012；公式 (12) 与局部显式式见
K. Mazhouda, L. Smajlović, arXiv:1511.04603, Lemma 1；
基础：X.-J. Li (1997)、Bombieri–Lagarias (1999)、Omar–Mazhouda (2007)。
陈述：对 F ∈ S^{♯♭}_0，`SatisfiesRH F ↔ ∀ n ≥ 1, Re λ_F(n) ≥ 0`，
其中 λ_F(n) 为由零点对称极限定义的真实广义 Li 系数。
本文件未从 Mathlib 第一性原理证明此解析定理，故显式声明为 axiom；
前提已收紧为真实 Euler–Stieltjes 常数 `IsEulerStieltjes B γ`，
且 λ_F(-n) 由公式 (12) 的 `generalizedLi` 给出，不可任意指定。
#print axioms selbergRH_iff 可核验依赖。
-/
axiom li_criterion (B : SelbergBase) (γ : ℕ → ℂ) (hγ : IsEulerStieltjes B γ) :
    SatisfiesRH B ↔ ∀ n : ℕ, 0 ≤ (generalizedLi B γ (n + 1)).re

/-- 主定理：公理 (vi) 与「全部零点在临界线上」等价（以 Li 判据为前提）。 -/
theorem selbergRH_iff (S : CriticalLineLFunction) :
    SatisfiesRH S.toSelbergBase ↔
      ∀ n : ℕ, 0 ≤ (generalizedLi S.toSelbergBase S.γStieltjes (n + 1)).re :=
  li_criterion S.toSelbergBase S.γStieltjes S.γ_spec

/-- Li 非负 ⇒ 无右侧零点（结合单侧逻辑判据）。 -/
theorem li_nonneg_implies_noRight (S : CriticalLineLFunction) :
    ∀ ρ ∈ S.toSelbergBase.zeros, ¬ RightOfCriticalLine ρ := by
  intro ρ hρ hright
  have hRH : SatisfiesRH S.toSelbergBase := (selbergRH_iff S).mpr S.li_nonneg
  have hline := hRH ρ hρ
  unfold OnCriticalLine at hline
  unfold RightOfCriticalLine at hright
  linarith

/-! ## 5. 具体模型：平凡函数验证六公理相容（无 axiom） -/

private def trivCoeff : ℕ → ℂ := fun n => if n = 1 then 1 else 0

private lemma triv_dirichlet (s : ℂ) (_hs : 1 < s.re) :
    HasSum (fun n => trivCoeff n / ((n : ℂ) ^ s)) (1 : ℂ) := by
  convert (hasSum_ite_eq (1 : ℕ) (1 : ℂ)) using 1
  ext n
  by_cases hn : n = 1
  · subst n
    simp [trivCoeff, Complex.one_cpow]
  · simp [trivCoeff, hn]

private def trivArch : ArchimedeanData where
  Q := 1
  factors := []
  hQ := by norm_num
  hlam := by simp
  hmu := by simp
  hlam2 := by simp

private def trivEuler : EulerData where
  θ := 0
  hθ := by norm_num
  α := fun _ => []
  ramanujan := by simp

private lemma triv_gammaFactor (s : ℂ) : gammaFactor trivArch s = 1 := by
  simp [gammaFactor, trivArch]

private lemma triv_completed (s : ℂ) :
    completed (fun _ => 1) 0 trivArch s = 1 := by
  simp [completed, triv_gammaFactor]

private lemma triv_eulerProduct (s : ℂ) (_hs : 1 < s.re) :
    HasProd (fun p => localFactor trivEuler p s) (1 : ℂ) := by
  simp [localFactor, trivEuler]

private def trivBase : SelbergBase where
  F := fun _ => 1
  coeff := trivCoeff
  a_one := by simp [trivCoeff]
  mF := 0
  arch := trivArch
  w := 1
  hw := by simp
  euler := trivEuler
  zeros := {}
  zeros_def := by
    ext s
    simp [triv_completed]
  dirichlet := triv_dirichlet
  entire := by
    rw [show completed (fun _ : ℂ => 1) 0 trivArch = fun _ : ℂ => 1 from funext triv_completed]
    exact differentiable_const 1
  finiteOrder := ⟨Real.exp 1, Real.exp_pos 1, 1, by
    intro s
    simp only [triv_completed, norm_one, pow_one]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp ‖s‖ := Real.one_le_exp (norm_nonneg s)
    nlinarith [Real.exp_pos 1, Real.exp_pos ‖s‖]⟩
  functionalEquation := by
    intro s
    simp [triv_completed]
  eulerProduct := triv_eulerProduct
  nonzero_zero := by norm_num

/-- 平凡模型的 γ ≡ 0 满足真实 Euler–Stieltjes 常数定义。 -/
private lemma triv_gamma_spec : IsEulerStieltjes trivBase (fun _ => 0) := by
  refine ⟨1, by norm_num, ?_⟩
  intro s hs _
  have hd : deriv trivBase.F s = 0 := by
    change deriv (fun _ : ℂ => (1 : ℂ)) s = 0
    exact deriv_const s 1
  have hF : trivBase.F s = 1 := rfl
  have hm : (trivBase.mF : ℂ) = 0 := rfl
  rw [hd, hF, hm]
  simp

/-- 平凡模型 `F(s) = 1`：degree 0、无零点、Li 系数恒为 0，满足全部六公理。
    证明六公理体系相容（非空模型），且不使用任何 axiom。 -/
def trivModel : CriticalLineLFunction where
  toSelbergBase := trivBase
  γStieltjes := fun _ => 0
  γ_spec := triv_gamma_spec
  li_nonneg := by
    intro n
    simp [generalizedLi, liLocalOf, trivBase, trivArch]

/-- 平凡模型满足 RH（无零点），可无条件验证。 -/
theorem trivModel_satisfiesRH : SatisfiesRH trivModel.toSelbergBase := by
  intro ρ hρ
  simp [trivModel, trivBase] at hρ

/-! ## 6. 具体核对：ζ 的 n = 1 Li 系数（Mathlib 符号计算，无 axiom） -/

/-- ζ 的完成函数 Archimedean 数据：`Q = π^{-1/2}`，`Γ(s/2)`。 -/
def zetaArch : ArchimedeanData where
  Q := (Real.sqrt Real.pi)⁻¹
  factors := [(1 / 2, 0)]
  hQ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  hlam := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    norm_num
  hmu := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    norm_num
  hlam2 := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    norm_num

/-- 严格验证文档中 ζ 的 `n = 1` 算式（直接落在 `liLocalOf` 定义上）：
    `λ_ζ(-1) = 1 + γ_E/2 - log(2√π)`（数值约 0.0231 > 0）。 -/
theorem zeta_liOne :
    liLocalOf 1 zetaArch (fun _ => (Real.eulerMascheroniConstant : ℂ)) 1 =
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (2 * Real.sqrt Real.pi) : ℝ) := by
  have hlogQ : Real.log ((Real.sqrt Real.pi)⁻¹) = -(Real.log Real.pi) / 2 := by
    rw [Real.log_inv, Real.log_sqrt Real.pi_pos.le]
    ring
  have hlog2pi : Real.log (2 * Real.sqrt Real.pi) =
      Real.log 2 + Real.log Real.pi / 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)),
      Real.log_sqrt Real.pi_pos.le]
  have hd : ((2 : ℂ)⁻¹).digamma =
      -(2 * (Real.log 2 : ℂ)) - (Real.eulerMascheroniConstant : ℂ) := by
    simpa [one_div, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      Complex.digamma_one_half
  simp [liLocalOf, zetaArch, hlogQ, hlog2pi, hd, one_div]
  ring

-- 公理依赖自检：纯逻辑部分与 ζ 算式不依赖 li_criterion
#print axioms zerosSymmetric_of_functional_equation
#print axioms onCriticalLine_of_symmetric_no_right
#print axioms trivModel_satisfiesRH
#print axioms zeta_liOne
#print axioms generalizedLi_one
#print axioms selbergRH_iff

end
