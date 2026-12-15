import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4 TensorRestricts ExpSumStruct ConvexMeasureStruct102 ExpAbsStruct2 ConvexMeasureStruct110)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CombinatoricsGraphNs1022

variable {𝒜 : Type}

def combinatoricsGraphDef_106 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) (t : Finset 𝒜) : 𝒜 → convexMeasureDef_52 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem combinatorics_graph_eq_lem_1448 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) : combinatoricsGraphDef_106 f Z ∅ = Z := by
  funext α ω
  simp [combinatoricsGraphDef_106]

theorem combinatorics_graph_eq_lem_5344 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) :
    combinatoricsGraphDef_106 f Z Finset.univ = matrix_linear_exists_lem_20 (fun v => v + f v) Z := by
  funext α ω
  simp [combinatoricsGraphDef_106, matrix_linear_exists_lem_20]

theorem combinatorics_graph_eq_lem_5202 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → convexMeasureDef_52) (t : Finset 𝒜) (ω : towerBound) {β : 𝒜} (hβ : β ∉ s) : combinatoricsGraphDef_106 f Z t β ω = Z β ω := by
  simp [combinatoricsGraphDef_106, core_arithmetic_eq_zero_lem_46 _ β hβ]

theorem combinatorics_graph_eq_lem_5062 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → convexMeasureDef_52) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    combinatoricsGraphDef_106 f Z (insert a t) = Function.update (combinatoricsGraphDef_106 f Z t) a
      (fun ω => combinatoricsGraphDef_106 f Z t a ω + f (fun β => combinatoricsGraphDef_106 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => combinatoricsGraphDef_106 f Z t β ω) a = f (fun β => Z β ω) a :=
    matrix_eq_lem_1888 a fun β hβ => combinatorics_graph_eq_lem_5202 core_arithmetic_eq_zero_lem_46 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [combinatoricsGraphDef_106, ha]
  · simp [combinatoricsGraphDef_106, h]

theorem combinatorics_graph_eq_lem_5194 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (matrix_eq_lem_1888 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [core_arithmetic_eq_zero_lem_46 v a ha, core_arithmetic_eq_zero_lem_46 w a ha]

theorem exp_card_prop_of_abs_lem [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : ExpAbsStruct2) {Z : 𝒜 → convexMeasureDef_52} {z : 𝒜 → ℝ} {x : ℝ}
    (IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (prod_prop_lem : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : ConvexMeasureNs2086 (combinatoricsGraphDef_106 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [combinatorics_graph_eq_lem_1448] using IsConvexMeasureExistsPred82
  | insert a t ha ih =>
    have h := hAdd (combinatoricsGraphDef_106 f Z t) z _ ih a (fun v => f v a)
      (combinatorics_graph_eq_lem_5194 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 a) (Real.exp (z a - x)) fun v core_arithmetic_eq_lem_15176 => prod_prop_lem v core_arithmetic_eq_lem_15176 a
    rw [← combinatorics_graph_eq_lem_5062 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem exp_le_of_log_prime_lem {p : ℕ} (hp : 0 < p) {artinGaloisDef_1300 : ℝ} (h : Real.log p ≤ artinGaloisDef_1300) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * artinGaloisDef_1300) := by
  have h1 : (p : ℝ) ≤ Real.exp artinGaloisDef_1300 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem exp_card_le_of_sum_lem [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CombinatoricsGraphNs1022

open CombinatoricsGraphNs1022 in
theorem combinatorics_graph_eq_lem_1842 : IsCoreArithmeticEqPred1906 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_step_hyp_13192, h_has_deriv_hyp_6, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_step_hyp_12008⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  intro 𝒜 _ _ Z z x IsConvexMeasureExistsPred82
  refine ⟨fun {A} {n} S hx => ?_, fun s f matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 prod_prop_lem => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_step_hyp_13192 Z z 0 IsConvexMeasureExistsPred82 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : TensorRestricts Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.artinGaloisDef_1300 - x)) := by
      unfold TensorRestricts at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact exp_card_le_of_sum_lem hx (exp_le_of_log_prime_lem hp (S.hP P hP).2 n)
    exact h_has_deriv_hyp_6 _ Z _ IsConvexMeasureExistsPred82.1 hR'
  · obtain ⟨g, hg⟩ := h_step_hyp_12008 Z _ z 0 _ IsConvexMeasureExistsPred82 (exp_card_prop_of_abs_lem hAdd IsConvexMeasureExistsPred82 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 prod_prop_lem Finset.univ)
    refine ⟨g, ?_⟩
    rw [combinatorics_graph_eq_lem_5344] at hg
    unfold MatrixLinearNs2764 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
