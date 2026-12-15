module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D PolynomialRingsNs2078 : Type} [Fintype D] [Fintype PolynomialRingsNs2078]

def core_arithmetic_mem_lem_2 (b : Bool) (p : Fin 5) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : ArtinGaloisNs636 D PolynomialRingsNs2078 :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma core_arithmetic_lt_lem_746 (b p) : Function.Involutive (core_arithmetic_mem_lem_2 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev PolynomialRingsNs654 := (ℕ × ℕ) × (Bool → ℕ)
def complexAnalyticDef_134 (s : ℕ × ℕ) := min s.1 s.2 / 4
def IsSumLtPred (b : Bool) (s : PolynomialRingsNs654) : Fin 5 → ℕ :=
  ![complexAnalyticDef_134 s.1 * 4, complexAnalyticDef_134 s.1 * 4, s.2 (!b), s.1.1 - complexAnalyticDef_134 s.1 * 4, s.1.2 - complexAnalyticDef_134 s.1 * 4]
def sumDef_28 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else IsSumLtPred b (μ (core_arithmetic_mem_lem_2 b p g)) p : ℕ) : ℝ)
def sumDef_256 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) : ℝ := ∑ g, sumDef_28 μ b g ^ 2
def opt (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) : Bool := decide (sumDef_256 μ true < sumDef_256 μ false)
lemma core_arithmetic_le_lem_1148 (s : ℕ × ℕ) : complexAnalyticDef_134 s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma core_arithmetic_le_lem_6054 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) : sumDef_256 μ (opt μ) ≤ sumDef_256 μ b := by
  by_cases h : sumDef_256 μ true < sumDef_256 μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma core_arithmetic_le_lem_226 {c J w s : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg matrix_eq_zero_lem_168 (sub_nonneg.2 hc), mul_nonneg matrix_eq_zero_lem_168 hw, mul_nonneg matrix_eq_zero_lem_168 hs,
    mul_nonneg (matrix_eq_zero_lem_168.trans hc) matrix_eq_zero_lem_168, mul_nonneg (matrix_eq_zero_lem_168.trans hc) hw, mul_nonneg (matrix_eq_zero_lem_168.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma sum_le_lem_1352 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) :
    4 * sumDef_256 μ true ≤ ∑ g, 17 / 2 * ((IsSumLtPred true (μ g) 1 : ℝ) ^ 2 +
      ((IsSumLtPred true (μ g) 2 : ℝ) ^ 2 + 16 * (IsSumLtPred true (μ g) 3 : ℝ) ^ 2) +
      16 * (IsSumLtPred true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [sumDef_256, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (IsSumLtPred true (μ g) 1) (IsSumLtPred true (μ (core_arithmetic_mem_lem_2 true 2 g)) 2)
    (IsSumLtPred true (μ (core_arithmetic_mem_lem_2 true 3 g)) 3) (IsSumLtPred true (μ (core_arithmetic_mem_lem_2 true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [sumDef_28, Fin.sum_univ_five, sd, core_arithmetic_mem_lem_2]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (core_arithmetic_lt_lem_746 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078) true p).bijective.sum_comp
        fun g => (IsSumLtPred true (μ g) p : ℝ) ^ 2]
lemma sum_le_lem_1490 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654)
    (h : ∀ g, ∃ J : ℕ, J ≤ complexAnalyticDef_134 (μ g).1 ∧ (μ g).2 true + J = 8 * complexAnalyticDef_134 (μ g).1 ∧
    (μ g).2 false = 3 * complexAnalyticDef_134 (μ g).1 + 5 * J) : sumDef_256 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by
  have linear_recurrence_eq_lem_500 : 316 * sumDef_256 μ false + 4 * sumDef_256 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (sum_le_lem_1352 μ)).trans ?_
    rw [sumDef_256, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, matrix_eq_zero_lem_168, h1, h2⟩ := h g
    have := core_arithmetic_le_lem_226 (c := complexAnalyticDef_134 (μ g).1) (J := J) (w := ((μ g).1.1 - complexAnalyticDef_134 (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - complexAnalyticDef_134 (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast matrix_eq_zero_lem_168) (by positivity)
      (by positivity) (by unfold complexAnalyticDef_134; norm_cast; omega)
    simp [sumDef_28, Fin.sum_univ_five, sd, IsSumLtPred, core_arithmetic_mem_lem_2, h2, show (μ g).2 true = 8 * complexAnalyticDef_134 (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * complexAnalyticDef_134 (μ g).1),
      Nat.cast_sub ((core_arithmetic_le_lem_1148 (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((core_arithmetic_le_lem_1148 (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at linear_recurrence_eq_lem_500
  linarith [core_arithmetic_le_lem_6054 μ true, core_arithmetic_le_lem_6054 μ false, (by positivity : (0 : ℝ) ≤ card (ArtinGaloisNs636 D PolynomialRingsNs2078))]
def IsCoreArithmeticLePred502 (s : PolynomialRingsNs654) (f : ℕ) : PolynomialRingsNs654 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma core_arithmetic_le_lem_2134 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (f : ArtinGaloisNs636 D PolynomialRingsNs2078 → ℕ) (b g) :
    sumDef_28 μ b g ≤ sumDef_28 (fun g => IsCoreArithmeticLePred502 (μ g) (f g)) b g + 5 * f (core_arithmetic_mem_lem_2 b 2 g) := by
  unfold sumDef_28
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, IsSumLtPred, IsCoreArithmeticLePred502] <;> omega
lemma core_arithmetic_le_lem_3400 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma sum_le_lem_1522 {δ : ℝ} (hδ : 0 < δ) (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (f : ArtinGaloisNs636 D PolynomialRingsNs2078 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ complexAnalyticDef_134 (μ g).1 ∧ (μ g).2 true + J = 8 * complexAnalyticDef_134 (μ g).1 ∧
      (μ g).2 false = 3 * complexAnalyticDef_134 (μ g).1 + 5 * J + 5 * f g) : sumDef_256 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have linear_recurrence_eq_lem_486 := sum_le_lem_1490 (fun g => IsCoreArithmeticLePred502 (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [IsCoreArithmeticLePred502, cond_false]; omega⟩
  have linear_recurrence_eq_lem_500 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (core_arithmetic_le_lem_2134 μ f (opt fun g => IsCoreArithmeticLePred502 (μ g) (f g)) g) 2).trans
    (core_arithmetic_le_lem_3400 hδ)
  have linear_recurrence_eq_lem_320 := core_arithmetic_le_lem_6054 μ (opt fun g => IsCoreArithmeticLePred502 (μ g) (f g))
  simp only [sumDef_256, IsCoreArithmeticLePred502, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (core_arithmetic_lt_lem_746 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
  nlinarith [linear_recurrence_eq_lem_500, mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
