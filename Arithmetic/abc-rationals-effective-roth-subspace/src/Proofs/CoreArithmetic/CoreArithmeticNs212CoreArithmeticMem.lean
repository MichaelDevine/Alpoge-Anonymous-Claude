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
lemma core_arithmetic_lt_lem_746 (b p) : Function.Involutive (core_arithmetic_mem_lem_2 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev PolynomialRingsNs654 := (ℕ × ℕ) × (Bool → ℕ)
def complexAnalyticDef_134 (s : ℕ × ℕ) := min s.1 s.2 / 4
def IsSumLtPred (b : Bool) (s : PolynomialRingsNs654) : Fin 5 → ℕ := ![complexAnalyticDef_134 s.1 * 4, complexAnalyticDef_134 s.1 * 4, s.2 (!b), s.1.1 - complexAnalyticDef_134 s.1 * 4, s.1.2 - complexAnalyticDef_134 s.1 * 4]
def sumDef_28 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else IsSumLtPred b (μ (core_arithmetic_mem_lem_2 b p g)) p : ℕ) : ℝ)
def sumDef_256 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) : ℝ := ∑ g, sumDef_28 μ b g ^ 2
def opt (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) : Bool := decide (sumDef_256 μ true < sumDef_256 μ false)
lemma core_arithmetic_le_lem_1148 (s : ℕ × ℕ) : complexAnalyticDef_134 s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma core_arithmetic_le_lem_6054 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) : sumDef_256 μ (opt μ) ≤ sumDef_256 μ b := by
  by_cases h : sumDef_256 μ true < sumDef_256 μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma core_arithmetic_le_lem_226 {c J w s : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg matrix_eq_zero_lem_168 (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg matrix_eq_zero_lem_168 (sub_nonneg.2 hc), mul_nonneg matrix_eq_zero_lem_168 h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 matrix_eq_zero_lem_168, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma sum_le_lem_1352 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) : 4 * sumDef_256 μ true ≤ ∑ g, 17 / 2 * ((IsSumLtPred true (μ g) 1 : ℝ) ^ 2 +
    ((IsSumLtPred true (μ g) 2 : ℝ) ^ 2 + 16 * (IsSumLtPred true (μ g) 3 : ℝ) ^ 2) + 16 * (IsSumLtPred true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (core_arithmetic_lt_lem_746 true 2).bijective.sum_comp (fun g => _ + _),
    ← (core_arithmetic_lt_lem_746 true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, sumDef_256, sumDef_28]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, core_arithmetic_mem_lem_2]
  generalize (IsSumLtPred _ _ 1 : ℝ) = x, (IsSumLtPred _ _ 2 : ℝ) = y, (IsSumLtPred _ _ 3 : ℝ) = u, (IsSumLtPred _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma sum_le_lem_1490 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (h : ∀ g, ∃ J : ℕ, J ≤ complexAnalyticDef_134 (μ g).1 ∧ (μ g).2 true + J = 8 * complexAnalyticDef_134 (μ g).1 ∧
    (μ g).2 false = 3 * complexAnalyticDef_134 (μ g).1 + 5 * J) : sumDef_256 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by
  have h2 : 316 * sumDef_256 μ false + 4 * sumDef_256 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (sum_le_lem_1352 μ) _).trans ?_
    rw [sumDef_256, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := h g
    have h_eq_hyp_770 : ((μ g).2 true : ℝ) = 8 * complexAnalyticDef_134 (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast core_arithmetic_eq_lem_9840
    have linear_recurrence_eq_lem_486 := core_arithmetic_le_lem_1148 (μ g).1
    have linear_recurrence_eq_lem_500 : min _ _ < complexAnalyticDef_134 (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [sumDef_28, Fin.sum_univ_five, sd, core_arithmetic_mem_lem_2, IsSumLtPred, h_eq_hyp_770, prop_fld_68]
    generalize complexAnalyticDef_134 (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [core_arithmetic_le_lem_226 J.cast_nonneg (Nat.cast_le.2 mvpolyPolyDef_950) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by positivity
  linarith [core_arithmetic_le_lem_6054 μ false, core_arithmetic_le_lem_6054 μ true]

def IsCoreArithmeticLePred502 (s : PolynomialRingsNs654) (f : ℕ) : PolynomialRingsNs654 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma core_arithmetic_le_lem_2134 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (f : ArtinGaloisNs636 D PolynomialRingsNs2078 → ℕ) (b g) :
    sumDef_28 μ b g ≤ sumDef_28 (fun g => IsCoreArithmeticLePred502 (μ g) (f g)) b g + 5 * f (core_arithmetic_mem_lem_2 b 2 g) := by
  unfold sumDef_28
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, IsSumLtPred, IsCoreArithmeticLePred502] <;> omega
lemma core_arithmetic_le_lem_3400 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma sum_le_lem_1522 {δ : ℝ} (hδ : 0 < δ) (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (f : ArtinGaloisNs636 D PolynomialRingsNs2078 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ complexAnalyticDef_134 (μ g).1 ∧ (μ g).2 true + J = 8 * complexAnalyticDef_134 (μ g).1 ∧
      (μ g).2 false = 3 * complexAnalyticDef_134 (μ g).1 + 5 * J + 5 * f g) : sumDef_256 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654, μ' = fun g => IsCoreArithmeticLePred502 (μ g) (f g) := ⟨_, rfl⟩
  have h1 := sum_le_lem_1490 μ' fun g => by
    obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := h g
    exact ⟨J, by simpa [hμ', IsCoreArithmeticLePred502] using mvpolyPolyDef_950, by simpa [hμ', IsCoreArithmeticLePred502] using core_arithmetic_eq_lem_9840, by simp [hμ', IsCoreArithmeticLePred502, prop_fld_68]⟩
  have h2 : sumDef_256 μ (opt μ') ≤ (1 + δ) * sumDef_256 μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (core_arithmetic_lt_lem_746 (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [sumDef_256, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ core_arithmetic_le_lem_2134 μ f _ g) 2) ((core_arithmetic_le_lem_3400 hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [core_arithmetic_le_lem_6054 μ (opt μ')]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
