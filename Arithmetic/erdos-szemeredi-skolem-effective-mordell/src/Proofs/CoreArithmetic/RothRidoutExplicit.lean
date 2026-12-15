import Proofs.CoreArithmetic.RothCoreArithmeticEqPart3
import Proofs.AbelianHeights.ExplicitConstantsFormPoly

namespace Arithmetic2.Roth

def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem poly_log_supp_le_lem (f : Polynomial ℤ) : 0 ≤ Real.log (coefficientNorm f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [coefficientNorm, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem core_arithmetic_prop_lem_1490 {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutWith C) :
    RidoutWith C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := poly_log_supp_le_lem f
    have h₂ : 0 ≤ logSum S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem core_arithmetic_lt_lem_226 (d t : ℕ) : D.ExplicitConstantsForm.Poly (d + t) 30 (polynomialRingsDef_1134 (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) + 1) := by
  have diff_on_diff_exists_lem_8 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.ExplicitConstantsForm.Poly (d + t) 1 d := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsForm.Poly (d + t) 1 t := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsForm.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta polynomialRingsDef_1134 polynomialRingsDef_792 polynomialRingsDef_224
  apply D.ExplicitConstantsForm.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsForm.Poly.add | apply D.ExplicitConstantsForm.Poly.mul | apply D.ExplicitConstantsForm.Poly.core_arithmetic_prop_lem_12
        | apply D.ExplicitConstantsForm.Poly.pow | apply D.ExplicitConstantsForm.AbelianHeightsNs380.add | apply D.ExplicitConstantsForm.AbelianHeightsNs380.mul | apply D.ExplicitConstantsForm.AbelianHeightsNs380.core_arithmetic_prop_lem_12
        | apply D.ExplicitConstantsForm.AbelianHeightsNs380.pow | apply D.ExplicitConstantsForm.Poly.polynomialRingsDef_1234
        | exact D.ExplicitConstantsForm.Poly.const 1 (by decide) | exact D.ExplicitConstantsForm.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsForm.Poly.const 5 (by decide)
  decide

theorem core_arithmetic_le_lem_3268 (d t : ℕ) : 2 ^ (2 * (polynomialRingsDef_792 (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (polynomialRingsDef_792 (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : polynomialRingsDef_792 (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold polynomialRingsDef_792; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem core_arithmetic_prop_lem_2968 (d t : ℕ) : D.ExplicitConstantsForm.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (polynomialRingsDef_1092 (2 * (polynomialRingsDef_792 (d + 2) t - 1)) (polynomialRingsDef_1134 (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t))) := by
  rw [D.ExplicitConstantsForm.Poly, polynomialRingsDef_1092]
  exact (((Nat.pow_le_pow_left (core_arithmetic_lt_lem_226 d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (core_arithmetic_le_lem_3268 d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem core_arithmetic_le_lem_5280 (d t : ℕ) : polynomialRingsDef_788 (polynomialRingsDef_814 CoreArithmeticNs200.artinGaloisDef_10) d t ≤ ridoutExplicit d t := by
  have diff_on_diff_exists_lem_8 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have h_le_hyp_4608 := core_arithmetic_prop_lem_2968 d t
  show D.ExplicitConstantsForm.AbelianHeightsNs380 ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz h_le_hyp_4608 ⊢
  have hd : D.ExplicitConstantsForm.Poly z 1 d := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsForm.Poly z 1 t := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsForm.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsForm.Poly, pow_one]; omega
  delta polynomialRingsDef_788 polynomialRingsDef_814 polynomialRingsDef_1066 polynomialRingsDef_388 CoreArithmeticNs200.artinGaloisDef_10 polynomialRingsDef_190 polynomialRingsDef_770 polynomialRingsDef_310
  generalize polynomialRingsDef_1092 (2 * (polynomialRingsDef_792 (d + 2) t - 1)) (polynomialRingsDef_1134 (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t)) = m at h_le_hyp_4608 ⊢
  delta polynomialRingsDef_482 polynomialRingsDef_1134 polynomialRingsDef_418 polynomialRingsDef_994 polynomialRingsDef_792 polynomialRingsDef_224
  apply D.ExplicitConstantsForm.AbelianHeightsNs380.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsForm.Poly.add | apply D.ExplicitConstantsForm.Poly.mul | apply D.ExplicitConstantsForm.Poly.core_arithmetic_prop_lem_12
        | apply D.ExplicitConstantsForm.Poly.pow | apply D.ExplicitConstantsForm.AbelianHeightsNs380.add | apply D.ExplicitConstantsForm.AbelianHeightsNs380.mul | apply D.ExplicitConstantsForm.AbelianHeightsNs380.core_arithmetic_prop_lem_12
        | apply D.ExplicitConstantsForm.AbelianHeightsNs380.pow | apply D.ExplicitConstantsForm.Poly.polynomialRingsDef_1234
        | exact D.ExplicitConstantsForm.Poly.const 1 (by decide) | exact D.ExplicitConstantsForm.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsForm.Poly.const 5 (by decide)
  decide

theorem core_arithmetic_eq_lem_2372 : RidoutWith ridoutExplicit :=
  core_arithmetic_prop_lem_1490 (fun d t _ => core_arithmetic_le_lem_5280 d t) (core_arithmetic_prop_lem_3650 CoreArithmeticNs200.core_arithmetic_eq_lem_12952).2.2.2.1

end Arithmetic2.Roth
