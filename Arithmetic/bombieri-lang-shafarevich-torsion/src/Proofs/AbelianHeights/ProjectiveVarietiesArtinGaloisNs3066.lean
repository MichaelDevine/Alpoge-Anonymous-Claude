import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisHNsHMatrixLinearLe
set_option autoImplicit false

noncomputable section
open MvPolynomial Height
namespace ProjectiveVarieties

open ArtinGaloisHNs in
theorem ArtinGaloisNs3066 : CoreArithmeticNs14 → ArtinGaloisNs2168 := by
  intro _ K ι _ _ _ x T t
  classical
  choose p q n e using mvpoly_poly_ne_zero_lem_320 t
  choose c hc using matrix_linear_eq_of_mvpoly_poly_lem_12 (ι := ι)
  have u0 : aeval x (∏ w ∈ T, q w) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w
  refine ⟨∏ w ∈ T, q w, ArtinGaloisHNs.core_arithmetic_eq_lem_236 x (∏ w ∈ T, q w), ∑ w ∈ T, (c (p w) + c (q w)), u0, fun w hw => ⟨(∏ w ∈ T.erase w, q w) * p w, 1, ?_⟩,
    fun i => ⟨X i, 0, by simp⟩, ?_, fun F _ _ y h o => ⟨ArtinGaloisHNs.hom h o, ArtinGaloisHNs.ev x y, fun _ => rfl,
      funext fun i => mvpoly_poly_eq_lem_994 h ⟨X i, 1, by simp, by simp, by simp⟩, fun w hw => ?_⟩⟩
  · rw [pow_one, ← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]
  · rintro w ⟨r, m, f⟩ z
    refine ⟨r, ?_, (∏ w ∈ T, q w) ^ m, 0, ?_⟩
    · rw [← f, map_pow]; exact mul_ne_zero (pow_ne_zero _ u0) z
    · rw [← f, pow_zero, map_one, one_mul, mul_div_cancel_right₀ _ z]
  · rw [map_prod] at o
    have o' := Finset.prod_ne_zero_iff.1 o w hw
    rw [mvpoly_poly_eq_lem_994 h ⟨p w, q w, o', e w, mul_div_cancel₀ _ o'⟩]
    refine (log_height_le_lem_26 _ _).trans ((add_le_add (hc (p w) F y) (hc (q w) F y)).trans ?_)
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.single_le_sum (f := fun w => c (p w) + c (q w)) (fun _ _ => Nat.zero_le _) hw))
      (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _))

end ProjectiveVarieties
