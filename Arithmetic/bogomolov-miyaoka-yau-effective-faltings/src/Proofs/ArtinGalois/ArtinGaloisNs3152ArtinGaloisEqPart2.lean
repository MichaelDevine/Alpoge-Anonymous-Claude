import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_6708 : IsArtinGaloisEqPred532 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.nat_deg_exists_lem u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.matrix_linear_eq_lem_3368 β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.nat_deg_exists_lem (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 c0, ht.1 x hx]
    have h2 : V.v (S.matrix_linear_eq_lem_3368 β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have matrix_det_eq_lem_252 : ∀ a ∈ V.Loc β C, V.v (S.matrix_linear_eq_lem_3368 β).1 a < 1 → V.PolynomialRingsNs2168 β a := fun a ha h =>
    (polynomial_rings_iff_lem_258 hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [core_arithmetic_eq_lem_15978 hb g g' ha]; exact ((polynomial_rings_iff_lem_258 hC).1 (artin_galois_eq_lem_1008 hV h)).2.2⟩
  have abelianHeightsDef_526 := (hV.core_arithmetic_iff_lem_1046 u1.le).1 u1
  have he := (β.2.matrix_linear_iff_lem_570 abelianHeightsDef_526).1 (matrix_det_eq_lem_252 u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, core_arithmetic_eq_lem_20322.le⟩ core_arithmetic_eq_lem_20322).2
  have p2 : 0 < V.v (S.matrix_linear_eq_lem_3368 β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, matrix_linear_eq_zero_lem_1192⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have mvpoly_poly_tot_deg_exists_lem_18 : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, Place.artin_galois_eq_zero_lem_4] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.matrix_linear_eq_lem_3368 β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (matrix_det_eq_lem_252 (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.core_arithmetic_eq_lem_23342 hp u1, hV.abs_sum_le_lem_66 ha.2.1, β.2.matrix_linear_iff_lem_570 (div_ne_zero (pow_ne_zero _ mvpoly_poly_tot_deg_exists_lem_18) abelianHeightsDef_526),
      β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (pow_ne_zero _ mvpoly_poly_tot_deg_exists_lem_18) abelianHeightsDef_526, β.2.artin_galois_eq_lem_18 hC.val_eq_lem_308 mvpoly_poly_tot_deg_exists_lem_18, h1, matrix_linear_eq_zero_lem_1192] at h3
    omega
  · simpa [div_eq_mul_inv] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_prop_lem_1450 hC (ha.1 x hx) e) (x.core_arithmetic_ne_zero_lem_790 hC u0 (hu x hx))

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
