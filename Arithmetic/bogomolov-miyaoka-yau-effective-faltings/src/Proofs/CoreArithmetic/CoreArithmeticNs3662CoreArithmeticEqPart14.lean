import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_5798 : IsArtinGaloisEqPred1092 := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 matrix_linear_exists_lem_1318 h_step_hyp_3184 hu core_arithmetic_eq_lem_15176 hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu core_arithmetic_eq_lem_15176 ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 matrix_linear_exists_lem_1318
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases h_step_hyp_3184 P with h | h
    · have abs_sum_le_lem_246 : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.sum_prod_ne_zero_lem_10 hM (neg_ne_zero.mpr abs_sum_le_lem_246) hs0, P.artin_galois_eq_lem_102 hM]
      have := (core_arithmetic_eq_lem_15176 P).resolve_left abs_sum_le_lem_246
      omega
    · rw [P.sum_prod_ne_zero_lem_10 hM hu0 matrix_linear_exists_lem_1318]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end Arithmetic2.CoreArithmeticNs3662
