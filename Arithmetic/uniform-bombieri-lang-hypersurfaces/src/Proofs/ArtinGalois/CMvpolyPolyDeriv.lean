import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.CSubmoduleLe24

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs2304.C
open IntermediateField Set Module Submodule Filter

theorem mvpoly_poly_deriv_eq_lem_24 (artin_galois_eq_lem_1986 : UniformPoints2.C.IsSubmoduleExistsPred46) (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) : UniformPoints2.C.FinrankSubmoduleStruct2 := by
  intro k K _ _ _ _ fg g n e U τ core_arithmetic_eq_lem_4108 _ g1 t0 matrix_linear_eq_lem_6810 h
  refine log_card_sum_le_lem matrix_linear_mem_lem_244 (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 matrix_linear_eq_lem_6810 h (fun F _ _ _ _ d deriv_norm_integral_le_lem_2 g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((matrix_linear_mem_lem_244 k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : UniformBounds.ArtinGaloisNs F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := core_arithmetic_eq_lem_4108
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, ideal_zmod_eventually_lem, T, MatrixLinearNs2180, j', mvpolyPolyDef_950, N, cn, b, l⟩ := artin_galois_eq_lem_1986 F K f1 g d e d0 _ f2 (UniformBounds.ArtinGaloisNs476.abs_exists_lem_222 g1 subset_span)
    have IsCardProdExistsPred12 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ideal_zmod_eventually_lem.ne'
    refine ⟨F', ne, g', j, ideal_zmod_eventually_lem, T / j, by positivity, ?_, j * j', Nat.mul_pos ideal_zmod_eventually_lem mvpolyPolyDef_950, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos MatrixLinearNs2180 mvpolyPolyDef_950).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, submodule_le_lem_24, UniformBounds.artinGaloisDef_56, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ IsCardProdExistsPred12, UniformBounds.artinGaloisDef_56, UniformBounds.artinGaloisDef_56]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ IsCardProdExistsPred12]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, UniformBounds.artinGaloisDef_56, span_eq]
end UniformPoints2.ArtinGaloisNs2304.C
