module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetNeZero
public import Proofs.MatrixLinear.ConvexMeasureNs62ZmodMatrixDet

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem matrix_card_exists_of_finrank_prime_lem (hLP : IsFinrankMatrixPrimeExistsPred) (h_le_hyp_9956 : IsMatrixDetPrimeExistsPred) {B : ℕ → ℕ}
    (hB : FinrankStruct136 B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : IsArtinGaloisNeZeroPred4 W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (core_arithmetic_prop_of_abs_lem_6 : 6 * d < p) (h_eq_hyp_7758 : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ IsMatrixZmodMatrixEqZeroPred ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valPrimeSpectrumDef_6 w (6 * p * M : L) = 0 →
        0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have prop_fld_1748 : 5 ≤ p := by omega
  have h_step_hyp_16574 : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have h_disjoint_hyp_10 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.prop_fld_830 s a
    rwa [hs] at h
  have h_eq_hyp_1068 : (f.J a).det ≠ 0 := det_ne_zero_of_matrix_zmod_lem (f.core_arithmetic_eq_lem_24226 a)
  obtain ⟨⟨K, h_det_ne_zero_hyp_10, hK⟩, Φ, h_card_le_hyp_4, hΦ, h_step_hyp_49860⟩ := h_le_hyp_9956 p (f.J a) d (f.core_arithmetic_eq_lem_24226 a) prop_fld_1748 core_arithmetic_prop_of_abs_lem_6
  by_cases hl : ∃ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, h_step_hyp_40824, h_det_hyp_30, h_step_hyp_2166, prop_fld_1538, hMp, core_arithmetic_prop_lem_2620⟩ :=
      hLP B hB F W p d L f a b hW hd hp h_eq_hyp_7758 hab hl
    refine ⟨Φ.image (Y * ·), M, prop_fld_1538, hMp, (Finset.card_image_le).trans h_card_le_hyp_4, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero h_det_hyp_30 (hΦ φ hφ).1
      · rw [hY] at h_det_hyp_30 ⊢
        exact zmod_prop_of_matrix_det_lem_2 h_step_hyp_40824 h_det_hyp_30 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨h_le_hyp_6420, m, hm1, h_finrank_le_hyp_74, mvpoly_poly_supp_mem_lem_114⟩ := core_arithmetic_prop_lem_2620 w s hw hj hs hsab
      have h_det_ne_zero_hyp_40 : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ h_det_hyp_30) (h_step_hyp_16574 s a)
      obtain ⟨φ, hφ, matrix_linear_mem_lem_1702⟩ := h_step_hyp_49860 (Y.adjugate * f.S s a) m h_det_ne_zero_hyp_40
        (core_arithmetic_eq_of_matrix_det_lem_36 h_det_hyp_30 h_step_hyp_2166 (h_disjoint_hyp_10 s hsab)) h_le_hyp_6420 hm1 h_finrank_le_hyp_74 mvpoly_poly_supp_mem_lem_114
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [core_arithmetic_eq_of_matrix_zmod_lem_22, matrix_linear_mem_lem_1702]⟩
  · have hnc : ∀ X, ¬ CoreArithmeticNs3616 X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, matrix_linear_prop_of_matrix_zmod_lem_8 ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact h_step_hyp_16574 s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (h_step_hyp_16574 s₀ a) h_det_ne_zero_hyp_10
      · intro w s _ _ _ hsab
        rcases core_arithmetic_eq_zero_of_matrix_det_lem hp2 h_eq_hyp_1068 hK (h_step_hyp_16574 s a) (h_disjoint_hyp_10 s hsab) (h_disjoint_hyp_10 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end Corollaries.ConvexMeasureNs62
