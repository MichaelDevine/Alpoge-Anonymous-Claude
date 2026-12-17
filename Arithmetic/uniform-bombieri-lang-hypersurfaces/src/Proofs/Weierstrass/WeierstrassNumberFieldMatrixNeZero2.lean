module
public import Proofs.NumberField.NumberFieldMatrixDetNeZero5
public import Proofs.NumberField.NumberFieldMatrixDet46

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem matrix_det_ne_zero_of_weierstrass_lem (hLP : weierstrassNumberFieldMatrixDef_3) (h_step_35481 : matrixDetTraceDef) {B : ℕ → ℕ}
    (hB : weierstrassNumberFieldFinrankDef_71 B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : weierstrassIntermediateFieldNumberFieldDef W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (aux_sym_4142 : 6 * d < p) (h_step_44554 : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ matrixZmodDef_4 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), aux_sym_7900 w (6 * p * M : L) = 0 →
        0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have aux_sym_8215 : 5 ≤ p := by omega
  have h_step_14594 : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have h_step_8908 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.aux_sym_4103 s a
    rwa [hs] at h
  have h_step_6214 : (f.J a).det ≠ 0 := det_ne_zero_of_matrix_zmod_lem (f.aux_sym_10364 a)
  obtain ⟨⟨K, h_step_6135, hK⟩, Φ, h_step_1457, hΦ, h_step_44128⟩ := h_step_35481 p (f.J a) d (f.aux_sym_10364 a) aux_sym_8215 aux_sym_4142
  by_cases hl : ∃ X, aux_sym_9908 X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, h_step_36059, h_step_14067, h_step_1869, aux_sym_7333, hMp, aux_sym_7472⟩ :=
      hLP B hB F W p d L f a b hW hd hp h_step_44554 hab hl
    refine ⟨Φ.image (Y * ·), M, aux_sym_7333, hMp, (Finset.card_image_le).trans h_step_1457, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero h_step_14067 (hΦ φ hφ).1
      · rw [hY] at h_step_14067 ⊢
        exact zmod_of_matrix_det_lem_2 h_step_36059 h_step_14067 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨h_step_23097, m, hm1, h_step_23904, aux_sym_9897⟩ := aux_sym_7472 w s hw hj hs hsab
      have h_step_38563 : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ h_step_14067) (h_step_14594 s a)
      obtain ⟨φ, hφ, aux_sym_6778⟩ := h_step_44128 (Y.adjugate * f.S s a) m h_step_38563
        (aux_sym_8381 h_step_14067 h_step_1869 (h_step_8908 s hsab)) h_step_23097 hm1 h_step_23904 aux_sym_9897
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [matrix_trace_eq_of_zmod_lem, aux_sym_6778]⟩
  · have hnc : ∀ X, ¬ aux_sym_9908 X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, of_matrix_zmod_lem_15 ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact h_step_14594 s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (h_step_14594 s₀ a) h_step_6135
      · intro w s _ _ _ hsab
        rcases aux_sym_2122 hp2 h_step_6214 hK (h_step_14594 s a) (h_step_8908 s hsab) (h_step_8908 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end AuxNs3019.AuxNs273
