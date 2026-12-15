import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs234

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem artin_galois_prop_lem_1560 {N N' : CoreArithmeticNs172 L t} (hle : N.1 ≤ N'.1) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {e : Fin r → V}
    (hR : WittSubspaceNs60 N ν e) : WittSubspaceNs60 N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem matrix_linear_mem_of_mvpoly_poly_lem {N N' : CoreArithmeticNs172 L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sum_eq_of_matrix_lem_252 (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_eq_lem_2376 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {e : Fin r → V} (hR : WittSubspaceNs60 N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : ArtinGaloisDefsNs6 L t} (hm : b.ConvexMeasureNs1152 γ b') (G : Fin r → Fin r → Ω)
    (h_step_hyp_2712 : MatrixLinearNs1310 b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    MatrixLinearNs1310 b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [sum_eq_of_matrix_lem_252]
  simp only [hsum]
  rw [← hR γ b b' hm, ← sum_eq_of_matrix_lem_252, h_step_hyp_2712]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs234

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField

theorem artin_galois_eq_lem_488 : IsArtinGaloisEqPred1726 := by
  intro _ h_eq_hyp_7338 _ h_step_hyp_6928 h_step_hyp_56510 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := h_eq_hyp_7338 L Ω t hB
  obtain ⟨-, -, -, h_coeff_nat_deg_eq_hyp⟩ := h_step_hyp_6928 L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ h_coeff_nat_deg_eq_hyp
  have hD : ∀ b : ArtinGaloisDefsNs6 L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      MatrixLinearNs1310 b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => h_step_hyp_56510 L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg h_step_hyp_2712 using hD
  obtain ⟨N', hle, hmem, h_eq_hyp_8870⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, ArtinGaloisNs234.artin_galois_prop_lem_1560 hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', h_step_hyp_50286⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' h_step_hyp_50286
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => ArtinGaloisNs234.matrix_linear_mem_of_mvpoly_poly_lem h_eq_hyp_8870 γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine ArtinGaloisNs234.sum_eq_lem_2376 hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using h_step_hyp_2712 b'

end Arithmetic2.CoreArithmeticNs3662
