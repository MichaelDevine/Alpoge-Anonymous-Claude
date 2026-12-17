import Proofs.Galois.GaloisIntermediateFieldValuation6

noncomputable section

namespace aux_sym_5167.AuxNs6291.GaloisIntermediateFieldNs

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem of_nnreal_lem_235 {N N' : AuxNs345 L t} (hle : N.1 ≤ N'.1) {ν : aux_sym_3292 L t → V → ℝ≥0} {e : Fin r → V}
    (hR : aux_sym_309 N ν e) : aux_sym_309 N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem aux_mem_lem_23 {N N' : AuxNs345 L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sum_eq_lem_737 (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_of_nnreal_lem_10 {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {e : Fin r → V} (hR : aux_sym_309 N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : aux_sym_3292 L t} (hm : b.AuxNs3684 γ b') (G : Fin r → Fin r → Ω)
    (h_step_2341 : AuxNs3290 b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    AuxNs3290 b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [sum_eq_lem_737]
  simp only [hsum]
  rw [← hR γ b b' hm, ← sum_eq_lem_737, h_step_2341]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end aux_sym_5167.AuxNs6291.GaloisIntermediateFieldNs

namespace aux_sym_5167.AuxNs6291

open IntermediateField

theorem aux_lem_1677 : auxDef_11093 := by
  intro _ h_step_41999 _ h_step_6052 h_step_50009 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := h_step_41999 L Ω t hB
  obtain ⟨-, -, -, h_step_7740⟩ := h_step_6052 L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ h_step_7740
  have hD : ∀ b : aux_sym_3292 L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      AuxNs3290 b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => h_step_50009 L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg h_step_2341 using hD
  obtain ⟨N', hle, hmem, h_step_50758⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, GaloisIntermediateFieldNs.of_nnreal_lem_235 hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', h_step_44515⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' h_step_44515
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => GaloisIntermediateFieldNs.aux_mem_lem_23 h_step_50758 γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine GaloisIntermediateFieldNs.sum_of_nnreal_lem_10 hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using h_step_2341 b'

end aux_sym_5167.AuxNs6291
