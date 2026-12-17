module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open Polynomial IntermediateField AuxNs3019.AuxNs6255

private theorem alg_hom_eq_of_poly_lem_4 {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (auxDef_7241 φ t y) = auxDef_7241 φ (algebraMap K E t) (algebraMap K E y) := by
  unfold auxDef_7241
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem submodule_mem_lem_11 {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem aux_lem_11331 : auxDef_5881 := by
  intro h_step_26873 hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG h_step_49339 h_step_27410 hr aux_sym_4352
  obtain ⟨aux_sym_6778, aux_sym_2720⟩ := h_step_26873 k K E G t y _ r n hG h_step_49339.1 hr aux_sym_4352
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have h_step_41509 : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => aux_sym_6778 ⟨_, leadingCoeff_ne_zero.2 h_step_41509, h⟩
  have ht : t' ≠ 0 := fun h => aux_sym_6778 (by rw [h]; exact isAlgebraic_zero)
  have h_step_49846 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have aux_sym_5102 : auxDef_7241 G t' y' = 0 := by
    rw [← alg_hom_eq_of_poly_lem_4, show auxDef_7241 G t y = 0 from hG.root, map_zero]
  rw [alg_hom_eq_of_poly_lem_4] at aux_sym_4352
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) aux_sym_6778
    (eq_top_iff.2 <| aux_sym_2720 ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_step_41509 h_step_49339 h_step_27410 aux_sym_5102 aux_sym_4352 p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_step_41509 h_step_49339 h_step_27410 aux_sym_5102 aux_sym_4352 p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine submodule_mem_lem_11 (pow_mem h_step_49846 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end AuxNs3019.AuxNs4487
