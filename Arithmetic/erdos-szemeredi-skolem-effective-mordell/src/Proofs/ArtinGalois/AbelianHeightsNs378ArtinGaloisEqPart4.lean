module
public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial IntermediateField Corollaries.Curves

private theorem artin_galois_eq_lem_2370 {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (mvpolyPolyDef_778 φ t y) = mvpolyPolyDef_778 φ (algebraMap K E t) (algebraMap K E y) := by
  unfold mvpolyPolyDef_778
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem submodule_mem_lem_88 {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem artin_galois_eq_lem_3478 : IsArtinGaloisEqPred948 := by
  intro h_mem_hyp_2074 hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG h_step_hyp_55716 h_step_hyp_31066 hr norm_le_lem_480
  obtain ⟨matrix_linear_mem_lem_1702, mvpoly_poly_submodule_exists_lem_6⟩ := h_mem_hyp_2074 k K E G t y _ r n hG h_step_hyp_55716.1 hr norm_le_lem_480
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have h_ne_zero_hyp_1506 : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => matrix_linear_mem_lem_1702 ⟨_, leadingCoeff_ne_zero.2 h_ne_zero_hyp_1506, h⟩
  have ht : t' ≠ 0 := fun h => matrix_linear_mem_lem_1702 (by rw [h]; exact isAlgebraic_zero)
  have h_mem_hyp_3884 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : mvpolyPolyDef_778 G t' y' = 0 := by
    rw [← artin_galois_eq_lem_2370, show mvpolyPolyDef_778 G t y = 0 from hG.root, map_zero]
  rw [artin_galois_eq_lem_2370] at norm_le_lem_480
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) matrix_linear_mem_lem_1702
    (eq_top_iff.2 <| mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_ne_zero_hyp_1506 h_step_hyp_55716 h_step_hyp_31066 witt_subspace_prop_of_mvpoly_poly_lem_138 norm_le_lem_480 p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_ne_zero_hyp_1506 h_step_hyp_55716 h_step_hyp_31066 witt_subspace_prop_of_mvpoly_poly_lem_138 norm_le_lem_480 p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine submodule_mem_lem_88 (pow_mem h_mem_hyp_3884 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end Corollaries.AbelianHeightsNs378
