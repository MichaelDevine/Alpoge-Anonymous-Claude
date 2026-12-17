import Proofs.General.AuxDefs32
import Proofs.IntermediateField.IntermediateFieldPolyFinrank9

noncomputable section
namespace aux_sym_5167.AuxNs99
open Polynomial IntermediateField Module AuxNs1427
open scoped Polynomial.Bivariate

theorem aux_lem_8095 (_h : AuxStruct135) : polyRingHomAlgHomDef_13 := by
  unfold polyRingHomAlgHomDef_13 auxDef_5598
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := aux_sym_5469.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := aux_sym_5469.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (finrank_lt_lem_2 c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨aux_iff_lem_35 c hc.tr hc.monic hc.degree hc.root hc.top,
    ne_zero_of_poly_finrank_lem c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => iff_of_subring_lem_5 hst (aux_mem_lem_1421 c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := aux_lem_21468 c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, aux_sym_5469.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact aux_mem_lem_1421 c (aux_sym_5469.2 hp)
  · intro R' _ _ hR
    apply ring_hom_alg_hom_eq_lem_4 R R' hR
    have hA : AuxNs2553 R R' hR {c.φ, c.z} := of_lin_indep_alg_hom_lem_3 R R' hR _ (mono c) (fun p => aux_mem_lem_1332 c p)
      (fun y hy => poly_alg_hom_eq_of_subring_lem c hc.monic hc.root hG n0 hy) (lin_indep_of_poly_finrank_lem c hc.tr hc.monic hc.degree hc.root hc.top)
    exact aux_lem_21749 R R' hR (aux_lem_3770 le_rfl hst) hA (aux_mem_lem_1421 c hh) hc.ne (aux_sym_6336 hinv)
      (fun y hy => (iff_of_subring_lem_5 hst (aux_mem_lem_1421 c hh) hc.ne hinv ht y).1 hy)

end aux_sym_5167.AuxNs99
