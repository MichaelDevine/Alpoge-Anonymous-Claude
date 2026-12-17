module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial IntermediateField

namespace AuxNs1016

theorem poly_ring_hom_injective_lem (a : ℚ) : Function.Injective (compRingHom (X + C a) : ℚ[X] →+* ℚ[X]) := by
  intro p q h
  have h' := congrArg (fun r : ℚ[X] => r.comp (X - C a)) h
  simpa [comp_assoc, sub_add_cancel] using h'

theorem poly_eq_lem_202 (G : ℚ[X][X]) (a b : ℚ) : (shift G a b).natDegree = G.natDegree := by
  unfold shift
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map_eq_of_injective (poly_ring_hom_injective_lem a)]

variable {K : Type} [Field K] [Algebra ℚ K]

theorem aux_lem_22710 {t : K} (ht : Transcendental ℚ t) (a : ℚ) :
    Transcendental ℚ (t - algebraMap ℚ K a) := by
  intro h
  apply ht
  simpa using h.add (isAlgebraic_algebraMap (A := K) a)

theorem alg_hom_eq_lem_207 (t : K) (a : ℚ) : ℚ⟮t - algebraMap ℚ K a⟯ = ℚ⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self ℚ t) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self ℚ (t - algebraMap ℚ K a)) (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a⟯ a)
    simpa using this

theorem alg_hom_eq_lem_308 (t y : K) (a b : ℚ) :
    ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ = ℚ⟮t, y⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert t {y})) (IntermediateField.algebraMap_mem _ a),
      sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert_of_mem t rfl)) (IntermediateField.algebraMap_mem _ b)⟩
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert _ _))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ a)
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert_of_mem _ rfl))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ b)

theorem eval_lem_24 (G : ℚ[X][X]) (t y : K) (a b : ℚ) :
    (shift G a b).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom (y - algebraMap ℚ K b) =
      G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  unfold shift
  rw [eval₂_comp, eval₂_map]
  have hy : (X + C (C b) : ℚ[X][X]).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom
      (y - algebraMap ℚ K b) = y := by simp
  have hf : ((aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom.comp (compRingHom (X + C a))) =
      (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext
    · simp
    · simp
  rw [hy, hf]

theorem alg_hom_of_poly_lem_3 {G : ℚ[X][X]} {t y : K} (h : AuxNs3019.AuxNs6255.AuxNs6188 G t y) (a b : ℚ) :
    AuxNs3019.AuxNs6255.AuxNs6188 (shift G a b) (t - algebraMap ℚ K a) (y - algebraMap ℚ K b) where
  transcendental := aux_lem_22710 h.transcendental a
  adjoin_eq := (alg_hom_eq_lem_308 t y a b).trans h.adjoin_eq
  root := (eval_lem_24 G t y a b).trans h.root
  natDegree_pos := (poly_eq_lem_202 G a b).symm ▸ h.natDegree_pos
  natDegree_eq := by rw [poly_eq_lem_202, h.natDegree_eq, alg_hom_eq_lem_207]

end AuxNs1016

open AuxNs1016 in
theorem aux_sym_7107 : AuxNs1016 := by
  rintro G a b g ⟨K, _, _, t, y, hm, hc, hg⟩
  exact ⟨K, _, _, _, _, alg_hom_of_poly_lem_3 hm a b, hc, hg⟩

end aux_sym_5167.AuxNs6785.AuxStruct209
