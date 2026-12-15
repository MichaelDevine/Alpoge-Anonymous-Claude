module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IntermediateField
open scoped Classical

namespace ArtinGaloisNs180

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def combinatorics_graph_eq_of_finrank_lem : Corollaries.SchemesCurvesStruct92 W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem artin_galois_iff_lem_780 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries.SchemesCurvesStruct92 W) : schemesCurvesDef_452 W σ T = T ↔ ∀ a ∈ combinatorics_graph_eq_of_finrank_lem W T, σ a = a := by
  cases T with
  | zero => simp [combinatorics_graph_eq_of_finrank_lem]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [combinatorics_graph_eq_of_finrank_lem, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem artin_galois_mem_lem_844 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries.SchemesCurvesStruct92 W) (a : AlgebraicClosure F) (ha : a ∈ combinatorics_graph_eq_of_finrank_lem W T) :
    σ a ∈ combinatorics_graph_eq_of_finrank_lem W (schemesCurvesDef_452 W σ T) := by
  cases T with
  | zero => simp [combinatorics_graph_eq_of_finrank_lem] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [combinatorics_graph_eq_of_finrank_lem, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end ArtinGaloisNs180

open ArtinGaloisNs180 in
theorem artin_galois_eq_lem_1356 : ArtinGaloisNs180 := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => combinatorics_graph_eq_of_finrank_lem W (e v)) with h_step_hyp_43226
  have hS : ∀ a, a ∈ S ↔ ∃ T : Corollaries.SchemesCurvesStruct92 W, p • T = 0 ∧ a ∈ combinatorics_graph_eq_of_finrank_lem W T := by
    intro a
    simp only [h_step_hyp_43226, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, core_arithmetic_eq_lem_15176⟩
      refine ⟨e v, ?_, core_arithmetic_eq_lem_15176⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, h_step_hyp_25766⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨schemesCurvesDef_452 W σ T, ?_, artin_galois_mem_lem_844 W σ T a h_step_hyp_25766⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [artin_galois_iff_lem_780]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (artin_galois_iff_lem_780 W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end Arithmetic2.Variants.MatrixLinearNs12
