module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq6
public import Proofs.IntermediateField.IntermediateFieldPolyTraceInjective

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem aux_mem_lem_2063 {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem AuxNs19.trace {u : K} (hu : η.AuxNs19 u) :
    η.AuxNs19 (Algebra.trace F⟮η.T⟯ K u : K) :=
  trace_of_subring_lem (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => aux_mem_lem_2063 ha) hu

private theorem aeval_eq_of_poly_lem_18 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem AuxNs19.aux_sym_4869 {u : K} (hu : η.AuxNs19 u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.polyTraceDef u) := by
  
  exact (aeval_eq_lem_32 hu.trace).symm

theorem eq_of_poly_trace_lem {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.polyTraceDef u = Q := by
  
  rw [polyTraceDef, h, aeval_eq_of_poly_lem_67]

theorem AuxNs314.poly_le_lem_68 {D : ℕ} {u : K} (hu : η.AuxNs314 D u) :
    (η.polyTraceDef u).natDegree ≤ D := by
  
  refine poly_le_of_aeval_lem_6 (η := η) ⟨?_, ?_⟩
  · rw [aeval_eq_of_poly_lem_18, ← hu.1.aux_sym_4869]; exact hu.1.trace
  rw [aeval_eq_of_poly_lem_18, ← hu.1.aux_sym_4869]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := trace_of_subring_lem _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem aux_eq_lem_7544 {u w : K} (hu : η.AuxNs19 u) (hw : η.AuxNs19 w) :
    η.polyTraceDef (u + w) = η.polyTraceDef u + η.polyTraceDef w := by
  
  apply eq_of_poly_trace_lem
  rw [map_add, hu.aux_sym_4869, hw.aux_sym_4869, map_add]

theorem aeval_eq_of_poly_lem_8 {u : K} (hu : η.AuxNs19 u) (Q : F[X]) :
    η.polyTraceDef (aeval η.T Q * u) = Q * η.polyTraceDef u := by
  
  apply eq_of_poly_trace_lem
  rw [aeval_eq_of_poly_lem_18, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.aux_sym_4869, smul_eq_mul, map_mul]

theorem aux_eq_lem_1512 {u : K} (hu : η.AuxNs19 u) (c : F) : η.polyTraceDef (c • u) = c • η.polyTraceDef u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, aeval_eq_of_poly_lem_8 hu, smul_eq_C_mul]

theorem sum_eq_of_finset_lem_60 {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.AuxNs19 (u i)) :
    η.polyTraceDef (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.polyTraceDef (u i) := by
  
  apply eq_of_poly_trace_lem
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).aux_sym_4869, map_smul]

theorem finset_card_eq_lem_40 {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.AuxNs19 (u a)) {w : K}
    (hw : η.AuxNs19 w) (j : ℕ) :
    η.polyTraceDef (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.polyTraceDef (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, sum_eq_of_finset_lem_60]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end aux_sym_5167.aux_sym_3096
