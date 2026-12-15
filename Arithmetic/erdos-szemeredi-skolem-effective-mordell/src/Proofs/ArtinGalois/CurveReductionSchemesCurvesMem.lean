module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart28
public import Proofs.ArtinGalois.CurveReductionInj130

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem schemes_curves_mem_lem_328 {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem LinearRecurrenceNs.trace {u : K} (hu : η.LinearRecurrenceNs u) :
    η.LinearRecurrenceNs (Algebra.trace F⟮η.T⟯ K u : K) :=
  artin_galois_prop_lem_298 (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => schemes_curves_mem_lem_328 ha) hu

private theorem artin_galois_eq_lem_3400 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem LinearRecurrenceNs.prod_mem_lem_156 {u : K} (hu : η.LinearRecurrenceNs u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.artinGaloisDef_116 u) := by
  
  exact (mvpoly_poly_eq_lem_612 hu.trace).symm

theorem artin_galois_eq_lem_8428 {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.artinGaloisDef_116 u = Q := by
  
  rw [artinGaloisDef_116, h, artin_galois_eq_lem_10562]

theorem MatrixLinearNs102.nat_deg_le_lem_94 {D : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) :
    (η.artinGaloisDef_116 u).natDegree ≤ D := by
  
  refine nat_deg_abs_le_lem_22 (η := η) ⟨?_, ?_⟩
  · rw [artin_galois_eq_lem_3400, ← hu.1.prod_mem_lem_156]; exact hu.1.trace
  rw [artin_galois_eq_lem_3400, ← hu.1.prod_mem_lem_156]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := artin_galois_prop_lem_298 _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem artin_galois_eq_lem_4682 {u w : K} (hu : η.LinearRecurrenceNs u) (hw : η.LinearRecurrenceNs w) :
    η.artinGaloisDef_116 (u + w) = η.artinGaloisDef_116 u + η.artinGaloisDef_116 w := by
  
  apply artin_galois_eq_lem_8428
  rw [map_add, hu.prod_mem_lem_156, hw.prod_mem_lem_156, map_add]

theorem artin_galois_eq_lem_1204 {u : K} (hu : η.LinearRecurrenceNs u) (Q : F[X]) :
    η.artinGaloisDef_116 (aeval η.T Q * u) = Q * η.artinGaloisDef_116 u := by
  
  apply artin_galois_eq_lem_8428
  rw [artin_galois_eq_lem_3400, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.prod_mem_lem_156, smul_eq_mul, map_mul]

theorem artin_galois_eq_lem_860 {u : K} (hu : η.LinearRecurrenceNs u) (c : F) : η.artinGaloisDef_116 (c • u) = c • η.artinGaloisDef_116 u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, artin_galois_eq_lem_1204 hu, smul_eq_C_mul]

theorem sum_mem_lem_770 {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.LinearRecurrenceNs (u i)) :
    η.artinGaloisDef_116 (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.artinGaloisDef_116 (u i) := by
  
  apply artin_galois_eq_lem_8428
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).prod_mem_lem_156, map_smul]

theorem card_prod_eq_of_sum_lem {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.LinearRecurrenceNs (u a)) {w : K}
    (hw : η.LinearRecurrenceNs w) (j : ℕ) :
    η.artinGaloisDef_116 (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.artinGaloisDef_116 (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, sum_mem_lem_770]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end Arithmetic2.CurveReduction
