module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart2

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace Arithmetic2.CoreArithmeticNs3454

namespace ArtinGaloisNs574

open IntermediateField

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem lin_indep_eq_lem_62 {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L fun i => ((1 : L) ⊗ₜ[k] f i : L ⊗[k] K) := by
  have hs : LinearIndepOn k id (Set.range f) := (linearIndepOn_id_range_iff hf.injective).mpr hf
  let b := Module.Basis.extend hs
  have hmem : ∀ i, f i ∈ hs.extend (Set.subset_univ _) := fun i => hs.subset_extend _ ⟨i, rfl⟩
  let g : ι → hs.extend (Set.subset_univ _) := fun i => ⟨f i, hmem i⟩
  have hg : Function.Injective g := fun i j hij => hf.injective (congrArg Subtype.val hij)
  have := (Algebra.TensorProduct.basis L b).linearIndependent.comp g hg
  convert this using 1
  funext i
  simp [g, b, Algebra.TensorProduct.basis_apply]

variable [IsDomain (L ⊗[k] K)]

def IsMvpolyPolyIdealIffPred20 (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] :
    K →ₐ[k] FractionRing (L ⊗[k] K) :=
  (IsScalarTower.toAlgHom k (L ⊗[k] K) (FractionRing (L ⊗[k] K))).comp Algebra.TensorProduct.includeRight

theorem artin_galois_eq_lem_6416 (f : K) :
    IsMvpolyPolyIdealIffPred20 k K L f = algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) (1 ⊗ₜ f) := rfl

theorem witt_subspace_mem_lem_476 (z : L ⊗[k] K) :
    algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) z ∈ adjoin L (Set.range (IsMvpolyPolyIdealIffPred20 k K L)) := by
  induction z with
  | tmul c f =>
    have h : (c ⊗ₜ[k] f : L ⊗[k] K) = (c ⊗ₜ[k] (1 : K)) * ((1 : L) ⊗ₜ[k] f) := by simp
    rw [h, map_mul]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (subset_adjoin _ _ ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem artin_galois_eq_lem_1968 : adjoin L (Set.range (IsMvpolyPolyIdealIffPred20 k K L)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[k] K) x
  exact div_mem (witt_subspace_mem_lem_476 a) (witt_subspace_mem_lem_476 b)

theorem lin_indep_prop_lem_94 {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L (IsMvpolyPolyIdealIffPred20 k K L ∘ f) := by
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom L (L ⊗[k] K) (FractionRing (L ⊗[k] K))).toLinearMap :=
    IsFractionRing.injective (L ⊗[k] K) (FractionRing (L ⊗[k] K))
  have h := (lin_indep_eq_lem_62 (L := L) hf).map' _ (LinearMap.ker_eq_bot.mpr hinj)
  exact h

end ArtinGaloisNs574

open ArtinGaloisNs574 in
theorem artin_galois_eq_lem_9906 : ArtinGaloisNs574 := by
  intro hD hC hT k K L _ _ _ _ _ _ hK
  have : IsDomain (L ⊗[k] K) := hD k K L hK
  refine ⟨FractionRing (L ⊗[k] K), inferInstance, inferInstance, inferInstance, inferInstance, IsMvpolyPolyIdealIffPred20 k K L,
    hC k K L hK, artin_galois_eq_lem_1968, fun _ _ hf => lin_indep_prop_lem_94 hf, fun D₁ D₂ => ?_⟩
  obtain ⟨D, h₁, h₂⟩ := hT k K L D₁ D₂
  exact ⟨D, h₁, h₂⟩

end Arithmetic2.CoreArithmeticNs3454
