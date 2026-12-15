module
public import Proofs.ArtinGalois.ArtinGaloisNs2892PrimeSpectrumStruct16
public import Proofs.ArtinGalois.ArtinGaloisNs2570ArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs168SumExists262

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892

open NumberField
open scoped TensorProduct

public theorem core_arithmetic_eq_lem_4406 : ArtinGaloisStruct648 := by
  intro L K _ _ _ _ L₁ _ _ _ g x hK hx
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  have hT : IsField (K ⊗[L] L₁) :=
    ArtinGaloisConstantsNs.artin_galois_prop_lem_506 fun y hy => hK y hy.isAlgebraic
  letI : Field (K ⊗[L] L₁) := hT.toField
  letI i₁ : Algebra L₁ (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeRight : L₁ →ₐ[L] K ⊗[L] L₁).toRingHom.toAlgebra
  letI iK : Algebra K (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[L] L₁).toAlgebra
  have hpq : (algebraMap L₁ (K ⊗[L] L₁)).comp (algebraMap L L₁) =
      (algebraMap K (K ⊗[L] L₁)).comp (algebraMap L K) := by
    ext l
    change (1 : K) ⊗ₜ[L] algebraMap L L₁ l = algebraMap L K l ⊗ₜ[L] (1 : L₁)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have polynomial_rings_eq_lem_148 : Subfield.closure (Set.range (algebraMap L₁ (K ⊗[L] L₁)) ∪
      Set.range (algebraMap K (K ⊗[L] L₁))) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul k l =>
      have h : k ⊗ₜ[L] l = algebraMap K (K ⊗[L] L₁) k * algebraMap L₁ (K ⊗[L] L₁) l := by
        change k ⊗ₜ[L] l = (k ⊗ₜ[L] (1 : L₁)) * ((1 : K) ⊗ₜ[L] l)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h]
      exact mul_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (Subfield.subset_closure (Or.inl ⟨l, rfl⟩))
    | add a b ha hb => exact add_mem ha hb
  have hcomp := AbelianHeightsNs164.ArtinGaloisNs2570.artin_galois_prop_lem_1260 (algebraMap L₁ (K ⊗[L] L₁))
    (algebraMap K (K ⊗[L] L₁)) hK hpq polynomial_rings_eq_lem_148
  refine ⟨K ⊗[L] L₁, inferInstance, i₁, iK, hcomp, ?_⟩
  haveI : @IsScalarTower L K (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  haveI : @IsScalarTower L L₁ (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by
      rw [Algebra.TensorProduct.algebraMap_apply]; exact (RingHom.congr_fun hpq l).symm
  have htop := AbelianHeightsNs164.CombinatoricsGraphNs168.combinatorics_graph_eq_lem_6364 (algebraMap L L₁) hcomp
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K (K ⊗[L] L₁))
      (IsScalarTower.toAlgHom L L₁ (K ⊗[L] L₁))) :=
    ArtinGaloisConstantsNs.inj_prop_lem_238 hT (Algebra.TensorProduct.productMap _ _).toRingHom
  exact SchemesCurvesNs210.schemes_curves_prop_of_inj_lem_4 x hx hinj htop

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
