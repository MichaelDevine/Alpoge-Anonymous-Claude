import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {M : Type} [Field M] [NumberField M]

private noncomputable def schemesCurvesDef_270 : Additive (𝓞 M)ˣ ≃+ Additive (infPlaceDef_28 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance h_finite_hyp_188 : Module.Finite ℤ (Additive (infPlaceDef_28 M)) :=
  Module.Finite.equiv (schemesCurvesDef_270 (M := M)).toIntLinearEquiv

private theorem inf_place_finrank_card_eq_lem :
    Module.finrank ℤ (Additive (infPlaceDef_28 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (schemesCurvesDef_270 (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem witt_subspace_eq_lem_1802 : Finite (AddCommGroup.torsion (Additive (infPlaceDef_28 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((schemesCurvesDef_270 (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((schemesCurvesDef_270 (M := M)).symm x.1) :=
      (schemesCurvesDef_270 (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((schemesCurvesDef_270 (M := M)).symm.injective h)

private theorem finrank_card_eq_lem_22 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (sumDef_206 W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = sumDef_206 W := by
    ext f
    simp [s, sumDef_206]
  have e : sumDef_206 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem witt_subspace_finite_of_inf_place_lem (ψ : sumDef_206 (InfinitePlace M) →+ Additive (infPlaceDef_28 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (infPlaceDef_28 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (infPlaceDef_28 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_card_eq_lem_22, inf_place_finrank_card_eq_lem]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have polynomial_rings_eq_lem_1442 : Module.finrank ℤ (Additive (infPlaceDef_28 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (infPlaceDef_28 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp polynomial_rings_eq_lem_1442)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have h_prod_hyp_16 : Finite (Additive (infPlaceDef_28 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at h_prod_hyp_16
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr h_prod_hyp_16
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
