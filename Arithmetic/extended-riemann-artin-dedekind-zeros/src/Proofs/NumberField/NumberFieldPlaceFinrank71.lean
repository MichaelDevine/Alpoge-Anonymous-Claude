import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {M : Type} [Field M] [NumberField M]

private noncomputable def auxDef_4325 : Additive (𝓞 M)ˣ ≃+ Additive (algHomSubgroupDef_4 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance h_step_45530 : Module.Finite ℤ (Additive (algHomSubgroupDef_4 M)) :=
  Module.Finite.equiv (auxDef_4325 (M := M)).toIntLinearEquiv

private theorem place_finrank_eq_lem_6 :
    Module.finrank ℤ (Additive (algHomSubgroupDef_4 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (auxDef_4325 (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem aux_lem_16792 : Finite (AddCommGroup.torsion (Additive (algHomSubgroupDef_4 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((auxDef_4325 (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((auxDef_4325 (M := M)).symm x.1) :=
      (auxDef_4325 (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((auxDef_4325 (M := M)).symm.injective h)

private theorem finrank_card_eq_lem_7 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (finsetSumDef_39 W) = Fintype.card W - 1 := by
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
  have hk : (LinearMap.ker s).toAddSubgroup = finsetSumDef_39 W := by
    ext f
    simp [s, finsetSumDef_39]
  have e : finsetSumDef_39 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem of_place_lem_2 (ψ : finsetSumDef_39 (InfinitePlace M) →+ Additive (algHomSubgroupDef_4 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (algHomSubgroupDef_4 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (algHomSubgroupDef_4 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_card_eq_lem_7, place_finrank_eq_lem_6]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have aux_sym_2439 : Module.finrank ℤ (Additive (algHomSubgroupDef_4 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (algHomSubgroupDef_4 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp aux_sym_2439)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have h_step_30417 : Finite (Additive (algHomSubgroupDef_4 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at h_step_30417
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr h_step_30417
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
