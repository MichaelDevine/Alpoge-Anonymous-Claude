import Proofs.Scheme.MeasureSchemeNumberFieldDefs
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq13
import Proofs.Scheme.SchemeGaloisIntermediateField3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEqZero2
import Proofs.Scheme.SchemeGaloisIntermediateField2
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldIff
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open Module NumberField KaehlerDifferential AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal
open AuxNs5946 AuxNs6291
namespace AuxNs5000
variable {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K']
theorem alg_hom_eq_of_ring_hom_complex_lem_6 [Algebra.IsPushout E K L K'] (τ : L →+* ℂ) :
    ∃ e : AuxNs43 K' τ ≃ AuxNs43 K (τ.comp (algebraMap E L)), ∀ χ, (e χ).1 = χ.1.comp (algebraMap K K') := by
  let _ : Algebra E ℂ := (τ.comp (algebraMap E L)).toAlgebra
  have hc : ∀ χ : AuxNs43 K' τ, ∀ a, χ.1 (algebraMap E K' a) = algebraMap E ℂ a := fun χ a => by
    rw [IsScalarTower.algebraMap_apply E L K']
    exact RingHom.congr_fun χ.2 _
  refine ⟨Equiv.ofBijective (fun χ => ⟨χ.1.comp (algebraMap K K'), RingHom.ext fun a => ?_⟩)
    ⟨fun χ χ' h => ?_, fun ψ => ?_⟩, fun χ => rfl⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact hc χ a
  · have h1 : ({ χ.1 with commutes' := hc χ } : K' →ₐ[E] ℂ) = { χ'.1 with commutes' := hc χ' } :=
      Algebra.IsPushout.algHom_ext (R := E) (S := K) (R' := L) K'
        (AlgHom.ext fun a => (RingHom.congr_fun χ.2 a).trans (RingHom.congr_fun χ'.2 a).symm)
        (AlgHom.ext fun a => RingHom.congr_fun (congrArg Subtype.val h) a)
    exact Subtype.ext (RingHom.ext fun a => AlgHom.congr_fun h1 a)
  · let f : K →ₐ[E] ℂ := { ψ.1 with commutes' := fun a => RingHom.congr_fun ψ.2 a }
    let g : L →ₐ[E] ℂ := { τ with commutes' := fun a => rfl }
    exact ⟨⟨(Algebra.pushoutDesc K' f g fun x y => mul_comm _ _).toRingHom,
      RingHom.ext (Algebra.pushoutDesc_right K' f g fun x y => mul_comm _ _)⟩,
      Subtype.ext (RingHom.ext (Algebra.pushoutDesc_left K' f g fun x y => mul_comm _ _))⟩
end AuxNs5000
theorem AuxNs5000 : auxDef_953 := by
  intro k E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD'
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨h_step_27571, hK', aux_sym_6778⟩ := k.fld_39 E K L K' hK inferInstance ha
  have h_step_54773 : ∀ a, algebraMap K K' (algebraMap E K a) = algebraMap L K' (algebraMap E L a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨hK', (aux_sym_6778 t ht).1⟩, fun O φ h W hW => ?_, fun n s => ⟨fun hs => ?_, fun τ => ?_⟩⟩
  · obtain ⟨c, hc, u, rfl⟩ := h (W.comap (algebraMap K K')) fun a => by
      rw [ValuationSubring.mem_comap, h_step_54773, hW, ValuationSubring.mem_comap]
    exact ⟨_, hc, algebraMap K K' u, by rw [map_mul, map_pow, map_div₀, hd']⟩
  · obtain ⟨Ω, _, _, _, _, _, _, _, _, _, _, _, _, _, X, -, hi, hadj, hx, h_step_19176, h_step_41229⟩ :=
      Scheme.AuxNs2681 k.aux_sym_5632 k.toAuxStruct70 E L K K' (algebraMap K K') t d d' hK hK' h_step_54773 ha d1 (by rw [hd', d1, map_one])
    have hx0 : X.x ∈ Set.range (algebraMap K Ω) := ⟨t, hx.symm⟩
    have hadj1 : IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap K' Ω)) = ⊤ := by
      rw [eq_top_iff, ← hadj]
      apply IntermediateField.adjoin.mono
      rintro _ ⟨b, rfl⟩
      exact ⟨_, hi b⟩
    have hx1 : X.x ∈ Set.range (algebraMap K' Ω) := ⟨_, by rw [hi, hx]⟩
    have hG := Scheme.aux_lem_24122 k.toAuxStruct70
    have hR := Scheme.AuxNs1602 k.aux_sym_5632 k.toAuxStruct70
    have hcomp : algebraMap K Ω ∘ s = algebraMap K' Ω ∘ fun j => algebraMap K K' (s j) := funext fun j => (hi _).symm
    have hli : LinearIndependent L fun j => algebraMap K K' (s j) := by
      have h := ((hG E K hK Ω X d hadj hx0 h_step_19176).2.2 n s hs.1).restrict_scalars' L
      rw [hcomp] at h
      exact LinearIndependent.of_comp (IsScalarTower.toAlgHom L K' Ω).toLinearMap h
    have h_step_10179 : {φ | aux_sym_8954 d m φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    refine ⟨hli, fun φ => ?_⟩
    rw [hR L K' hK' Ω X d' hadj1 hx1 h_step_41229 m φ, (Scheme.AuxNs4793 k.aux_sym_5632 hG hR E K hK Ω X d hadj hx0 h_step_19176 m).1, h_step_10179,
      Scheme.AuxNs3421.aux_lem_20155, ← Set.range_comp, hcomp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      have h2 := (hG L K' hK' Ω X d' hadj1 hx1 h_step_41229).2.2 _ _ (linearIndependent_finCons.2 ⟨hli, h'⟩)
      rw [Fin.comp_cons] at h2
      exact (linearIndependent_finCons.1 h2).2 h
    · rw [Set.range_comp, ← Scheme.AuxNs3421.aux_lem_20155 (E := L)]
      exact Submodule.subset_span ⟨φ, h, rfl⟩
  · obtain ⟨e, he⟩ := AuxNs5000.alg_hom_eq_of_ring_hom_complex_lem_6 (E := E) (K := K) (K' := K') τ
    funext c
    refine MeasureTheory.lintegral_congr fun T => ?_
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (algebraMap K K' t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    simp only [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
end aux_sym_5167.AuxNs6225.aux_sym_956
