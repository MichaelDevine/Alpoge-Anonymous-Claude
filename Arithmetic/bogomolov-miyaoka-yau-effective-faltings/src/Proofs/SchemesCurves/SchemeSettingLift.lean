import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart9
import Proofs.SchemesCurves.SchemeGaloisEq16
import Proofs.SchemesCurves.SchemeOrdArtinGaloisEq
import Proofs.SchemesCurves.SchemeGalois
import Proofs.SchemesCurves.SchemeIdealIffFin
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (MatrixLinearNs2330)
open scoped ENNReal NNReal
open DynamicalSetting CoreArithmeticNs3662
namespace SchemesCurvesNs196
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : ArtinGaloisNs206) (hK : IsFunctionField E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E ArtinGaloisStruct462)
    (_ : Algebra K Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E ArtinGaloisStruct462 Ω)
    (_ : MatrixLinearNs232 ArtinGaloisStruct462 Ω) (X : Frame ArtinGaloisStruct462 Ω), IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, _, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, _, core_arithmetic_le_lem_5312, _, core_arithmetic_le_lem_5848, core_arithmetic_le_lem_5370, _, _, core_arithmetic_le_lem_5186, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.SchemesCurvesNs382 k.polynomial_rings_mem_of_has_deriv_deriv_lem k.toSchemesCurvesStruct36 E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_5848, core_arithmetic_le_lem_5370, core_arithmetic_le_lem_5186, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem card_subset_lem_2 (k : ArtinGaloisNs206) (hK : IsFunctionField E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), LinearRecurrenceNs4 d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), LinearRecurrenceNs4 d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, LinearRecurrenceNs4 d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.galois_eq_lem_8 k.toSchemesCurvesStruct36
  have hR := Scheme.SchemesCurvesOrdNs k.polynomial_rings_mem_of_has_deriv_deriv_lem k.toSchemesCurvesStruct36
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.SchemesCurvesNs664 k.polynomial_rings_mem_of_has_deriv_deriv_lem hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional ArtinGaloisStruct462 (X.R w 0) := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3990 ArtinGaloisStruct462 Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank ArtinGaloisStruct462 (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have core_arithmetic_eq_lem_15176 : LinearIndependent ArtinGaloisStruct462 fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using core_arithmetic_eq_lem_15176.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have h_closed_hyp_32 : {φ | MatrixLinearNs2330 d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = genus ArtinGaloisStruct462 Ω := by
      rw [← (hB 1).2.1, h1, h_closed_hyp_32, Scheme.SchemesCurvesNs488.submodule_mem_lem_272, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end SchemesCurvesNs196
theorem SchemesCurvesNs196 : IsSchemesCurvesEqPred6 := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (SchemesCurvesNs196.card_subset_lem_2 k hK d1).1 m
end Arithmetic2.Parshin.SchemeSetting
