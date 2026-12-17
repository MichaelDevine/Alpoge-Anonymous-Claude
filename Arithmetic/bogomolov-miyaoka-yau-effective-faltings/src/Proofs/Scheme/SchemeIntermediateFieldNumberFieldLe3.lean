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
namespace AuxNs1450
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : AuxStruct41) (hK : auxDef_3164 E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E aux_sym_7787)
    (_ : Algebra K Ω) (_ : Algebra aux_sym_7787 Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E aux_sym_7787 Ω)
    (_ : AuxNs699 aux_sym_7787 Ω) (X : Frame aux_sym_7787 Ω), IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, aux_sym_7635, aux_sym_4725, _, aux_sym_5959, aux_sym_6145, _, aux_sym_8537, _, aux_sym_9517, aux_sym_8646, _, _, aux_sym_8364, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.AuxNs2681 k.aux_sym_5632 k.toAuxStruct70 E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, aux_sym_7635, aux_sym_4725, aux_sym_6145, aux_sym_5959, aux_sym_8537, aux_sym_9517, aux_sym_8646, aux_sym_8364, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem aux_lem_12078 (k : AuxStruct41) (hK : auxDef_3164 E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), AuxNs146 d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), AuxNs146 d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, AuxNs146 d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.aux_lem_24122 k.toAuxStruct70
  have hR := Scheme.AuxNs1602 k.aux_sym_5632 k.toAuxStruct70
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.AuxNs4793 k.aux_sym_5632 hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, aux_sym_8954 d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional aux_sym_7787 (X.R w 0) := k.aux_sym_5632.fld_1753 aux_sym_7787 Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank aux_sym_7787 (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have aux_sym_6589 : LinearIndependent aux_sym_7787 fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using aux_sym_6589.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have h_step_10179 : {φ | aux_sym_8954 d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = aux_sym_2928 aux_sym_7787 Ω := by
      rw [← (hB 1).2.1, h1, h_step_10179, Scheme.AuxNs3421.aux_lem_20155, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end AuxNs1450
theorem AuxNs1450 : auxDef_344 := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (AuxNs1450.aux_lem_12078 k hK d1).1 m
end aux_sym_5167.AuxNs6225.aux_sym_956
