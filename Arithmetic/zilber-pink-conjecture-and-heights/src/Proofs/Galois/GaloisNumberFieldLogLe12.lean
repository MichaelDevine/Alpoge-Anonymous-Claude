module
public import Proofs.Measure.MeasureGaloisNumberFieldLe405

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_finset_card_lem_2 (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
    ∃ cN : Fin k → ℤ, Function.Injective cN ∧
      ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
  classical
  set I : Finset ℤ := Finset.Icc (-((k : ℤ) + 2)) (-1) with hI
  have hIc : I.card = k + 2 := by
    rw [hI, Int.card_Icc]; omega
  have hinj : Function.Injective (fun x : ℤ => ((x : ℤ) : 𝓞 L)) := by
    intro x y hxy
    have h : (((x : 𝓞 L) : L)) = (((y : 𝓞 L) : L)) := congrArg (fun z : 𝓞 L => (z : L)) hxy
    push_cast at h
    exact_mod_cast h
  have h_step_21078 : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x : ℤ) : 𝓞 L)) ?_ ?_) hF
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
    · intro x _ y _ hxy
      exact hinj hxy
  have hsplit : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card +
      (I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F).card = I.card := by
    convert Finset.card_filter_add_card_filter_not (s := I) (fun x => ((x : ℤ) : 𝓞 L) ∈ F)
  set S : Finset ℤ := I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F with hS
  have h_step_55572 : k ≤ S.card := by
    omega
  obtain ⟨t, aux_sym_1270, htc⟩ := Finset.exists_subset_card_eq h_step_55572
  refine ⟨fun i => t.orderEmbOfFin htc i, (t.orderEmbOfFin htc).injective, fun v => ?_⟩
  have h := aux_sym_1270 (Finset.orderEmbOfFin_mem t htc v)
  rw [hS, Finset.mem_filter, hI, Finset.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem card_ne_zero_of_number_field_log_lem (w : AuxNs1686 L) {ω : AuxNs26} (hω : w.AuxStruct101 ω) {a : 𝓞 L} (ha : a ≠ 0) {T' : ℝ} (hT' : 0 ≤ T')
    (hH : Real.log (1 + NumberField.house (a : L)) ≤ T') :
    ω.AuxNs6603 (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P => w.aux_sym_3555 P 1 a ≠ 0 := by
  have aux_sym_8602 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + NumberField.house (a : L) := by linarith
  have hM := w.log_card_ne_zero_of_number_field_lem hω ha (Hn := 1 + NumberField.house (a : L)) (by linarith) h1
  have hd : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hε : (Fintype.card w.D : ℝ) * Real.log (1 + NumberField.house (a : L)) / ω.Λ ≤
      2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ := by
    refine (div_le_div_iff_of_pos_right ω.fld_258).2 ?_
    have : Real.log (1 + NumberField.house (a : L)) ≤ 2 * (T' + 1) := by linarith
    nlinarith
  refine AuxNs26.AuxNs6603.mono ω hM hε fun P h_step_32314 hP => ?_
  have hPs : P ∈ w.aux_sym_5458 := hω h_step_32314
  intro h0
  exact hP hPs ((w.aux_iff_lem_32 hPs a).2 h0)

end aux_sym_9833.Field.AuxNs305
