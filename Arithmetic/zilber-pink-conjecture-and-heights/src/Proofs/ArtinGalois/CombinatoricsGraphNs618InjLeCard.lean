module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inj_le_of_card_lem (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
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
  have h_step_hyp_23802 : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x : ℤ) : 𝓞 L)) ?_ ?_) hF
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
    · intro x _ y _ hxy
      exact hinj hxy
  have hsplit : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card +
      (I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F).card = I.card := by
    convert Finset.card_filter_add_card_filter_not (s := I) (fun x => ((x : ℤ) : 𝓞 L) ∈ F)
  set S : Finset ℤ := I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F with hS
  have h_mem_hyp_4330 : k ≤ S.card := by
    omega
  obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Finset.exists_subset_card_eq h_mem_hyp_4330
  refine ⟨fun i => t.orderEmbOfFin htc i, (t.orderEmbOfFin htc).injective, fun v => ?_⟩
  have h := primeSpectrumIdealPrimeDef (Finset.orderEmbOfFin_mem t htc v)
  rw [hS, Finset.mem_filter, hI, Finset.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem card_ne_zero_of_log_lem (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) {a : 𝓞 L} (ha : a ≠ 0) {T' : ℝ} (hT' : 0 ≤ T')
    (hH : Real.log (1 + NumberField.house (a : L)) ≤ T') :
    ω.ConvexMeasureNs2124 (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P => w.matrix_linear_exists_lem_470 P 1 a ≠ 0 := by
  have infPlaceFinPlaceDiscrDef : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + NumberField.house (a : L) := by linarith
  have hM := w.artin_galois_ne_zero_of_log_card_lem hω ha (Hn := 1 + NumberField.house (a : L)) (by linarith) h1
  have hd : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hε : (Fintype.card w.D : ℝ) * Real.log (1 + NumberField.house (a : L)) / ω.Λ ≤
      2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ := by
    refine (div_le_div_iff_of_pos_right ω.val_fld_550).2 ?_
    have : Real.log (1 + NumberField.house (a : L)) ≤ 2 * (T' + 1) := by linarith
    nlinarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM hε fun P h_step_hyp_36616 hP => ?_
  have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hω h_step_hyp_36616
  intro h0
  exact hP hPs ((w.artin_galois_iff_lem_18 hPs a).2 h0)

end AnalyticZeroFree.Field.Quantitative
