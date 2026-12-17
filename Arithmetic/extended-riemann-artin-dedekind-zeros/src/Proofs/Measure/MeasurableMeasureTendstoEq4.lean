module

public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Measure.MeasurableMeasureIntegrableDefs5
import Proofs.Measure.MeasurableMeasureEq2
import Proofs.Measure.MeasureMatrixNnrealEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]
open aux_sym_10020
theorem aux_lem_251 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (a : ℝ) (ha : x.aux_decl_3 {a} = 0) :
    ∃ e : M.toAuxStruct26.subalgebraDef_25, e * e = e ∧ AuxStruct26.Sub.linearMapDef_4 e ⊤ = x.step a ∧
      AuxStruct26.Sub.linearMapDef_4 (1 - e) ⊤ = x'.step (-a) :=
  AuxStruct26.aux_eq_lem_443 (h.aux_lem_330 ha)
theorem aux_sym_6701 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (_hm : x.aux_sym_181 = 0) (S : M.Sub Unit) :
    aux_sym_6440.AuxNs6352 x x' S ↔
    ∀ a, x.aux_decl_3 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.aux_iff_lem_110 S
def aux_sym_332 (f : M.toAuxStruct26.subalgebraDef_25) : ℝ := aux_sym_6360 (AuxStruct26.Sub.linearMapDef_4 f (⊤ : M.Sub Unit))
theorem aux_le_lem_4858 (f : M.toAuxStruct26.subalgebraDef_25) : 0 ≤ aux_sym_332 f := ENNReal.toReal_nonneg
theorem aux_iff_lem_1685 {f : M.toAuxStruct26.subalgebraDef_25} : aux_sym_332 f = 0 ↔ f = 0 := by
  rw [aux_sym_332, ← AuxNs6302.aux_iff_lem_1954]
  exact ⟨fun h => of_not_not fun aux_sym_8036 =>
    (aux_sym_4351 (bot_lt_iff_ne_bot.2 aux_sym_8036)).ne (aux_eq_zero_lem_1398.trans h.symm), fun h => by rw [h, aux_eq_zero_lem_1398]⟩
theorem aux_le_lem_8422 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_sym_332 (f + g) ≤ aux_sym_332 f + aux_sym_332 g :=
  (aux_sym_4351.monotone (AuxStruct26.Sub.aux_le_lem_6401 f g ⊤)).trans (AuxNs6302.aux_le_lem_6733 _ _)
theorem aux_eq_lem_9558 (f : M.toAuxStruct26.subalgebraDef_25) : aux_sym_332 (-f) = aux_sym_332 f :=
  congrArg aux_sym_6360 (AuxNs6302.aux_eq_lem_11453 f ⊤)
theorem aux_le_lem_6613 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_sym_332 (f * g) ≤ aux_sym_332 f ∧ aux_sym_332 (f * g) ≤ aux_sym_332 g := by
  refine ⟨aux_sym_4351.monotone (AuxNs6302.aux_le_lem_6203 f g), ?_⟩
  rw [aux_sym_332, aux_sym_332, AuxStruct26.Sub.aux_eq_lem_2636]
  exact AuxNs6302.aux_le_lem_635 f _
theorem aux_eq_lem_11396 {e e' : M.toAuxStruct26.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : aux_sym_332 (e + e') = aux_sym_332 e + aux_sym_332 e' := by
  obtain ⟨hs, hi⟩ := AuxNs6302.aux_eq_lem_11057 (ι := Unit) he aux_sym_7719 h h'
  have hm := aux_eq_lem_14465 (AuxStruct26.Sub.linearMapDef_4 e (⊤ : M.Sub Unit)) (AuxStruct26.Sub.linearMapDef_4 e' ⊤)
  rw [hi, aux_eq_zero_lem_1398, add_zero] at hm
  rw [aux_sym_332, hs, hm, aux_sym_332, aux_sym_332]
theorem aux_le_lem_9718 (f g : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) :
    AuxStruct315.aux_decl_247 (S.linearMapDef_4 f : M.Sub ι) (S.linearMapDef_4 g) ≤ 2 * Fintype.card ι * aux_sym_332 (f - g) := by
  have h₂ := AuxNs6302.aux_le_lem_7417 g f S
  rw [← neg_sub, ← aux_sym_332, aux_eq_lem_9558, aux_sym_332] at h₂
  rw [AuxStruct315.aux_eq_lem_3486, aux_sym_332]
  linarith [AuxNs6302.aux_le_lem_7417 f g S]
theorem tendsto_nhds_exists_lem_17 (f : ℕ → M.toAuxStruct26.subalgebraDef_25)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, aux_sym_6360 (AuxStruct26.Sub.linearMapDef_4 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toAuxStruct26.subalgebraDef_25,
      Tendsto (fun n => aux_sym_6360 (AuxStruct26.Sub.linearMapDef_4 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  AuxNs6302.aux_lem_21994 f h
theorem tendsto_nhds_mem_lem_4 {J : Type*} (f : J → M.toAuxStruct26.subalgebraDef_25) (h : Summable fun j => aux_sym_332 (f j)) :
    ∃ g : M.toAuxStruct26.subalgebraDef_25, Tendsto (fun s : Finset J => aux_sym_332 (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toAuxStruct26.subalgebraDef_25 := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := aux_sym_332, map_zero' := aux_iff_lem_1685.2 rfl, add_le' := aux_le_lem_8422, neg' := aux_eq_lem_9558 }
  have : CompleteSpace M.toAuxStruct26.subalgebraDef_25 := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (tendsto_nhds_exists_lem_17 u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem aux_eq_lem_6104 (f : M.toAuxStruct26.subalgebraDef_25ˣ) :
    ∃ φ : M.toAuxStruct26.Hom M.toAuxStruct26, AuxNs2400 φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.linearMapDef_4 f.1 := by
  obtain ⟨φ, hφ⟩ := AuxStruct26.aux_eq_lem_6104 f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact AuxNs6302.aux_eq_lem_5969 hl.injective A, hφ⟩
theorem measurable_iff_lem {Ω : Type*} [MeasurableSpace Ω] (C : AuxNs3234 Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toAuxStruct26.subalgebraDef_25, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → AuxStruct26.Sub.linearMapDef_4 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → AuxStruct26.Sub.linearMapDef_4 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := AuxNs6302.measurable_eq_lem C
  exact ⟨e, AuxNs6302.aux_eq_lem_12648 he, fun _ _ hE hF => AuxNs6302.eq_of_measurable_lem_4 he hE hF,
    fun _ _ hE hF hd => AuxNs6302.eq_of_measurable_lem_27 he hE hF hd, fun E hE => (he E hE).2.1,
    AuxNs6302.measurable_iff_lem_2 he⟩
theorem aux_lem_1533 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, aux_sym_6440.AuxNs6352 x x' U)
    {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S :=
  AuxNs6302.aux_lem_1533 h h𝒰 hS
theorem aux_eq_lem_9034 (x : M.F) : auxDef_12351 Unit x = x := AuxNs6302.aux_eq_lem_9034 x
end aux_sym_3844

end aux_sym_4249
