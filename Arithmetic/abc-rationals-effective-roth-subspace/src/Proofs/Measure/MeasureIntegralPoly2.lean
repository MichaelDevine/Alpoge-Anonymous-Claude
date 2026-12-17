module

public import Proofs.Measure.MeasureIntegralPoly3
public import Proofs.Measure.MeasurableMeasureIntegrable21

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs6356

def aux_sym_2076 (x : aux_sym_8690 Λ M) : EReal := -(x.aux_sym_92 : EReal)

theorem aux_eq_zero_lem_49 : aux_sym_8690.aux_sym_92 (⊤ : aux_sym_8690 Λ M) = 0 := aux_sym_8690.aux_eq_lem_1504 (Λ := Λ) (M := M) ▸ aux_sym_8690.aux_sym_6204 ⊤
theorem aux_lem_16155 : aux_sym_8690.aux_sym_92 (⊥ : aux_sym_8690 Λ M) = 0 := aux_sym_8690.aux_eq_lem_16445 (Λ := Λ) (M := M) ▸ aux_sym_8690.aux_sym_6204 ⊥

omit [Infinite K] in
private theorem aux_iff_lem_222 {x : aux_sym_8690 Λ M} {c : EReal} : c ≤ aux_sym_2076 x ↔ c ≤ 0 ∧ x.aux_sym_92 ≤ (-c).toENNReal := by
  rw [aux_sym_2076, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem aux_lem_12532 : aux_sym_6440.AuxNs1860 (aux_sym_2076 : aux_sym_8690 Λ M → EReal) where
  bot := by simp [aux_sym_2076, aux_lem_16155]
  top := by simp [aux_sym_2076, aux_eq_zero_lem_49]
  ne_top x := by simp [aux_sym_2076]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [aux_sym_2076, aux_sym_2076, aux_sym_2076, aux_sym_2076, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact aux_sym_8690.aux_le_lem_3440 x y
  aux_sym_9726 := by
    let := AuxStruct315.distDef_2 (L := aux_sym_8690 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact aux_iff_lem_222.2 ⟨(aux_iff_lem_222.1 (hx 0)).1, aux_sym_8690.aux_sym_10317 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (aux_iff_lem_222.1 (hx i)).2⟩

theorem aux_lem_29606 : aux_sym_6440.AuxNs3240 (aux_sym_2076 : aux_sym_8690 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [aux_sym_2076, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp [aux_sym_2076, aux_eq_zero_lem_49, aux_lem_16155]

theorem aux_lem_3619 (ξ : AuxNs4528 Λ M) : aux_sym_6440.aux_sym_3781 aux_sym_2076 0 ξ = ξ.aux_sym_235 := by
  simp [aux_sym_6440.aux_sym_3781, AuxNs4528.aux_sym_235, aux_sym_2076, sub_eq_add_neg]

theorem ennreal_nnreal_lem : LowerSemicontinuous (AuxNs4528.aux_sym_235 : AuxNs4528 Λ M → ℝ≥0∞) :=
  funext (aux_lem_3619 (Λ := Λ) (M := M)) ▸ aux_lem_29606.aux_lem_15683 aux_lem_12532

theorem aux_ne_lem_214 {ξ : AuxNs4528 Λ M} (fin : (range ξ.step).Finite) (h : ξ.AuxNs1207) (a : ℝ) : (ξ.step a).aux_sym_92 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := aux_sym_6440.aux_lt_lem_44 fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem integral_ennreal_eq_lem_13 {ξ : AuxNs4528 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).aux_sym_92 ≠ ∞) :
    ξ.aux_sym_235 = ENNReal.ofReal (∫ a, (ξ.step a).aux_sym_92.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (aux_sym_6440.integrable_lem_55 fin (fun S => S.aux_sym_92.toReal) (by simp [aux_lem_16155]) (by simp [aux_eq_zero_lem_49]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), AuxNs4528.aux_sym_235]

theorem dist_le_lem_230 {ξ : AuxNs4528 Λ M} (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) : ∃ y : AuxNs4528 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).aux_sym_92 ≠ ∞) ∧ dist ξ y < ε ∧ y.aux_sym_92 ≤ ξ.aux_sym_92 := by
  obtain ⟨y, fin, -, aux_sym_3679, le⟩ := aux_lem_29606.dist_le_lem_99 aux_lem_12532 ξ hε
  rw [aux_lem_3619, aux_lem_3619] at le
  exact ⟨y, fin, aux_ne_lem_214 fin (ne_top_of_le_ne_top h le), aux_sym_3679, ENNReal.toReal_mono h le⟩

theorem aux_lem_2182 (ξ : AuxNs4528 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : AuxNs4528 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).aux_sym_92 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := aux_sym_6440.aux_mem_lem_1588 (𝒟 := {x : aux_sym_8690 Λ M | x.aux_sym_92 ≠ ∞}) (by simp [aux_eq_zero_lem_49]) (by simp [aux_lem_16155])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (aux_sym_8690.aux_le_lem_3440 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, aux_sym_3679⟩ := x.2 _ (half_pos hδ)
      exact ⟨aux_sym_8690.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (aux_sym_8690.ennreal_le_lem_5 f 𝔟 h),
        ((aux_sym_8690.aux_iff_lem_1894 x (aux_sym_8690.gen Λ f 𝔟 h) _).2 aux_sym_3679).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, aux_sym_3679⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, aux_sym_3679⟩

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
