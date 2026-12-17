module
public import Proofs.Measure.MeasureIntegralPoly6
public import Proofs.Measure.MeasurableMeasureIntegrable99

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

theorem aux_eq_zero_lem_49 : aux_sym_8690.aux_sym_92 (⊤ : aux_sym_8690 Λ M) = 0 := by
  simpa [aux_sym_8690.aux_eq_lem_1504] using aux_sym_8690.aux_sym_6204 (Λ := Λ) (⊤ : M.Sub Unit)
theorem aux_lem_16155 : aux_sym_8690.aux_sym_92 (⊥ : aux_sym_8690 Λ M) = 0 := by
  simpa [aux_sym_8690.aux_eq_lem_16445] using aux_sym_8690.aux_sym_6204 (Λ := Λ) (⊥ : M.Sub Unit)

theorem aux_lem_12532 : aux_sym_6440.AuxNs1860 (aux_sym_2076 : aux_sym_8690 Λ M → EReal) := by
  refine ⟨by simp [aux_sym_2076, aux_lem_16155], by simp [aux_sym_2076, aux_eq_zero_lem_49], fun x => by simp [aux_sym_2076],
    fun x y => ?_, ?_⟩
  · simp only [aux_sym_2076]
    rcases eq_or_ne x.aux_sym_92 ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.aux_sym_92 ∞ with hy | hy
    · simp [hy]
    have aux_sym_10448 := aux_sym_8690.aux_le_lem_3440 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).aux_sym_92 ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans aux_sym_10448)
    have hi : (x ⊓ y).aux_sym_92 ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans aux_sym_10448)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 aux_sym_10448
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.aux_sym_92.toReal) + -(y.aux_sym_92.toReal) ≤ -((x ⊔ y).aux_sym_92.toReal) + -((x ⊓ y).aux_sym_92.toReal))
  · let _ := AuxStruct315.distDef_2 (L := aux_sym_8690 Λ M)
    have aux_sym_2982 : LowerSemicontinuous (aux_sym_8690.aux_sym_92 : aux_sym_8690 Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra aux_sym_8036
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 aux_sym_8036)
      exact (not_le.2 hc)
        (aux_sym_8690.aux_sym_10317 u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone aux_sym_2982
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem aux_lem_29606 : aux_sym_6440.AuxNs3240 (aux_sym_2076 : aux_sym_8690 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [aux_sym_2076, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp [aux_sym_2076, aux_eq_zero_lem_49, aux_lem_16155]

theorem aux_lem_3619 (ξ : AuxNs4528 Λ M) : aux_sym_6440.aux_sym_3781 aux_sym_2076 0 ξ = ξ.aux_sym_235 := by
  simp [aux_sym_6440.aux_sym_3781, AuxNs4528.aux_sym_235, aux_sym_2076]

theorem ennreal_nnreal_lem : LowerSemicontinuous (AuxNs4528.aux_sym_235 : AuxNs4528 Λ M → ℝ≥0∞) := by
  have e : aux_sym_6440.aux_sym_3781 (aux_sym_2076 (Λ := Λ) (M := M)) 0 = AuxNs4528.aux_sym_235 := funext aux_lem_3619
  exact e ▸ aux_lem_29606.aux_lem_15683 aux_lem_12532

theorem aux_ne_lem_214 {ξ : AuxNs4528 Λ M} (fin : (range ξ.step).Finite) (h : ξ.AuxNs1207) (a : ℝ) : (ξ.step a).aux_sym_92 ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := aux_sym_6440.aux_lt_lem_44 fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem integral_ennreal_eq_lem_13 {ξ : AuxNs4528 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).aux_sym_92 ≠ ∞) :
    ξ.aux_sym_235 = ENNReal.ofReal (∫ a, (ξ.step a).aux_sym_92.toReal) := by
  have int : Integrable fun a => (ξ.step a).aux_sym_92.toReal :=
    aux_sym_6440.integrable_lem_55 fin (fun S => S.aux_sym_92.toReal) (by simp [aux_lem_16155]) (by simp [aux_eq_zero_lem_49])
  rw [AuxNs4528.aux_sym_235, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem dist_le_lem_230 {ξ : AuxNs4528 Λ M} (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) : ∃ y : AuxNs4528 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).aux_sym_92 ≠ ∞) ∧ dist ξ y < ε ∧ y.aux_sym_92 ≤ ξ.aux_sym_92 := by
  obtain ⟨y, fin, -, aux_sym_3679, le⟩ := aux_lem_29606.dist_le_lem_99 aux_lem_12532 ξ hε
  rw [aux_lem_3619, aux_lem_3619] at le
  exact ⟨y, fin, aux_ne_lem_214 fin (ne_top_of_le_ne_top h le), aux_sym_3679, ENNReal.toReal_mono h le⟩

theorem aux_lem_2182 (ξ : AuxNs4528 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : AuxNs4528 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).aux_sym_92 ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : aux_sym_8690 Λ M, a.aux_sym_92 ≠ ∞ → b.aux_sym_92 ≠ ∞ → (a ⊔ b).aux_sym_92 ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (aux_sym_8690.aux_le_lem_3440 a b))
  have aux_sym_3679 : ∀ x : aux_sym_8690 Λ M, ∀ δ > 0, ∃ b : aux_sym_8690 Λ M, b.aux_sym_92 ≠ ∞ ∧ AuxStruct315.aux_decl_247 x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, aux_sym_3679⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨aux_sym_8690.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (aux_sym_8690.ennreal_le_lem_5 f 𝔟 hb), ?_⟩
    exact ((aux_sym_8690.aux_iff_lem_1894 x (aux_sym_8690.gen Λ f 𝔟 hb) (δ / 2)).2 aux_sym_3679).trans_lt (half_lt_self hδ)
  have top : (⊤ : aux_sym_8690 Λ M).aux_sym_92 ≠ ∞ := by simp [aux_eq_zero_lem_49]
  have bot : (⊥ : aux_sym_8690 Λ M).aux_sym_92 ≠ ∞ := by simp [aux_lem_16155]
  have dense := aux_sym_6440.aux_mem_lem_1588 (𝒟 := {x : aux_sym_8690 Λ M | x.aux_sym_92 ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => aux_sym_3679 x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
