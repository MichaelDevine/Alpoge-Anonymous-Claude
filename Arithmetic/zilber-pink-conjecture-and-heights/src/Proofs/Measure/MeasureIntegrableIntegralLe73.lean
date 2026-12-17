module
public import Proofs.Measure.MeasurePolyEventuallyDefs2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs6356

omit [Infinite K] in
theorem integrable_lem_91 (c : AuxStruct209 M) (χ : AuxNs4727 M → ℝ) (h₀ : χ (AuxNs4727.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (AuxNs4727.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_le_lem c.anti c.fin
    (fun a ha => le_antisymm (aux_le_lem_9291 _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (aux_le_lem_10657 _)) χ h₀

omit [Infinite K] in
theorem integrable_lem_10 (c : AuxStruct209 M) : Integrable fun a => (c.step a).aux_sym_92 := by
  simpa [(AuxNs4727.aux_eq_zero_lem_212 ⊤).2] using integrable_lem_91 c AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 ⊥).2

def auxDef_11575 (y : AuxNs4528 Λ M) (fin : (range y.step).Finite) (F : aux_sym_8690 Λ M → AuxNs4727 M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).AuxNs586) (top : F ⊤ = AuxNs4727.const ⊤)
        (bot : F ⊥ = AuxNs4727.const ⊥) : AuxStruct209 M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := aux_sym_6440.aux_lt_lem_44 fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem aux_eq_lem_15147 {f : ℕ} {𝔟 : AuxNs4727 M} {S : M.Sub Unit} (e : 𝔟 = AuxNs4727.const S) (h : 𝔟.AuxNs586) :
    aux_sym_8690.gen Λ f 𝔟 h = aux_sym_8690.aux_sym_2745 Λ S := by
  subst e
  exact aux_sym_8690.ext fun s => congrFun (aux_eq_lem_14373 f S h) s

theorem eventually_lem_18 {y : AuxNs4528 Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).aux_sym_92 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist y (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤
        y.aux_sym_92 + ε := by
  obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, h_step_25730⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.aux_sym_92 ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (aux_sym_8690 Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [eventually_filter_eq_of_finset_lem fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have aux_sym_6883 : ∀ a, aux_sym_8606 (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := auxDef_11575 y fin F mono (fun a => (aux_sym_6883 a).fin) top bot
  have step : ∀ a, (c.auxDef_782 Λ f).step a = aux_sym_8690.gen Λ f (F (y.step a)) (aux_sym_6883 a).fin := fun a =>
      AuxNs639.aux_sym_1662 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : aux_sym_6440.AuxNs381 (c.auxDef_782 Λ f) R :=
      ⟨fun a ha => by rw [step, aux_eq_lem_15147 ((congrArg F (hR.low a ha)).trans top), aux_sym_8690.aux_eq_lem_1504],
        fun a ha => by rw [step, aux_eq_lem_15147 ((congrArg F (hR.high a ha)).trans bot), aux_sym_8690.aux_eq_lem_16445]⟩
    refine (aux_sym_6440.dist_le_lem_74 (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (aux_le_lem_4192 _ _).trans (aux_sym_6883 a).aux_sym_3679
    · rw [step]
      exact (aux_le_lem_4192 _ _).trans ((aux_eq_lem_10867 _ _).trans_le (aux_sym_6883 a).aux_sym_3679)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have h_step_33282 : y.aux_sym_92 = ∫ a, (y.step a).aux_sym_92.toReal := by
      rw [AuxNs4528.aux_sym_92, integral_ennreal_eq_lem_13 fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have h_step_42991 : Integrable fun a => (y.step a).aux_sym_92.toReal := by
      simpa [aux_eq_zero_lem_49] using integrable_le_lem y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : aux_sym_8690 Λ M => x.aux_sym_92.toReal)
            (by simp [aux_lem_16155])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [AuxStruct209.aux_sym_92, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).aux_sym_92.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrable_lem_10 c).div_const _) (h_step_42991.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).aux_sym_92 / (Λ.Q f : ℝ) ≤
        (y.step a).aux_sym_92.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (aux_sym_6883 a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = AuxNs4727.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (AuxNs4727.aux_eq_zero_lem_212 S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add h_step_42991 ii, ← h_step_33282, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem eventually_filter_le_lem_68 (ξ : AuxNs4528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := aux_lem_2182 ξ (half_pos hε)
  filter_upwards [eventually_lem_18 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem eventually_filter_le_lem_123 {ξ : AuxNs4528 Λ M} (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤ ξ.aux_sym_92 + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := dist_le_lem_230 h (half_pos hε)
  filter_upwards [eventually_lem_18 fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
