module

public import Proofs.Measure.MeasurePolyEventuallyDefs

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
  exact integrable_le_lem c.anti c.fin (fun a ha => (aux_le_lem_9291 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (aux_le_lem_10657 _)) χ h₀

omit [Infinite K] in
theorem integrable_lem_10 (c : AuxStruct209 M) : Integrable fun a => (c.step a).aux_sym_92 := by
  simpa [(AuxNs4727.aux_eq_zero_lem_212 _).2] using integrable_lem_91 c AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 _).2

def auxDef_11575 (y : AuxNs4528 Λ M) (fin : (range y.step).Finite) (F : aux_sym_8690 Λ M → AuxNs4727 M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).AuxNs586) (top : F ⊤ = AuxNs4727.const ⊤) (bot : F ⊥ = AuxNs4727.const ⊥) : AuxStruct209 M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := aux_sym_6440.aux_lt_lem_44 fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem aux_eq_lem_15147 {f : ℕ} {𝔟 : AuxNs4727 M} {S : M.Sub Unit} (e : 𝔟 = AuxNs4727.const S) (h : 𝔟.AuxNs586) :
    aux_sym_8690.gen Λ f 𝔟 h = aux_sym_8690.aux_sym_2745 Λ S := by
  subst e; exact Subtype.ext (aux_eq_lem_14373 f S h)

theorem eventually_lem_18 {y : AuxNs4528 Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).aux_sym_92 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist y (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤ y.aux_sym_92 + ε := by
  obtain ⟨R, hR⟩ := aux_sym_6440.nnreal_exists_lem_5 fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [eventually_filter_eq_of_finset_lem fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := auxDef_11575 y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : aux_sym_6440.AuxNs381 (c.auxDef_782 Λ f) R :=
    ⟨fun a ha => (aux_eq_lem_15147 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans aux_sym_8690.aux_eq_lem_1504,
      fun a ha => (aux_eq_lem_15147 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans aux_sym_8690.aux_eq_lem_16445⟩
  have aux_sym_3679 : ∀ a, aux_decl_247 (y.step a) ((c.auxDef_782 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).aux_sym_3679
  refine ⟨c, (aux_sym_6440.dist_le_lem_74 R.coe_nonneg hR hc (fun a => (aux_le_lem_4192 _ _).trans (aux_sym_3679 a))
    fun a => (aux_le_lem_4192 _ _).trans ((aux_eq_lem_10867 _ _).trans_le (aux_sym_3679 a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have aux_sym_5624 : ∫ a, ((c.step a).aux_sym_92 / Λ.Q f - (y.step a).aux_sym_92.toReal) ≤ 2 * R * δ :=
    hR.integral_le_lem_10 R.coe_nonneg fin (fun x => (F x).aux_sym_92 / Λ.Q f - x.aux_sym_92.toReal)
      (by simp [bot, (AuxNs4727.aux_eq_zero_lem_212 _).2, aux_lem_16155]) (by simp [top, (AuxNs4727.aux_eq_zero_lem_212 _).2, aux_eq_zero_lem_49])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_lem_10 c).div_const _)
    (aux_sym_6440.integrable_lem_55 fin (fun S => S.aux_sym_92.toReal) (by simp [aux_lem_16155]) (by simp [aux_eq_zero_lem_49])), integral_div] at aux_sym_5624
  rw [AuxNs4528.aux_sym_92, integral_ennreal_eq_lem_13 fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 aux_sym_5624).trans (add_le_add_right δ₂ _)

theorem eventually_filter_le_lem_68 (ξ : AuxNs4528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, aux_sym_3679⟩ := aux_lem_2182 ξ (half_pos hε)
  filter_upwards [eventually_lem_18 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.auxDef_782 Λ f)]⟩

theorem eventually_filter_le_lem_123 {ξ : AuxNs4528 Λ M} (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤ ξ.aux_sym_92 + ε := by
  obtain ⟨y, fin, hy, aux_sym_3679, le⟩ := dist_le_lem_230 h (half_pos hε)
  filter_upwards [eventually_lem_18 fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.auxDef_782 Λ f)], by linarith⟩

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
