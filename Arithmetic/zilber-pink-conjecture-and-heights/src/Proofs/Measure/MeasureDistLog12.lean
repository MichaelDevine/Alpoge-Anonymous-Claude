module
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureIntegralFilterIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem aux_lem_3703 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R S : ℝ} (h : AuxNs3783 y δ R) (hRS : R ≤ S) :
    AuxNs3783 y δ S := by
  unfold AuxNs3783 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem aux_lem_31007 {L : Type} [aux_sym_7861 L] {δ : ℝ} (hδ : 0 < δ) : AuxNs3783 (0 : aux_sym_6440 L) δ 0 := by
  unfold AuxNs3783
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_8603]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [aux_sym_6440.aux_sym_8603, if_pos (by norm_num)]
  · rw [aux_sym_6440.aux_sym_8603, if_neg (not_le.2 ha)]

variable (w : AuxNs1686)

theorem AuxNs1686.dist_le_lem_214 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.aux_sym_49 x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.AuxNs1526 y ∧ AuxNs3783 y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_step_47938⟩ := hy₀.aux_decl_82 w.aux_sym_8186 hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_step_47938⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold AuxNs3783
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem AuxNs1686.dist_log_le_lem_32 {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (aux_sym_10730 : w.A.AuxNs1526 y)
    (aux_sym_403 : w.A.AuxNs1526 z) (hy : AuxNs3783 y δ S) (hz : AuxNs3783 z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.aux_sym_139 P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.auxDef_6224 P (y ⊞₂ z)) (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) ^ 2 ≤ 8 * S * w.A.aux_sym_139 P y z := by
  refine ⟨?_, ?_, fun P => (AuxNs273.dist_le_lem_179 w.d hδ aux_sym_10730 aux_sym_403 hy hz P).1⟩
  · have h := AuxNs273.log_le_lem_594 w.d (aux_sym_279.AuxNs3.triv w.A) w.aux_sym_8186.box hδ hS aux_sym_10730 aux_sym_403 hy hz
    simpa only [AuxNs273.aux_eq_lem_2290] using h
  · intro s
    have aux_sym_903 := w.aux_sym_8186.box y z δ S hδ hS aux_sym_10730 aux_sym_403 hy hz
    have hsum := AuxNs273.log_lem_53 w.d hδ aux_sym_10730 aux_sym_403 hy hz
    have hD := AuxNs273.aux_sym_3481 w.d (aux_sym_10730.box aux_sym_403)
    have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.aux_sym_139 P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.aux_sym_139 P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (aux_sym_5417 P) (aux_sym_279.aux_le_lem_7000 P y z))
    have h2 : ∑ P ∈ s, w.A.aux_sym_139 P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.aux_sym_139 P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold AuxNs273.logSumDef_11 at aux_sym_903
    linarith

end aux_sym_9833
