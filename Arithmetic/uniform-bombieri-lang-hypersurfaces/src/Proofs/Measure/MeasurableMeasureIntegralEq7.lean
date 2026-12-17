module

public import Proofs.Measure.MeasurablePrimeDist
import Proofs.Measure.MeasurableMeasureLinIndepNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4037
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} [W.IsDense]

private theorem aux_eq_lem_6640 (μ : ℝ) : (aux_sym_6937 η l μ * aux_sym_6937 η l μ : ℝ) = aux_sym_6937 η l μ := by
  by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
private theorem integral_le_lem_20 (D : AuxNs413 W) (h : aux_sym_5591 p η l) :
    ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p ≤ (η * l / 2) ^ 2 * aux_sym_197 η := by
  have m := D.log_eq_zero_lem_7
  rw [D.aux_sym_3515 (by have := h.aux_sym_9678; omega)] at m
  have := m.1
  rw [← h.integral_eq_lem_21.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((aux_sym_9561 η l).integrable_lem m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.aux_lem_369 μ
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · simpa [aux_sym_6937, hμ, sq] using mul_self_le_mul_self (aux_sym_18 η l μ).2 le
  · simp [aux_sym_6937, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {G' q x : aux_sym_6687 W (j + 1)}
include h hG
theorem of_nnreal_lem_95 (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • aux_sym_6937 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.of_nnreal_lem_43 h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem eq_of_nnreal_lem_197 (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : AuxNs2909 E) :
    aux_sym_6129 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * aux_sym_197 η := by
  have prod : ∀ μ, ((α • aux_sym_6937 η l) μ * (α' • aux_sym_6937 η l) μ : ℝ) = α * α' * aux_sym_6937 η l μ := fun μ => by
    rw [← aux_eq_lem_6640 μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(of_nnreal_lem_95 h hG hG' hα).aux_sym_4277 h hG (of_nnreal_lem_95 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.integral_eq_lem_21.1]
  push_cast
  ring
theorem aux_le_lem_5166 (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : AuxNs2909 E) :
    aux_sym_2804 (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.aux_sym_1247]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  have w₁ : aux_sym_197 η ≤ 1 := by linarith [h.aux_sym_5122.2.1, h.aux_sym_2271]
  have R : (aux_sym_5292 η l * aux_sym_5292 η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (aux_sym_5292 η l).2 (by rw [AuxNs2796.aux_eq_lem_608 h]; nlinarith [h.aux_sym_2271])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.aux_sym_5940; positivity) (by nlinarith [h.aux_sym_2271]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← aux_sym_2604, hq.aux_sym_4277 h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((integral_le_lem_20 D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem measurable_indicator_subset_lem (hG' : O.Lift 1 (aux_sym_6937 η l) G') (hx : x = auxDef_6216 G ∨ x = G') : ∃ S, MeasurableSet S ∧ aux_sym_3054 η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.aux_lem_468 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨aux_sym_3054 η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
theorem zmod_of_measurable_indicator_lem (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs3846 (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    aux_sym_23 W (aux_sym_153 η l) (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      aux_sym_5829 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.zmod_exists_of_measurable_indicator_lem h hG hS hA hx
  refine ⟨by simpa using (hx.nnreal_card_lem_3 h hG hE _ (AuxNs2796.card_eq_lem_58 h).ge (AuxNs2796.zmod_lem_42 h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [aux_sym_5829, aux_sym_5829, hq'.aux_lem_392 h hG hq .rfl (aux_lem_14401 hE _).1.aux_decl_90]

end aux_sym_4249.aux_sym_1256.AuxNs4037
