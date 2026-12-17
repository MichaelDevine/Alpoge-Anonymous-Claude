module

public import Proofs.Measure.MeasurablePrimeDist3

import Proofs.Measure.MeasurableMeasureLinIndepNe4

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_23)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4037
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
  [W.IsDense]

variable {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {G' q x : aux_sym_6687 W (j + 1)}

include h hG

theorem of_nnreal_lem_95 (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • aux_sym_6937 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (AuxNs5555.of_nnreal_lem_43 (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem eq_of_nnreal_lem_197 (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : AuxNs2909 E) : aux_sym_6129 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * aux_sym_197 η := by
  have i : ∫ μ, ((α • aux_sym_6937 η l) μ * (α' • aux_sym_6937 η l) μ : ℝ) ∂measureEnnrealDef p =
      α * α' * aux_sym_197 η := by
    rw [← h.integral_eq_lem_21.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  rw [(of_nnreal_lem_95 h hG hG' hα).aux_sym_4277 h hG (of_nnreal_lem_95 h hG hG' hα') hE, i]
  push_cast; ring

theorem aux_le_lem_5166 (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : AuxNs2909 E) :
    aux_sym_2804 (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p ≤
      ∫ μ, (l / 8) ^ 2 * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.integral_eq_lem_21.1]; linarith [h.aux_sym_5940, h.aux_sym_5122.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.aux_lem_369 μ
    rcases eq_zero_or_pos (aux_sym_18 η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (aux_sym_18 η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.aux_sym_2271, h.aux_decl_269])
      simpa [aux_sym_6937, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.integral_eq_lem_21.1] at ψ
  have wpos : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5940, h.aux_sym_5122.1]
  have sq : aux_sym_2804 (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.aux_sym_2271, h.aux_decl_269]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.aux_sym_5940, h.aux_decl_269]) a).trans_eq (by ring)
    have B : (j : ℝ) * aux_sym_197 η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.aux_sym_5122.2.1, h.aux_sym_2271]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← aux_sym_2604,
      hq.aux_sym_4277 h hG hq hE, AuxNs2796.aux_eq_lem_608 h]
    nlinarith [h.aux_decl_269, ψ, h.aux_sym_5122.2.1, h.aux_sym_2271]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.aux_decl_269; positivity) sq

theorem measurable_indicator_subset_lem (hG' : O.Lift 1 (aux_sym_6937 η l) G') (hx : x = auxDef_6216 G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ aux_sym_3054 η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.aux_lem_468 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [aux_sym_6937, aux_sym_3054, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem zmod_of_measurable_indicator_lem (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : aux_sym_3054 η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs3846 (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    aux_sym_23 W (aux_sym_153 η l)
            (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      aux_sym_5829 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.zmod_exists_of_measurable_indicator_lem h hG hS hA hx
  refine ⟨by simpa using (hx.nnreal_card_lem_3 h hG hE (aux_sym_1150 p) (AuxNs2796.card_eq_lem_58 h).ge
    (AuxNs2796.zmod_lem_42 h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, aux_sym_5829, aux_sym_5829, hq'.aux_lem_392 h hG hq (ae_eq_refl _) (aux_lem_14401 hE _).1.aux_decl_90]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4037
