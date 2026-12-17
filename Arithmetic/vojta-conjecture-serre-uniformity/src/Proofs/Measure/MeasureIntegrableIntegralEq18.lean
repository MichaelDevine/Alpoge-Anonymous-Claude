module

public import Proofs.Measure.MeasurePolyMatrix6
import Proofs.Measure.MeasurableMeasureIntegrable21

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs784
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem finset_sum_eq_lem_154 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z + (n - R) * aux_sym_3844.aux_sym_6360 S = ∑ i ∈ Finset.range n, aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.aux_eq_lem_11018]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem finset_sum_eq_lem_32 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem aux_le_lem_9291 (𝔟 : AuxNs4727 M) : 𝔟 ≤ AuxNs4727.const ⊤ := AuxNs4727.aux_iff_lem_16.2 fun e => le_top.trans (AuxNs4727.aux_eq_lem_15885 e).ge
theorem aux_le_lem_10657 (𝔟 : AuxNs4727 M) : AuxNs4727.const ⊥ ≤ 𝔟 := AuxNs4727.aux_iff_lem_16.2 fun e => (AuxNs4727.aux_eq_lem_1469 e).le.trans bot_le

private theorem measure_le_lem_10 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_lem_91 (c : AuxStruct209 M) (χ : AuxNs4727 M → ℝ) (h₀ : χ (AuxNs4727.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (AuxNs4727.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_le_lem c.anti c.fin (fun a ha => (aux_le_lem_9291 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (aux_le_lem_10657 _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ measure_le_lem_10 _))

theorem integral_lem_11 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) :
    Integrable (fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y - if a < 0 then y.aux_sym_181 else 0) ∧
      aux_sym_6129 x y = ∫ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y - if a < 0 then y.aux_sym_181 else 0) :=
  ⟨(x.integrable_le_lem_5 y).congr (EventuallyEq.rfl.sub (measure_le_lem_10 _)),
    (x.integral_lem_11 y).trans (integral_congr_ae (EventuallyEq.rfl.sub (measure_le_lem_10 _)))⟩

theorem eq_of_matrix_det_lem_94 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R)
    (S : M.Sub Unit) : (AuxNs4727.const S).matrixDef_241 g z R = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z := by
  rw [← AuxNs4727.aux_eq_lem_10030 hg _ hz, AuxNs4727.aux_eq_lem_1293 hg]

theorem aux_eq_lem_6157 (c c' : AuxStruct209 M) : c.auxDef_7978 c' = c'.auxDef_7978 c := by simp only [AuxStruct209.auxDef_7978, aux_sym_876]

theorem aux_le_lem_468 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end AuxNs784
end aux_sym_10033
end aux_sym_4249
