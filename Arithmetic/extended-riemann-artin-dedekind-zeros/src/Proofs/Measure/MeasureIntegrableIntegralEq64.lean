module
public import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasurableMeasureIntegrable99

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
  have top : ∀ i ∈ Finset.Ico (2 * R) n, aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step (R - i)) = aux_sym_3844.aux_sym_6360 S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.aux_eq_lem_11018 S, Nat.cast_sub hn]
  push_cast; ring

theorem finset_sum_eq_lem_32 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem aux_le_lem_9291 (𝔟 : AuxNs4727 M) : 𝔟 ≤ AuxNs4727.const ⊤ :=
  AuxNs4727.aux_iff_lem_16.2 fun _ => by simp [AuxNs4727.aux_eq_lem_15885]
theorem aux_le_lem_10657 (𝔟 : AuxNs4727 M) : AuxNs4727.const ⊥ ≤ 𝔟 :=
  AuxNs4727.aux_iff_lem_16.2 fun _ => by simp [AuxNs4727.aux_eq_lem_1469]
private theorem measure_le_lem_10 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrable_lem_91 (c : AuxStruct209 M) (χ : AuxNs4727 M → ℝ) (h₀ : χ (AuxNs4727.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (AuxNs4727.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrable_le_lem c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (aux_le_lem_9291 _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (aux_le_lem_10657 _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (measure_le_lem_10 _))

theorem integral_lem_11 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) :
    Integrable (fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y - if a < 0 then y.aux_sym_181 else 0) ∧
      aux_sym_6129 x y = ∫ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y - if a < 0 then y.aux_sym_181 else 0) := by
  have e := EventuallyEq.rfl.sub (measure_le_lem_10 y.aux_sym_181) (f := fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y)
  exact ⟨(aux_sym_6440.integrable_le_lem_5 x y).congr e, (aux_sym_6440.integral_lem_11 x y).trans (integral_congr_ae e)⟩

theorem eq_of_matrix_det_lem_94 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R)
    (S : M.Sub Unit) : (AuxNs4727.const S).matrixDef_241 g z R = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z := by
  rw [AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 S hg, aux_sym_640, aux_eq_lem_2707, sum_eq_lem_866, AuxNs4727.aux_eq_lem_12304,
    Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.aux_eq_lem_11018 S]

theorem aux_eq_lem_6157 (c c' : AuxStruct209 M) : c.auxDef_7978 c' = c'.auxDef_7978 c := by
  simp only [AuxStruct209.auxDef_7978, aux_sym_876]

theorem aux_le_lem_468 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end AuxNs784
end aux_sym_10033
end aux_sym_4249
