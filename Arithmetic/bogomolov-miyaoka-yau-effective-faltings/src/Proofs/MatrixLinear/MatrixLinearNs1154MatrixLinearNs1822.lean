import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3662ContCompactNorm

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs1154

open Arithmetic2.CoreArithmeticNs3662
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {v : Valuation Ω ℝ≥0} {μ : V → ℝ≥0}
  {W : Submodule Ω V}

structure MatrixLinearNs1822 (v : Valuation Ω ℝ≥0) (μ : V → ℝ≥0) (W : Submodule Ω V) : Prop where
  add_le : ∀ x ∈ W, ∀ y ∈ W, μ (x + y) ≤ max (μ x) (μ y)
  smul : ∀ (c : Ω), ∀ x ∈ W, μ (c • x) = v c * μ x
  eq_zero : ∀ x ∈ W, μ x = 0 → x = 0

theorem MatrixLinearNs1822.matrix_linear_eq_lem_10084 (h : AbelianHeightsNs22 v μ W) : MatrixLinearNs1822 v μ W := by
  obtain ⟨r, f, rfl, hf⟩ := h
  refine ⟨fun x hx y hy => hf.log_le_lem_14 hx hy, fun c x hx => hf.smul c hx, fun x hx h0 => ?_⟩
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 x hx
  rw [hf] at h0
  have ha : ∀ i, a i = 0 := by
    intro i
    have hle := Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff v).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem MatrixLinearNs1822.core_arithmetic_eq_zero_lem_6 (h : MatrixLinearNs1822 v μ W) : μ 0 = 0 := by
  simpa using h.smul 0 0 W.zero_mem

theorem MatrixLinearNs1822.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1822 v μ W) {x : V} (hx : x ∈ W) : μ (-x) = μ x := by
  simpa using h.smul (-1) x hx

theorem MatrixLinearNs1822.log_card_sum_le_lem_2 (h : MatrixLinearNs1822 v μ W) {ι : Type} (s : Finset ι) (z : ι → V) (hz : ∀ i, z i ∈ W) :
    μ (∑ i ∈ s, z i) ≤ s.sup fun i => μ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.core_arithmetic_eq_zero_lem_6]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (h.add_le _ (hz a) _ (Submodule.sum_mem _ fun i _ => hz i)).trans (max_le_max le_rfl ih)

theorem MatrixLinearNs1822.matrix_linear_eq_of_submodule_lem_2 (h : MatrixLinearNs1822 v μ W) {U : Submodule Ω V} (hU : U ≤ W) {x : V} (hx : x ∈ W)
    (hd : ∀ u ∈ U, μ x ≤ μ (x + u)) {u : V} (hu : u ∈ U) : μ (x + u) = max (μ x) (μ u) := by
  refine le_antisymm (h.add_le x hx u (hU hu)) (max_le (hd u hu) ?_)
  have h1 := h.add_le (x + u) (W.add_mem hx (hU hu)) (-x) (W.neg_mem hx)
  have hs : x + u + -x = u := by abel
  rw [hs, h.mvpoly_poly_eq_lem_14 hx, max_eq_left (hd u hu)] at h1
  exact h1

theorem convex_measure_exists_lem_402 (hS : IsContCompactNormExistsPred Ω V V v) (hW : AbelianHeightsNs22 v μ W) {U : Submodule Ω V} (hU : U ≤ W) {y : V}
    (hy : y ∈ W) : ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u') := by
  obtain ⟨r, s, e, e', h_mem_hyp_2146, h_eq_hyp_1750, h_step_hyp_2712⟩ := hS.sub μ W U hW hU
  rw [← h_eq_hyp_1750] at hy
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 y hy
  have key : ∀ d : Fin r → Ω, ∑ l, a l • Fin.append e e' l - ∑ i, d i • e i =
      ∑ l, (Fin.append (fun i => a (Fin.castAdd s i) - d i) fun i => a (Fin.natAdd r i)) l •
        Fin.append e e' l := by
    intro d
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_smul, Finset.sum_sub_distrib]
    abel
  refine ⟨∑ i, a (Fin.castAdd s i) • e i, ?_, fun u' hu' => ?_⟩
  · rw [← h_mem_hyp_2146]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← h_mem_hyp_2146] at hu'
  obtain ⟨c, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 u' hu'
  have linear_recurrence_eq_lem_486 := key fun i => a (Fin.castAdd s i)
  beta_reduce at linear_recurrence_eq_lem_486
  rw [linear_recurrence_eq_lem_486, key c, h_step_hyp_2712, h_step_hyp_2712]
  apply Finset.sup_le
  intro l _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (Fin.natAdd r i)))
    simp

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs1154
