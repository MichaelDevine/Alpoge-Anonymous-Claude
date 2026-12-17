module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureFilterNs18

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_le_lem_130 {P : Nat.Primes} {Γ : Type} {Z : aux_sym_1797 → Γ} {x t ρ : (w.A.res P).M.F} (hρ : aux_sym_34 Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (aux_decl_921 Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : aux_sym_2804 t ^ 2 + m ^ 2 - 2 * ε * m ≤ aux_sym_2804 x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + aux_sym_2804 t + 1) := by
  have hc := aux_lem_5172 (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := dist_le_lem_121 hc.1 hc.2 x
  have key := h5 ρ hρ
  have h_step_12248 : aux_decl_921 Z x = AuxNs355.proj {y | aux_sym_34 Z y} x := rfl
  rw [← h_step_12248, show aux_sym_6129 x ρ = (aux_sym_2804 x ^ 2 + aux_sym_2804 ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := aux_decl_921 Z x with h_step_493
  have hpn : aux_sym_2804 p ≤ aux_sym_2804 t + ε := by
    have := dist_triangle p t 0
    simp only [aux_sym_2804] at *
    linarith
  have hpn0 : 0 ≤ aux_sym_2804 p := dist_nonneg
  have h_step_34595 : 0 ≤ aux_sym_2804 t := dist_nonneg
  have aux_sym_6653 : 0 ≤ dist x ρ := dist_nonneg
  have aux_sym_5488 : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hx 2
  have hp2 : aux_sym_2804 p ^ 2 ≤ (aux_sym_2804 t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * aux_sym_2804 t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have h_step_35581 := dist_triangle ρ p t
  have aux_sym_989 : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg h_step_35581 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end aux_sym_10207.aux_sym_86.MeasureFilterNs18
