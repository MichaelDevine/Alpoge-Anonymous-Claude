import Proofs.Topology.ZmodPrimeFilter12

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

namespace AuxNs2159

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  unfold aux_sym_2804
  linarith [dist_triangle x y 0]

theorem aux_le_lem_4502 (x y : X) : aux_sym_6129 x y ≤ aux_sym_2804 x * aux_sym_2804 y := by
  have h₁ := dist_le_lem_234 x y
  have h₂ := dist_le_lem_234 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (aux_sym_2804 x - aux_sym_2804 y)) * (dist x y + (aux_sym_2804 x - aux_sym_2804 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold aux_sym_6129
  nlinarith

end AuxNs2159

open AuxNs2159 in
theorem aux_lem_5306 : AuxNs2159 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he aux_sym_6589
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_step_12154 : (0 : ℝ) < t := by linarith [hR.aux_sym_7269]
  have h_step_27146 : 3 / t ≤ 1 := by rw [div_le_one h_step_12154]; linarith [hR.aux_sym_7269]
  have h_step_32091 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := dist_le_lem_234 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_step_40290 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) - auxDef_6913 η l / (ν - 1) ≤
      aux_sym_2804 (aux_sym_5944 p (aux_sym_118 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (aux_sym_6589 v).2.2.1).trans (aux_le_lem_4502 _ _)
    rw [(hγ σ).1, mul_comm (aux_sym_2804 _)] at h
    exact le_of_mul_le_mul_left h h_step_40290
  have aux_sym_10268 : ∀ v, aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, aux_sym_4921, -, ha⟩ := aux_sym_6589 v
    obtain ⟨h_step_5757, h_step_5799, -⟩ := hγ (aux_sym_118 _ v)
    have aux_sym_5980 := (hq (aux_sym_118 _ v)).1
    have h_step_10538 : dist (y v) (γ (aux_sym_118 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (aux_sym_118 _ v)) (γ (aux_sym_118 _ v)), dist_comm (q (aux_sym_118 _ v)) (γ (aux_sym_118 _ v))]
    have hay := dist_le_lem_234 (a v) (aux_sym_182 v • y v)
    have h_step_35261 := dist_triangle (a v) (aux_sym_182 v • y v) (γ (aux_sym_118 _ v))
    unfold aux_sym_182 at hay h_step_35261 ha
    split_ifs at hay h_step_35261 ha ⊢ with aux_sym_3543
    · rw [one_smul] at hay h_step_35261 ha
      have hr := dist_le_lem_234 (y v) (q (aux_sym_118 _ v))
      rw [hy, aux_sym_5980] at hr
      rw [hy] at hay
      linarith
    · have h_step_6520 := hH (γ (aux_sym_118 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_step_5757]; linarith)
      rw [aux_sym_10020.aux_eq_lem_14871, hy] at hay
      rw [hy] at h_step_6520
      push_cast at hay h_step_6520
      linarith
  have hsum : ∑ v : Fin (aux_sym_1709 t + 2), (aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v))) ≤
      2 * (2 * e + 2 * r₀) + aux_sym_1709 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => aux_sym_10268 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, aux_sym_2804 (a v) - ∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) =
      ∑ v, (aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_19785 : auxDef_1071 t η l ν e (2 * r₀) =
      auxDef_6913 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + aux_sym_1709 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold auxDef_1071
    ring
  rw [h_step_19785]
  linarith

end aux_sym_5167.E.AuxNs6720
