import Proofs.LaurentSeries.LaurentAlgHomSubalgebra
import Proofs.LaurentSeries.LaurentComplexDerivEq
import Proofs.Calculus.ComplexDerivNhds4

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.LaurentComplexNs3

open aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633 LaurentAlgHomNs

theorem complex_norm_ne_zero_of_laurent_lem {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → aux_sym_636 y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem hy y.order hk
  have aux_sym_398 := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at aux_sym_398
  obtain ⟨ε, hε, aux_sym_8036⟩ := aux_sym_398
  refine ⟨ε, hε, fun s hs h_step_11817 h => ?_⟩
  have := aux_sym_8036 (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = aux_sym_636 y s from rfl, h, zero_mul])

theorem eq_zero_of_laurent_complex_lem_2 {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → aux_sym_636 y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, aux_sym_8036⟩ := complex_norm_ne_zero_of_laurent_lem hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have aux_sym_9449 : 0 < t := by positivity
  have h_step_15519 : t < ε := by have := min_le_left ε δ; linarith
  have h_step_54808 : t < δ := by have := min_le_right ε δ; linarith
  have aux_sym_1270 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg aux_sym_9449.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast aux_sym_9449.ne'
  exact aux_sym_8036 t hs0 (by rw [aux_sym_1270]; exact h_step_54808) (h t hs0 (by rw [aux_sym_1270]; exact h_step_15519))

theorem complex_deriv_of_laurent_lem {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) :
    DifferentiableOn ℂ (aux_sym_636 y) (ball 0 1 \ {0}) := fun _ hs =>
  (LaurentComplexNs.laurent_complex_of_norm_lem hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem complex_dist_eq_zero_of_laurent_lem {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | aux_sym_636 y s = 0}.Countable := by
  have hiso := ComplexDerivNs14.ne_zero_of_complex_lem_17 one_pos (complex_deriv_of_laurent_lem hy)
    (complex_norm_ne_zero_of_laurent_lem hy hy0)
  have hc := ComplexDerivNs14.complex_dist_lem_9 (r := 1) (S := {t | aux_sym_636 y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem complex_deriv_of_laurent_lem_2 {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (aux_sym_636 y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (aux_sym_636 y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ aux_sym_1270 => by rw [hs] at aux_sym_1270; exact aux_sym_1270⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ h_step_16013 => ?_⟩
      rw [Set.mem_singleton_iff] at h_step_16013
      rw [h_step_16013, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖aux_sym_636 y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have aux_sym_398 := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at aux_sym_398
    obtain ⟨ε, hε, hle⟩ := aux_sym_398
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht aux_sym_1270 => (hle ht aux_sym_1270).le⟩
  obtain ⟨g, hg, hgf⟩ := ComplexDerivNs14.complex_deriv_eq_of_norm_lem_4 hS
    (complex_deriv_of_laurent_lem hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : aux_sym_636 y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht h_step_16013
      exact (hgf t ⟨ht.2, h_step_16013⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.LaurentComplexNs3
