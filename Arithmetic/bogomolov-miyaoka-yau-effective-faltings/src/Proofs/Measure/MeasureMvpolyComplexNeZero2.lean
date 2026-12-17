import Proofs.Convex.ConvexMeasureMvpolyEq
import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ}

theorem mvpoly_dist_ne_zero_of_complex_lem_2 (aux_sym_10411 : AuxNs4035) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * aux_sym_177 Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ aux_sym_177 Δ ξ ≤ K * aux_sym_177 Δ ζ := by
  obtain ⟨c, hc, h⟩ := aux_sym_10411 n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := lt_of_complex_lem_25 ξ
  have hζ' := lt_of_complex_lem_25 ζ
  have hpos : 0 < aux_sym_177 Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((mvpoly_eval_iff_lem_2 Δ ξ).1 hpos)
  have hr : c * aux_sym_177 Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + aux_sym_1914 ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, aux_sym_177]
    gcongr
    · exact aux_le_lem_1620 ξ
    · exact Nat.le_succ _
  have aux_sym_3753 : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have h_step_6520 : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (le_of_norm_lem_4 aux_sym_3753) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [aux_sym_177, aux_sym_177, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + aux_sym_1914 ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem dist_norm_le_of_complex_lem_4 (sh : mvpolyComplexDerivDef_4) (aux_sym_10411 : AuxNs4035) {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n}
    (hU : U.mvpolyEvalDef_9) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.AuxNs3221 (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.auxDef_2664 (ball ξ r) σ → r ≤ c * aux_sym_177 U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, aux_sym_177 U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, h_step_55273⟩ := mvpoly_dist_ne_zero_of_complex_lem_2 aux_sym_10411 U.Δ
  obtain ⟨b, C, hC, hb⟩ := norm_le_of_complex_lem_51 hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * aux_sym_177 U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < aux_sym_177 U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨h_step_19365, h_step_11501⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := eq_of_convex_mvpoly_lem_2 sh hU isOpen_ball (convex_ball ξ (c * aux_sym_177 U.Δ ξ))
    (fun z hz => (h_step_55273 ξ z hz).1) h_step_19365 (h_step_11501.symm ▸ hs hξ)
  rw [h_step_11501] at e
  have heq : EqOn τ σ (ball ξ r) :=
    aux_lem_12070 sh hU (aux_lem_15370 hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have aux_sym_7917 : ∀ z ∈ ball ξ (c * aux_sym_177 U.Δ ξ), aux_sym_177 U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * aux_sym_177 U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (h_step_55273 ξ z hz).2
      _ = K ^ b * (aux_sym_177 U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * aux_sym_177 U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / aux_sym_177 U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ aux_sym_177 U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [aux_sym_7917 z hz, aux_sym_7917 ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ aux_sym_177 U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / aux_sym_177 U.Δ ξ ^ b / (c * aux_sym_177 U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end aux_sym_5167.aux_sym_7962.AuxNs362
