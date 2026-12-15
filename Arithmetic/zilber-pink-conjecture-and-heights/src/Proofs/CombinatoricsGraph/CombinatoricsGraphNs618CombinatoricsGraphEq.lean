module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree
open PlacedTensorLiouville

namespace CoreArithmeticNs3364
variable (sc : CoreArithmeticNs3364)

theorem combinatorics_graph_eq_lem_2738 : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem combinatorics_graph_le_lem_1878 : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.combinatorics_graph_eq_lem_2738
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  exact h7.trans (sc.computable_exists_lem_38 P hP).2

theorem combinatorics_graph_le_lem_1604 : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.combinatorics_graph_eq_lem_2738
  exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2

theorem log_le_lem_1052 : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.combinatorics_graph_le_lem_1878])]
  have := Real.exp_one_lt_d9
  linarith [sc.combinatorics_graph_le_lem_1878]

theorem log_le_lem_88 : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have hl := sc.log_le_lem_1052
  nlinarith [sc.log_le_fld_60]

theorem combinatorics_graph_le_lem_3096 : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.log_le_lem_1052
  nlinarith [sc.log_le_fld_60]

theorem combinatorics_graph_le_lem_1502 : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have h_step_hyp_11512 := sc.combinatorics_graph_le_lem_1878
  have hΛ := sc.ω.val_fld_550
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.artin_galois_eq_of_sum_lem_26, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.log_card_sum_le_lem_54 P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.computable_exists_lem_38 P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have core_arithmetic_eq_lem_23628 : 0 ≤ Real.log sc.Y := by linarith [sc.log_le_lem_1052]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 core_arithmetic_eq_lem_23628 (by linarith)
  nlinarith

theorem log_le_lem_180 : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have h_step_hyp_26470 : 0 < sc.G / sc.e := div_pos hG sc.polynomial_rings_lt_lem_40
  have hY : 0 < sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.prop_fld_1558.trans sc.combinatorics_graph_le_lem_1502
  have h2 := Real.log_le_log (pow_pos h_step_hyp_26470 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.log_le_lem_88]

theorem log_le_lem_1354 : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.log_le_lem_180
  have hT : 0 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  linarith

end CoreArithmeticNs3364

theorem log_le_lem_1038 {c : ℕ} (hc : 1 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs326 c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, h_step_hyp_55652, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_hyp_3552 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) val_fld_5822
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_hyp_61750 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_le_hyp_5008 (by omega)
  have hle : g.β ≤ sc.Y := h_mem_hyp_3552.trans (h_step_hyp_61750.trans (hlo.trans sc.combinatorics_graph_le_lem_1604))
  exact (Real.log_le_log (by linarith) hle).trans sc.log_le_lem_88

end AnalyticZeroFree
