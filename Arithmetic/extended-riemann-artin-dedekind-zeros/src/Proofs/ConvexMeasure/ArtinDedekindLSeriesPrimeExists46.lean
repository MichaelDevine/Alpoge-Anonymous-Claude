module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogPrimeSum
public import Proofs.CombinatoricsGraph.ArtinDedekindLSeriesProdLtPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem prime_exists_lem_46 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (primeProdPrimeDef_2 Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (primeProdPrimeDef_2 Q A α) := by
  obtain ⟨c0, hc0⟩ := zmod_prop_of_log_prime_lem hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' h_le_hyp_10924 hch
  have h_le_hyp_10988 : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have h_eq_hyp_1426 : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_10926 := hm.prop_fld_696
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := h_le_hyp_10926.trans hm.core_arithmetic_le_lem_4808
  have val_fld_1558 : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) h_eq_hyp_1426).trans hm.prop_fld_548
  have h_dvd_hyp_98 : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 4).trans val_fld_1558
  have val_fld_1694 : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at h_dvd_hyp_98 ⊢; linarith
  have hr := hm.exp_eventually_lem_18
  simp only [ConvexMeasureNs326, ArtinGaloisNs1314] at hr
  have h_mem_hyp_3552 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_mem_hyp_3552
  have val_fld_1524 : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have h_sum_le_hyp_100 : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have h_le_hyp_2956 : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := val_fld_1558
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt h_le_hyp_2956)
    have h_log_sqrt_eq_hyp : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 val_fld_2864
    have h_log_height_hyp_12 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos h_log_sqrt_eq_hyp
      rw [Real.log_sqrt val_fld_2864.le] at h1
      linarith
    have hss := Real.mul_self_sqrt val_fld_2864.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left h_log_height_hyp_12 (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize h_step_hyp_27284 : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← h_step_hyp_27284]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ IsPrimeLePred18 (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1),
        MatrixLinearNs1134 (fun ω k => X k ω) →
        N * ∑ α ∈ A, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) :=
    fun A Ps hPs h_sum_hyp_258 => hc0 c' h_le_hyp_10988 w hw sc g S z hm σ N a q Ω hfr J A Ps hPs h_sum_hyp_258
  obtain ⟨m, Q, h_step_hyp_58940, IsTensorLiouvillePropPred10⟩ := CombinatoricsGraphNs358.core_arithmetic_exists_lem_312 ch sc.T u z S q q' _ val_fld_2864 val_fld_1524 hu h_le_hyp_10924
    hfr.log_le_fld_12 hm.core_arithmetic_le_lem_4808 h_sum_le_hyp_100 (fun E hE => log_sum_le_of_prime_lem_60 val_fld_1694 E hE) hG
  have h_mem_hyp_1032 : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => CombinatoricsGraphNs358.combinatorics_graph_le_of_prime_lem_8 val_fld_2864.le (h_step_hyp_58940.mem j)
  have h_log_hyp_64 : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => val_fld_1524.trans (Real.log_le_log (by linarith) (h_mem_hyp_1032 j).1)
  have h_step_hyp_29872 := CombinatoricsGraphNs358.log_le_of_prime_lem_4 val_fld_2864.le hu h_le_hyp_10924 hfr.log_le_fld_12 (by linarith)
    (fun j => (h_mem_hyp_1032 j).2) h_step_hyp_58940.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = CombinatoricsGraphNs358.pp Q j :=
    CombinatoricsGraphNs358.prod_lt_of_prime_lem Q
  refine ⟨m, Q, fun j => CombinatoricsGraphNs358.primeDef_170 ch sc.T u q q' Q j, ?_, h_step_hyp_58940.inj, h_mem_hyp_1032, ?_,
    fun j => ?_, h_step_hyp_58940.wittSubspaceDef_534, ?_⟩
  · have := CombinatoricsGraphNs358.log_le_of_prime_lem Q h_log_hyp_64 m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (CombinatoricsGraphNs358.pp Q m) := by
      rw [CombinatoricsGraphNs358.prime_prod_le_lem_6 Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [CombinatoricsGraphNs358.primeDef_170, Finset.mem_filter, hpp]
  · intro α hα
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have h_ne_zero_hyp_1986 : (0 : ℝ) < q' α := by exact_mod_cast h_le_hyp_10924 α
    have hu0 : 0 < u := by linarith
    have h_eq_hyp_1120 : ∃ j, ¬ ((CombinatoricsGraphNs358.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, IsTensorLiouvillePropPred10 α hα⟩
    have hk : ¬ ((CombinatoricsGraphNs358.pp Q (Nat.find h_eq_hyp_1120) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec h_eq_hyp_1120
    have artin_galois_eq_lem_8704 : Nat.find h_eq_hyp_1120 ≤ m := Nat.find_min' h_eq_hyp_1120 (IsTensorLiouvillePropPred10 α hα)
    have hlt : ∀ j < Nat.find h_eq_hyp_1120, (CombinatoricsGraphNs358.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min h_eq_hyp_1120 hj)
    have hanti : ∀ i j, i ≤ j → (CombinatoricsGraphNs358.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (CombinatoricsGraphNs358.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij h_le_hyp_7938 =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast CombinatoricsGraphNs358.prime_le_lem_50 Q hij) val_fld_2864.le) h_ne_zero_hyp_1986.le) hu0.le) h_le_hyp_7938
    generalize Nat.find h_eq_hyp_1120 = k at hk artin_galois_eq_lem_8704 hlt
    have mvpoly_poly_tot_deg_le_lem_206 : primeProdPrimeDef_2 Q (fun j => CombinatoricsGraphNs358.primeDef_170 ch sc.T u q q' Q j) α =
        CombinatoricsGraphNs358.pp Q k := by
      unfold primeProdPrimeDef_2 CombinatoricsGraphNs358.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CombinatoricsGraphNs358.primeDef_170, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [mvpoly_poly_tot_deg_le_lem_206]
    have hp0 : (0 : ℝ) < CombinatoricsGraphNs358.pp Q k := by exact_mod_cast CombinatoricsGraphNs358.prime_le_lem_76 Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with core_arithmetic_exists_lem_758 | core_arithmetic_exists_lem_758
      · subst core_arithmetic_exists_lem_758
        simpa [CombinatoricsGraphNs358.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := CombinatoricsGraphNs358.combinatorics_graph_eq_of_prime_lem_14 Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel core_arithmetic_exists_lem_758] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ CombinatoricsGraphNs358.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h_mem_hyp_1032 _).2 hp1) h_ne_zero_hyp_1986.le) hu0.le) hF
    · push_neg at hk
      have diff_on_diff_exists_lem_8 := Real.log_lt_log polynomial_rings_eq_lem_1442 hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 val_fld_2864) h_ne_zero_hyp_1986).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 val_fld_2864).ne' h_ne_zero_hyp_1986.ne', Real.log_mul hp0.ne' val_fld_2864.ne', ← h_step_hyp_27284,
        Real.log_pow] at diff_on_diff_exists_lem_8
      have h_step_hyp_55652 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972)
      push_cast at diff_on_diff_exists_lem_8
      linarith

end ArtinDedekindLSeries
