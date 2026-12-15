module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeProdStruct
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLog
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs96CombinatoricsGraphPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeSum
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogExpPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field AnalyticZeroFree.CoreArithmeticNs532 AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs192

set_option maxHeartbeats 800000 in
theorem log_exp_mem_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : IsExpGaloisExistsPred L)
    (h_step_hyp_9172 : IsLogGaloisExistsPred L) (hC : IsLogCardExistsPred4 L) (hR : IsPrimeCardExistsPred2 L) (h_step_hyp_19436 : IsCardGaloisExistsPred L) :
    ∃ c c' IsSumEqPred54 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : CombinatoricsGraphNs232 L) (m : ℕ) (q₀ : Nat.Primes)
      (P : PrimeProdStruct w c c' IsSumEqPred54 cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, idealDiscrPrimeDef L σ p * Real.log p *
          (integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integralDef_44 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, polynomial_rings_eq_lem_148⟩ := h_step_hyp_9172
  obtain ⟨IsSumEqPred54, hineq⟩ := prime_card_le_lem_12 L hH hC hR h_step_hyp_19436
  obtain ⟨cH, h_step_hyp_23306⟩ := log_card_le_of_galois_lem L hH
  refine ⟨c, c', IsSumEqPred54, cH, hc, 10 ^ 7 * ((c : ℝ) + IsSumEqPred54 + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, scheme_eq_lem_284, iA, artinGaloisDef_970, F, inf_place_fld_8, core_arithmetic_exists_lem_758, hkle, h_step_hyp_12678, h_le_hyp_14792, supp_coeff_le_of_mvpoly_poly_lem_80, h_analytic_hyp_18, h1, h0, h_step_hyp_3272, h_eq_hyp_1120, h_step_hyp_11026, hFa, h_mono_hyp_30,
    h_has_deriv_hyp_4, hsum, hn, h_eq_hyp_8302⟩ := polynomial_rings_eq_lem_148 w m P.ℓ P.sc P.sc₁ P.g P.Lp P.prop_fld_1218 P.prop_fld_1668 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.artin_galois_le_lem_1012 P.val_fld_244 P.artin_galois_le_lem_1856 P.log_sqrt_le_fld P.prop_fld_1780 P.prop_fld_852 P.prop_fld_1322 P.prop_fld_1096 P.exp_le_fld_14
    P.prop_fld_304
  clear polynomial_rings_eq_lem_148
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := P.prop_fld_1668.trans P.prop_fld_1780
  have hm0 : (0 : ℝ) < m := by linarith only [matrix_linear_eq_zero_lem_508]
  have hβ := P.g.val_fld_5168
  have hη := P.g.val_fld_6058
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have matrix_eq_lem_588 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_lt_hyp_842 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast h_lt_hyp_842
  obtain ⟨val_fld_588, h_le_hyp_5912, hZT, h_log_card_le_hyp_24, h_exp_le_hyp_120, -, -, h_exp_hyp_134, h_abs_le_hyp_20, -, h_le_hyp_7224, h_step_hyp_25622, h_le_hyp_14900, h_log_card_le_hyp_2, h_lt_hyp_496, -, h_log_ne_zero_hyp, h_mem_hyp_2258,
    h_le_hyp_7728, h_norm_sum_le_hyp_2, hlq, h_step_hyp_40126, hY⟩ := log_exp_le_of_prime_lem P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_step_hyp_31898
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_step_hyp_868
  have h_exp_le_hyp_154 : 2 ≤ vr := P.exp_le_fld_6
  set j₀ := β * vr with prop_fld_236
  set wd := j₀ * (m : ℝ) ^ c with h_deriv_hyp_20
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with IsConvexMeasureExistsPred82
  have h_eq_hyp_7906 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have val_fld_2864 : 100 ≤ T := P.sc.artin_galois_le_lem_1846
  have h_card_le_hyp_94 : (4 * Z) ^ Fintype.card w.D ≤ T := P.card_le_fld_2
  have h_step_hyp_34118 : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_le_fld_14
  have h_step_hyp_46764 : 32 * (c : ℝ) * m ≤ Z := P.prop_fld_218
  have : NeZero P.matrix_linear_exists_lem_1364 := ⟨by omega⟩
  have h_log_le_hyp_786 : 0 ≤ Real.log (P.matrix_linear_exists_lem_1364 : ℝ) := Real.log_nonneg (by exact_mod_cast h_le_hyp_14900)
  obtain ⟨submoduleDef_162, hgq⟩ : ∃ submoduleDef_162 : ℕ → ℕ, ∀ n, submoduleDef_162 n + 1 = P.sumDef_204 n :=
    ⟨fun n => P.sumDef_204 n - 1, fun n => Nat.sub_add_cancel (P.prop_fld_956 n)⟩
  have h_eq_hyp_9244 : ∀ n, (↑(submoduleDef_162 n) + 1 : ℝ) = (P.sumDef_204 n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨h_eq_hyp_5226, h_step_hyp_61688, prop_fld_2202⟩ := log_card_le_of_prime_lem_2 P hc
  have h_log_le_hyp_1004 : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((submoduleDef_162 n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) h_log_card_le_hyp_2
    rw [hgq]; exact_mod_cast h_step_hyp_25622 n hn
  have h_step_hyp_27420 : w.ArtinGaloisNs2642 cH P.sc₁ P.g P.T' := by
    have h := P.val_fld_5444; unfold CombinatoricsGraphNs232.ArtinGaloisNs2642 ArtinGaloisNs1314 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have h_mem_hyp_3576 : ∀ α, Nonempty (w.ConvexMeasureNs1206 P.sc₁ 1 (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) (P.g.sumDef_520 (iA α) (artinGaloisDef_970 α))) := by
    intro α
    have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
    rw [← P.g.convex_measure_eq_lem_6636 hb.2.2.2.2.2]
    refine h_step_hyp_23306 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.prop_fld_362) (by rw [P.e₁]; exact P.prop_fld_1946) h_step_hyp_27420
      (by rw [P.G₁]; exact P.prop_fld_1576) (by rw [P.τ₁]; exact P.prop_fld_310) (by rw [P.τ₁]; exact P.prop_fld_836) _ _
      (WittSubspaceNs8.measurable_lt_lem_22 _ (fun i => ?_)) (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) ?_ ?_
    · rw [P.n₁]; unfold CoreArithmeticNs2422.convexMeasureDef_346; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.prop_fld_828 _ hb.2.2.1
    · rw [P.T₁]; exact h_log_le_hyp_1004 _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.ConvexMeasureNs1206 P.sc σ P.matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))) := by
    intro α
    have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
    rw [← (scheme_eq_lem_284 α).convex_measure_eq_lem_3608 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_step_hyp_23306 w σ P.sc P.g P.T' P.prop_fld_362 P.prop_fld_1946 P.val_fld_5444 P.prop_fld_1576 P.prop_fld_310 P.prop_fld_836 _ _
      (WittSubspaceNs8.measurable_lt_lem_22 _ (fun i => ?_)) (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) ?_ h_log_card_le_hyp_2
    · rw [P.n_eq]; unfold TowerConstants.convexMeasureDef_840 TowerConstants.card_le_lem_910; dsimp only
      have := (scheme_eq_lem_284 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstants.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.prop_fld_1104
  have prop_fld_1008 := fun α => (h_mem_hyp_3576 α).some
  have JB := fun α => (hJB α).some
  obtain ⟨h_step_hyp_15192, h_le_hyp_15198⟩ := h_eq_hyp_8302 1 σ P.matrix_linear_exists_lem_1364 submoduleDef_162 P.prop_fld_550 P.log_le_fld_26
    (fun α => by
      have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
      obtain ⟨hA1, hA2⟩ := P.prop_fld_1134 (scheme_eq_lem_284 α).n hb.2.2.1
      refine ⟨by rw [h_eq_hyp_9244]; exact hA1, ?_, by rw [h_eq_hyp_9244]; exact hA2⟩
      rw [hgq]; exact h_step_hyp_25622 _ hb.2.2.1) prop_fld_1008 JB
  have htA : ∀ α, artinGaloisDef_970 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (artinGaloisDef_970 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_hyp_18 α
    linarith only [h2, h3, h4, h_step_hyp_34118, ha0]
  have h_le_hyp_10824 : 4 * j₀ ≤ a := by
    have h_le_hyp_14694 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [matrix_linear_eq_zero_lem_508]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [h_le_hyp_14694, matrix_eq_lem_588]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, h_deriv_hyp_20]; ring
  have hD : ∀ α, MeasurableMonoStruct (r α) ((scheme_eq_lem_284 α).n) (F α) (scheme_eq_lem_284 α).IsSumLePred6 m c M j₀ vr a (vr * j₀) := fun α =>
    { prop_fld_190 := (supp_coeff_le_of_mvpoly_poly_lem_80 α).1
      r_le := (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1
      prop_fld_554 := fun μ h => (h_step_hyp_11026 α μ h).1
      matrix_linear_iff_lem_222 := fun μ h => (h_step_hyp_11026 α μ h).2.trans (min_le_left _ _)
      prop_fld_2396 := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (h_step_hyp_11026 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      prop_fld_2164 := hFa α
      mono_eq_fld := fun μ hμ μ' hμ' h => h_mono_hyp_30 α μ μ' hμ h
      measurable_fld_4 := h_eq_hyp_1120 α
      val_fld_176 := core_arithmetic_eq_lem_15746 _
      prop_fld_1208 := fun μ => (core_arithmetic_le_lem_1080 _ μ).1
      matrix_linear_le_lem_810 := fun μ => (core_arithmetic_le_lem_1080 _ μ).2
      prop_fld_1186 := fun μ h => core_arithmetic_eq_zero_of_exp_lem _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left h_exp_hyp_134 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [prop_fld_236]; ring
        linarith only [e1, e2, h])
      prop_fld_344 := fun μ h => h_has_deriv_hyp_4 α μ h.1 h.2
      val_fld_5414 := by positivity
      prop_fld_282 := by
        have e1 := mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, h_le_hyp_10824]
      prop_fld_1096 := by linarith only [h_exp_le_hyp_154]
      top_le := le_rfl }
  have h_lt_hyp_742 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have h_mem_hyp_2668 : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, h_step_hyp_2560⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have h_lin_indep_not_hyp : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    convex_measure_le_lem_3062 (hD α) (div_pos (mul_pos (by linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 α).1]) ha0) (h_lt_hyp_742 Q))
  have h_le_hyp_888 : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [h_step_hyp_2560]; split_ifs with h
    · exact Or.inr ⟨h, ((h_lin_indep_not_hyp α Q).2.trans (min_le_right _ _)).trans h_le_hyp_888⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [h_step_hyp_2560]; split_ifs
    exacts [(h_lin_indep_not_hyp α Q).1, le_rfl]
  have h_step_hyp_40234 : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [h_step_hyp_2560]; split_ifs
    · have h := (h_lin_indep_not_hyp α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (h_lt_hyp_742 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (h_lt_hyp_742 Q).le
  have h_eq_hyp_6070 : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (artinGaloisDef_970 α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    artin_galois_le_lem_2076 hc1 hm0 hmM ha0 (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 (h_step_hyp_3272 α).1 (h_analytic_hyp_18 α) hQ
  obtain ⟨p₀, hp₀⟩ := artin_galois_eq_of_prime_lem_116 (L := L) P.prop_fld_272
  have hQs : ∀ Q ∈ P.Qs, CoreArithmeticNs3170 L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (artinGaloisDef_970 α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.prop_fld_258 Q hQ
    refine ⟨P.prop_fld_710 Q hQ, fun h => ?_, by linarith only [hhi, h_le_hyp_5912], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, h_exp_le_hyp_120]
    · have h_norm_lt_hyp_22 := h_eq_hyp_6070 _ (h_step_hyp_46764.trans hlo.le) α
      have : 0 ≤ β * Real.exp (artinGaloisDef_970 α * P.g.η) := by positivity
      linarith only [h_norm_lt_hyp_22, this]
  have hPs : ∀ p ∈ combinatorics_graph_eq_lem_5732 σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.artinGaloisDef_1328 < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (artinGaloisDef_970 α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (artin_galois_eq_of_prime_lem_64 σ S p).1 hp
    obtain ⟨h32, h_step_hyp_57490⟩ := h_mem_hyp_2668 _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [h_step_hyp_57490, val_fld_588]) _).trans h_card_le_hyp_94,
      h_eq_hyp_6070 _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.artinGaloisDef_1328 ≤ ℓ := P.artin_galois_le_lem_1856
      have matrix_linear_eq_lem_9940 : ℓ ≤ m := P.prop_fld_1780
      linarith only [e2, matrix_linear_eq_lem_9940, e1, h32]
    · have := (P.prop_fld_258 _ hmem).1; linarith only [this, h_step_hyp_57490]
  have h_step_hyp_58384 : ∀ α, submoduleDef_162 (scheme_eq_lem_284 α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (scheme_eq_lem_284 α).n * P.v₁ :=
    fun α => by rw [hgq, P.prop_fld_952, P.prod_mem_fld]
  have h_step_hyp_9182 : ∀ α, P.matrix_linear_exists_lem_1364 = (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) * 2 ^ (P.e (2 * m) - P.e (scheme_eq_lem_284 α).n) := fun α => by
    rw [hgq]; exact h_eq_hyp_5226 _ (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1
  have hu : ∀ α, T ^ IsSumEqPred54 * ((q₀ : ℕ) : ℝ) ^ ((((scheme_eq_lem_284 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (scheme_eq_lem_284 α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.card_le_fld_26 _ (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1
  have hv₁ : T ^ IsSumEqPred54 ≤ (P.v₁ : ℝ) := by rw [P.prop_fld_94]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (IsSumEqPred54 * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.prod_mem_fld]; exact P.prop_fld_2150
  have matrix_linear_eq_lem_13028 : (Fintype.card w.D : ℝ) * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.log_le_fld_26 (by positivity)
  have h_le_hyp_12520 : ((m : ℝ) ^ c') ^ IsSumEqPred54 ≤ β := by rw [← pow_mul]; exact P.witt_subspace_le_lem_648
  have h_step_hyp_59874 : 2 * (m : ℝ) ^ c' * a * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.sum_prop_of_mvpoly_poly_lem_4
  have h_log_hyp_236 : ∀ α, Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) ≤ Real.log (P.matrix_linear_exists_lem_1364 : ℝ) := fun α => by
    rw [h_eq_hyp_9244]; exact (prop_fld_2202 _ (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1).2
  have h_log_le_hyp_824 : ∀ α, 0 ≤ Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1 : ℝ) := fun α => by
    rw [h_eq_hyp_9244]; exact (prop_fld_2202 _ (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1).1
  have h_step_hyp_7750 : (0 : ℝ) ≤ ℓ := by linarith [P.prop_fld_1668]
  have h_cont_hyp_6 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg h_step_hyp_7750 c
  have hX2 : 0 ≤ 2 * a * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) := mul_nonneg (by positivity) h_log_le_hyp_786
  have h_sum_hyp_348 : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) ≤ k * (2 * a * Real.log (P.matrix_linear_exists_lem_1364 : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le) (h_log_hyp_236 α) (h_log_le_hyp_824 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le h_cont_hyp_6 : (0 : ℝ) ≤ a * ℓ ^ c)
    have matrix_linear_eq_lem_9940 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) h_cont_hyp_6
    linarith only [e1, e2, matrix_linear_eq_lem_9940, h_sum_hyp_348, h_step_hyp_59874]
  have h_step_hyp_40508 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) h_cont_hyp_6 : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) := mul_nonneg (by positivity) h_log_le_hyp_786
    have matrix_linear_eq_lem_9940 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) h_cont_hyp_6
    linarith only [e1, e2, matrix_linear_eq_lem_9940, h_step_hyp_59874]
  have h_step_hyp_42764 : β ≤ j₀ := by rw [prop_fld_236]; nlinarith only [h_exp_le_hyp_154, hβ]
  have h_mem_hyp_2266 : β ≤ a := by linarith only [h_step_hyp_42764, h_le_hyp_10824, hβ]
  have h_le_hyp_3818 : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [val_fld_2864])
    linarith only [this, h_mem_hyp_2266, ha0]
  have h_le_hyp_14214 : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left h_abs_le_hyp_20 hβ.le
    linarith only [this, h_step_hyp_34118, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.val_fld_6252 P.prop_fld_2004 σ q₀ p₀ hp₀
    P.prop_fld_272 P.prop_fld_2394 (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.prop_fld_304) P.Lp scheme_eq_lem_284 iA artinGaloisDef_970
    P.core_arithmetic_ne_lem_180 P.exp_le_fld_16 (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.2) h1 h0 (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (scheme_eq_lem_284 α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (scheme_eq_lem_284 α).n)) P.v₁ (fun α => submoduleDef_162 (scheme_eq_lem_284 α).n + 1)
    P.matrix_linear_exists_lem_1364 ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) h_step_hyp_58384 h_step_hyp_9182 hu hv₁ hN₀ matrix_linear_eq_lem_13028 P.card_le_fld prop_fld_1008 JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ h_step_hyp_15192 h_le_hyp_15198 (one_le_pow₀ (by linarith)) h_le_hyp_12520 hDA h_step_hyp_40508 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [matrix_linear_eq_zero_lem_508]))) (combinatorics_graph_eq_lem_5732 σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => h_step_hyp_40234 α p.1.P) (fun p => div_nonneg (by positivity) (h_lt_hyp_742 _).le) (2 * a) h_le_hyp_3818 h_le_hyp_14214
    (fun α => le_of_eq_of_le (h_analytic_hyp_18 α).symm (mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le))
  have h_step_hyp_45776 : ∀ α, r α * a = P.g.β * Real.exp ((artinGaloisDef_970 α : ℝ) * P.g.η) := h_analytic_hyp_18
  simp only [← h_step_hyp_45776, Fintype.card_fin] at hI
  let SchemesCurvesNs400 : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).wittSubspaceDef_534 (r α * a) (s α Q) (Q : ℕ) +
    ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).wittSubspaceDef_534 (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    IsSumEqPred54 * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * SchemesCurvesNs400 Q ≤
      (∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := log_sum_mem_of_prime_lem w σ S SchemesCurvesNs400
    have e2 := log_sum_mem_of_prime_lem w σ S HH
    calc _ = ∑ p ∈ combinatorics_graph_eq_lem_5732 σ S, w.galoisLogCardDef p * SchemesCurvesNs400 p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ combinatorics_graph_eq_lem_5732 σ S, w.galoisLogCardDef p * HH p.1.P +
          k * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.prod_mem_fld] at hI'
  let artinGaloisDef_710 : Nat.Primes → ℝ := fun Q => integralDef_44 ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    integralDef_44 (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let IsAbsLePred110 : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((scheme_eq_lem_284 α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have h_le_hyp_5262 : 0 ≤ inf_place_fld_8 := le_trans (div_nonneg hm0.le h_cont_hyp_6) h_step_hyp_12678
  have h_coeff_eq_zero_hyp : inf_place_fld_8 * j₀ / wd ≤ 1 := artin_galois_le_lem_1348 hc matrix_linear_eq_zero_lem_508 (by positivity) h_le_hyp_14792
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * inf_place_fld_8 * a * (Real.log (Q : ℕ) * artinGaloisDef_710 Q) - Real.log (Q : ℕ) * IsAbsLePred110 Q ≤
      Real.log (Q : ℕ) * SchemesCurvesNs400 Q := by
    intro Q hQ
    have h_le_hyp_7574 : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (h_mem_hyp_2668 Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := convex_measure_prop_of_exp_lem_24 scheme_eq_lem_284 iA artinGaloisDef_970 P.core_arithmetic_ne_lem_180 (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (inf_place_fld_8 := inf_place_fld_8)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_hyp_18 h_eq_hyp_7906 hm0 rfl h_le_hyp_5262 h_coeff_eq_zero_hyp h_cont_hyp_6
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le; linarith only [e1])
                (by positivity) h_le_hyp_7574
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (h_step_hyp_3272 α).1)
      (div_nonneg hβ.le (by linarith only [val_fld_2864])) s
      (fun α Q' _ => by
        rw [h_step_hyp_2560]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have h_coeff_eq_hyp_48 : ∀ Q : Nat.Primes, 0 ≤ idealDiscrPrimeDef L σ (Q : ℕ) ∧ idealDiscrPrimeDef L σ (Q : ℕ) ≤ 1 :=
    fun Q => artin_galois_le_lem_44 σ _
  have h_eq_hyp_4264 : (∑ α, r α) * inf_place_fld_8 * a * ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * artinGaloisDef_710 Q -
      ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * IsAbsLePred110 Q ≤
      ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * SchemesCurvesNs400 Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (h_coeff_eq_hyp_48 Q).1
    calc _ = idealDiscrPrimeDef L σ (Q : ℕ) * ((∑ α, r α) * inf_place_fld_8 * a * (Real.log (Q : ℕ) * artinGaloisDef_710 Q) -
          Real.log (Q : ℕ) * IsAbsLePred110 Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h_step_hyp_38058 : ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        IsSumEqPred54 * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (h_coeff_eq_hyp_48 Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.log_le_fld_24
    gcongr
  have hX := log_prime_sum_le_lem_14 (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := idealDiscrPrimeDef L σ) (by positivity) (by linarith only [matrix_linear_eq_zero_lem_508]) (by positivity) (fun p => artin_galois_le_lem_44 σ p)
  obtain ⟨h_lt_hyp_746, h_eq_hyp_4278⟩ := log_prime_sum_le_lem_4 ⌈8 * (4 * (c : ℝ)) * m⌉₊ val_fld_588
  have hS0 : ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (h_coeff_eq_hyp_48 Q).2) ?_
    linarith only [h_lt_hyp_746, hZT]
  have hS1 : ∑ Q ∈ S, idealDiscrPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (h_coeff_eq_hyp_48 Q).2) (h_lt_hyp_742 Q).le) ?_
    linarith only [h_eq_hyp_4278, h_log_card_le_hyp_24]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_hyp_496
  have h_ne_zero_hyp_96 : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have h_log_sum_hyp : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((scheme_eq_lem_284 α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (IsSumEqPred54 : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(supp_coeff_le_of_mvpoly_poly_lem_80 α).1]) ha0.le)) le_rfl
    rw [h_eq_hyp_9244]; exact h_step_hyp_61688 _ (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1
  have h_log_lt_hyp_62 : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
  refine (CombinatoricsGraphNs96.combinatorics_graph_prop_of_prime_sum_lem (Ps := S) (sh := fun Q => idealDiscrPrimeDef L σ (Q : ℕ)) (r := r)
    (n := fun α => ((scheme_eq_lem_284 α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := artinGaloisDef_710) (inf_place_fld_8 := inf_place_fld_8) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := IsSumEqPred54) (artinGaloisDef_1328 := w.artinGaloisDef_1328)
    (idealNormIdealDiscrDef_2 := Real.log (P.N₀ : ℝ)) hc core_arithmetic_exists_lem_758 P.prop_fld_1668 P.prop_fld_1780 h_step_hyp_12678 ha0 hβ h_mem_hyp_2266 h_le_hyp_7224
    (fun α => ⟨(supp_coeff_le_of_mvpoly_poly_lem_80 α).1, (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((h_step_hyp_3272 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((h_step_hyp_3272 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_step_hyp_40234 α Q⟩) h_coeff_eq_hyp_48 hη.le h_mem_hyp_2258 (by positivity) h_le_hyp_7728 (by positivity) h_norm_sum_le_hyp_2 core_arithmetic_eq_lem_3242 h_log_lt_hyp_62 hlq
    (by positivity) h_step_hyp_40126 P.artin_galois_le_lem_1856 h_ne_zero_hyp_96 h_log_ne_zero_hyp hS0 hS1 h_log_sum_hyp (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact h_eq_hyp_4264.trans (hI'.trans (add_le_add (add_le_add le_rfl h_step_hyp_38058) le_rfl))

end AnalyticZeroFree.Field.Quantitative
