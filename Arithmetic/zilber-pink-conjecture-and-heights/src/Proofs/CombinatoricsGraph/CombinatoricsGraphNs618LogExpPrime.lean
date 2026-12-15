module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogLe1234
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExpPart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart7
public import Proofs.CombinatoricsGraph.CoreArithmeticNs532CombinatoricsGraphPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs532

set_option maxHeartbeats 800000 in
theorem log_exp_prime_le_lem (hW : Nonempty CombinatoricsGraphNs232) (hH : IsExpGaloisExistsPred) (h_step_hyp_9172 : IsLogGaloisExistsPred) (hC : IsLogCardExistsPred4)
    (hR : IsPrimeCardExistsPred2) :
    ∃ c c' IsSumEqPred54 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : LogPrimeStruct2 c c' IsSumEqPred54 cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integralDef_44 (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, polynomial_rings_eq_lem_148⟩ := h_step_hyp_9172
  obtain ⟨IsSumEqPred54, hineq⟩ := prime_card_le_lem_12 hH hC hR
  obtain ⟨cH, h_step_hyp_23306⟩ := log_card_le_of_galois_lem hH
  refine ⟨c, c', IsSumEqPred54, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, scheme_eq_lem_284, iA, artinGaloisDef_970, F, inf_place_fld_8, core_arithmetic_exists_lem_758, hkle, h_step_hyp_12678, h_le_hyp_14792, supp_coeff_le_of_mvpoly_poly_lem_80, h_analytic_hyp_18, h1, h0, h_step_hyp_3272, h_eq_hyp_1120, h_step_hyp_11026, hFa, h_mono_hyp_30,
    h_has_deriv_hyp_4, hsum, hn, h_eq_hyp_8302⟩ := polynomial_rings_eq_lem_148 w m P.ℓ P.sc P.sc₁ P.g P.L P.prop_fld_1218 P.prop_fld_1668 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.artin_galois_le_lem_1012 P.val_fld_244 P.log_sqrt_le_fld P.prop_fld_1780 P.prop_fld_852 P.prop_fld_1322 P.prop_fld_1096 P.exp_le_fld_14 P.prop_fld_304
  clear polynomial_rings_eq_lem_148
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := P.prop_fld_1668.trans P.prop_fld_1780
  have hm0 : (0 : ℝ) < m := by linarith only [matrix_linear_eq_zero_lem_508]
  have hβ := P.g.val_fld_5168
  have hη := P.g.val_fld_6058
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have matrix_eq_lem_588 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have norm_le_lem_540 : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have h_le_hyp_4208 : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ polynomial_rings_eq_lem_774 h
  have h_step_hyp_58130 : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.log_le_fld_88
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_step_hyp_31898
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with h_step_hyp_868
  have h_exp_le_hyp_154 : 2 ≤ vr := P.exp_le_fld_6
  set j₀ := β * vr with prop_fld_236
  set wd := j₀ * (m : ℝ) ^ c with h_deriv_hyp_20
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have h_eq_hyp_7906 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨submoduleDef_162, hgq⟩ : ∃ submoduleDef_162 : ℕ → ℕ, ∀ n, submoduleDef_162 n + 1 = (P.q₀ : ℕ) ^ (n + P.val_fld_2632 + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.val_fld_2632 + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have h_step_hyp_45578 : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have h_step_hyp_27420 : ArtinGaloisNs1314 cH P.sc₁ P.g P.T' := by
    have h := P.val_fld_5444; unfold ArtinGaloisNs1314 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have h_mem_hyp_3576 : ∀ α, Nonempty (w.ConvexMeasureNs1206 P.sc₁ (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) (P.g.sumDef_520 (iA α) (artinGaloisDef_970 α))) := by
    intro α
    have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
    rw [← P.g.convex_measure_eq_lem_6636 hb.2.2.2.2.2]
    refine h_step_hyp_23306 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.prop_fld_362) (by rw [P.e₁]; exact P.prop_fld_1946) h_step_hyp_27420
      (by rw [P.G₁]; exact P.prop_fld_1576) (by rw [P.τ₁]; exact P.prop_fld_310) (by rw [P.τ₁]; exact P.prop_fld_836) _ _
      (WittSubspaceNs8.measurable_lt_lem_22 _ (fun i => ?_)) (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) ?_ ?_
    · rw [P.n₁]; unfold CoreArithmeticNs2422.convexMeasureDef_346; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.prop_fld_828.trans (h_le_hyp_4208 _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (h_le_hyp_4208 _ _ (by have := P.artin_galois_le_lem_1336; omega)).trans h_step_hyp_58130
  have hJB : ∀ α, Nonempty (w.ConvexMeasureNs1206 P.sc ((P.q₀ : ℕ) ^ P.k) ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))) := by
    intro α
    have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
    rw [← (scheme_eq_lem_284 α).convex_measure_eq_lem_3608 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_step_hyp_23306 w P.sc P.g P.T' P.prop_fld_362 P.prop_fld_1946 P.val_fld_5444 P.prop_fld_1576 P.prop_fld_310 P.prop_fld_836 _ _
      (WittSubspaceNs8.measurable_lt_lem_22 _ (fun i => ?_)) (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) ?_ ?_
    · rw [P.n_eq]; unfold TowerConstants.convexMeasureDef_840 TowerConstants.card_le_lem_910; dsimp only
      have := (scheme_eq_lem_284 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstants.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.prop_fld_1104
    · push_cast; exact h_step_hyp_58130
  have prop_fld_1008 := fun α => (h_mem_hyp_3576 α).some
  have JB := fun α => (hJB α).some
  have h_eq_hyp_9244 : ∀ α, (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((scheme_eq_lem_284 α).n + P.val_fld_2632 + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨h_step_hyp_15192, h_le_hyp_15198⟩ := h_eq_hyp_8302 ((P.q₀ : ℕ) ^ P.k) submoduleDef_162 (by push_cast; exact P.prop_fld_550)
    (by push_cast; rw [Real.log_pow]; exact P.log_le_fld_26)
    (fun α => by
      have hb := supp_coeff_le_of_mvpoly_poly_lem_80 α
      obtain ⟨hA1, hA2⟩ := P.prop_fld_1134 (scheme_eq_lem_284 α).n hb.2.2.1
      refine ⟨by rw [h_eq_hyp_9244]; exact hA1, ?_, by rw [h_eq_hyp_9244]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.artin_galois_le_lem_1336; omega)) prop_fld_1008 JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_le_fld_14
  have htA : ∀ α, artinGaloisDef_970 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (artinGaloisDef_970 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_hyp_18 α
    linarith only [h2, h3, h4, htop, ha0]
  have h_exp_hyp_134 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_step_hyp_868, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.core_arithmetic_ne_lem_180
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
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
  have val_fld_2864 : 100 ≤ T := P.sc.artin_galois_le_lem_1846
  have val_fld_588 : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_exp_le_hyp_154, matrix_linear_eq_zero_lem_508]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.schemes_curves_le_lem_160
  have h_lt_hyp_742 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_mem_hyp_1326 : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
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
  have h_log_lt_hyp_62 : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
  have hlg : ∀ α, Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) =
      (((scheme_eq_lem_284 α).n + P.val_fld_2632 + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, h_eq_hyp_9244]
  have h_log_hyp_484 : ∀ α, Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ h_log_lt_hyp_62
    exact_mod_cast (by have := (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1; have := P.artin_galois_le_lem_1336; omega)
  have h_eq_hyp_3330 : ∀ α, 0 ≤ Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have h_sum_hyp_348 : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le) (h_log_hyp_484 α) (h_eq_hyp_3330 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_hyp_59874 : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.sum_prop_of_mvpoly_poly_lem_4
  have h_step_hyp_7750 : 0 < ℓ := by linarith [P.prop_fld_1668]
  have prop_fld_1538 : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have h_le_hyp_8760 : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle h_le_hyp_8760
    linarith only [e1, e2, h_sum_hyp_348, h_step_hyp_59874, hX1]
  have h_step_hyp_40508 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have matrix_linear_eq_lem_9940 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, matrix_linear_eq_lem_9940, h_step_hyp_59874]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.val_fld_6252 P.q₀ P.prop_fld_2394 (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.prop_fld_304) P.L scheme_eq_lem_284 iA artinGaloisDef_970 P.core_arithmetic_ne_lem_180 P.exp_le_fld_16
    (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.2) h1 h0 (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (scheme_eq_lem_284 α).n + P.val_fld_2632) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1; have := P.artin_galois_le_lem_1336; omega) P.prop_fld_530
    (fun α => P.prop_fld_1902.trans (h_le_hyp_4208 _ _ (Nat.le_add_left _ _))) le_rfl P.log_le_fld_88
    (fun α => submoduleDef_162 (scheme_eq_lem_284 α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.prop_fld_220)
    prop_fld_1008 JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ h_step_hyp_15192 h_le_hyp_15198 (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.witt_subspace_le_lem_648) hDA h_step_hyp_40508 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [matrix_linear_eq_zero_lem_508])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (h_mem_hyp_1326 Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 h_step_hyp_40234
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (h_lt_hyp_742 Q).le)
  have h_le_hyp_5262 : 0 ≤ inf_place_fld_8 := le_trans (by positivity) h_step_hyp_12678
  have h_coeff_eq_zero_hyp : inf_place_fld_8 * j₀ / wd ≤ 1 := by
    rw [div_le_one h_eq_hyp_7906, h_deriv_hyp_20]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [matrix_linear_eq_zero_lem_508]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right (h_le_hyp_14792.trans e1) e2.le
    linarith only [matrix_linear_eq_lem_9940]
  have hS := convex_measure_prop_of_exp_lem_24 scheme_eq_lem_284 iA artinGaloisDef_970 P.core_arithmetic_ne_lem_180 (fun α => (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (inf_place_fld_8 := inf_place_fld_8) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_hyp_18 h_eq_hyp_7906 hm0 rfl h_le_hyp_5262 h_coeff_eq_zero_hyp (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have h_le_hyp_7574 := (h_mem_hyp_1326 Q hQ).1
      have abs_eq_lem_1044 : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1 ha0.le; linarith only [e1]) (by positivity) h_le_hyp_7574
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (h_step_hyp_3272 α).1)
    (div_nonneg hβ.le (by linarith only [val_fld_2864])) s
    (fun α Q _ => by
      rw [h_step_hyp_2560]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have h_step_hyp_45776 : ∀ α, r α * a = P.g.β * Real.exp ((artinGaloisDef_970 α : ℝ) * P.g.η) := h_analytic_hyp_18
  simp only [← h_step_hyp_45776] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_exp_le_hyp_154, matrix_linear_eq_zero_lem_508]
  have h_mem_hyp_1520 : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, matrix_linear_eq_zero_lem_508]
  have h_le_hyp_7224 : (m : ℝ) ≤ T := hvm.trans (h_mem_hyp_1520.trans hZT)
  have h_le_hyp_11152 : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [h_exp_le_hyp_154]) (by nlinarith only [matrix_linear_eq_zero_lem_508])
    linarith only [this, h_mem_hyp_1520, hZT]
  have h_log_height_hyp_12 : Real.log T ≤ ℓ := P.log_abs_le_lem_82
  have h_le_hyp_3356 : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) h_le_hyp_11152).trans h_log_height_hyp_12
  have h_log_card_le_hyp_24 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans h_log_height_hyp_12
  obtain ⟨hS0, hS1⟩ := log_prime_sum_le_lem_4 ⌈8 * (c : ℝ) * m⌉₊ val_fld_588
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.log_le_fld_62
  have h_step_hyp_3142 : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) matrix_linear_eq_zero_lem_508
  have hDA := sum_le_lem_1218 (r := r) (nn := fun α => ((scheme_eq_lem_284 α).n : ℝ)) (a := a) (inf_place_fld_8 := inf_place_fld_8) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (h_step_hyp_42798 := P.L * P.g.η) (m := m) (nb := ((P.val_fld_2632 + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(supp_coeff_le_of_mvpoly_poly_lem_80 α).1], (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1⟩) P.prop_fld_1668 h_log_lt_hyp_62 hlq
    (by linarith only [hlq, h_le_hyp_3356, h_step_hyp_3142, P.prop_fld_1668]) P.log_le_fld_82 hn h_le_hyp_5262
  have h_step_hyp_53558 : ∑ α, r α * a * Real.log (↑(submoduleDef_162 (scheme_eq_lem_284 α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * inf_place_fld_8 * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have h_mem_hyp_2258 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.prop_fld_276 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_le_hyp_7728 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.core_arithmetic_ne_lem_180
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_le_hyp_3356]
  have h_le_hyp_3382 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [h_exp_le_hyp_154])
      nlinarith only [this, matrix_linear_eq_zero_lem_508]
    have := (Real.log_le_log (by positivity) h).trans h_log_card_le_hyp_24
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_le_hyp_3382, P.prop_fld_1668]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have h_step_hyp_42764 : β ≤ j₀ := by rw [prop_fld_236]; nlinarith only [h_exp_le_hyp_154, hβ]
  exact combinatorics_graph_prop_of_prime_lem_18 hc core_arithmetic_exists_lem_758 P.prop_fld_1668 P.prop_fld_1780 h_step_hyp_12678 ha0 hβ (by linarith only [h_step_hyp_42764, h_le_hyp_10824, hβ]) h_le_hyp_7224
    (fun α => ⟨(supp_coeff_le_of_mvpoly_poly_lem_80 α).1, (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (supp_coeff_le_of_mvpoly_poly_lem_80 α).2.2.1⟩)
    (fun α => ⟨by positivity, ((h_step_hyp_3272 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_step_hyp_40234 α Q⟩) hη.le h_mem_hyp_2258 (by positivity) h_le_hyp_7728 P.log_le_fld_26
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [h_log_card_le_hyp_24])) h_step_hyp_53558
    (le_of_eq (by rw [← hmM]; ring)) key
    (log_prime_sum_le_lem_8 (by positivity) (by linarith only [matrix_linear_eq_zero_lem_508]) (by positivity)) hY

end AnalyticZeroFree
