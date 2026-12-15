import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs2028MvpolyPolyNorm
import Proofs.PolynomialRings.PolynomialRingsNs2226PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs2232MvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs1464ContEq50
import Proofs.CoreArithmetic.CoreArithmeticNs1434DiffEventuallyDeriv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs1032.CoreArithmeticNs2414

variable {n : ℕ}

private theorem polynomial_rings_lt_lem_132 {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (h_step_hyp_44218 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have val_fld_4070 : 0 < N := by linarith
  have h_ne_zero_hyp_1834 : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le h_step_hyp_44218 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have matrix_linear_eq_lem_5150 : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have h_lt_hyp_300 : 0 < (K * M ^ L) ^ 2 := by positivity
  have val_fld_2332 : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← val_fld_2332]; exact mul_lt_mul_of_pos_right h h_lt_hyp_300
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 matrix_linear_eq_lem_5150
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def mvpolyPolyNormDef (K : ℝ) (L : ℕ) (Z : CombinatoricsGraphNs30 n) (ξ : Space2 n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ / (K * (1 + ‖ξ‖) ^ L)

private def PolynomialRingsNs68 (K : ℝ) (L : ℕ) (Z : CombinatoricsGraphNs30 n) : Prop :=
  ∀ (ξ : Space2 n) (t t' : ℂ), MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0 → abelianHeightsDef_36 Z.eqn (ξ, t) = 0 →
    abelianHeightsDef_36 Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def IsNormExistsPred96 (K : ℝ) (L : ℕ) (Z : CombinatoricsGraphNs30 n) (q : Space2 (n + 1)) : ℂ :=
  if h : ∃ t, abelianHeightsDef_36 Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < mvpolyPolyNormDef K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def IsMvpolyPolyNatDegNeZeroPred (κ : ℝ) (A : ℕ) (Z : CombinatoricsGraphNs30 n) (q : Space2 (n + 1)) : Space2 (n + 1) := fun j =>
  (κ : ℂ) * abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ^ Z.eqn.natDegree

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_886 {K : ℝ} {L : ℕ} {Z : CombinatoricsGraphNs30 n} (hK : 0 < K) (hsep : PolynomialRingsNs68 K L Z)
    {ξ : Space2 n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0) (ht : abelianHeightsDef_36 Z.eqn (ξ, t) = 0)
    (ht' : abelianHeightsDef_36 Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < mvpolyPolyNormDef K L Z ξ) : t = t' := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 := hsep ξ t t' hΔ ht ht' coeff_ne_zero_of_val_lem
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [mvpolyPolyNormDef, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_534 {K : ℝ} {L : ℕ} {Z : CombinatoricsGraphNs30 n} (hK : 0 < K) (hsep : PolynomialRingsNs68 K L Z)
    {q : Space2 (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0)
    (ht : abelianHeightsDef_36 Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < mvpolyPolyNormDef K L Z (Fin.tail q) / 2) :
    IsNormExistsPred96 K L Z q = t := by
  unfold IsNormExistsPred96
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine polynomial_rings_eq_of_mvpoly_poly_lem_886 hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_176 (κ : ℝ) (A : ℕ) (Z : CombinatoricsGraphNs30 n) {q : Space2 (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0) : AnalyticAt ℂ (IsMvpolyPolyNatDegNeZeroPred κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : Space2 (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : Space2 (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (PolynomialRingsNs2232.polynomial_rings_eq_of_mvpoly_poly_lem_1108 Z.eqn q)).mul (hw.pow A)).div
    ((PolynomialRingsNs2232.mvpoly_poly_eq_lem_1666 Z.matrix_linear_eq_lem_10600 q).pow _) (pow_ne_zero _ hq)

private theorem mvpoly_poly_nat_deg_lt_lem_6 {κ : ℝ} {A : ℕ} {Z : CombinatoricsGraphNs30 n} (hκ : 0 < κ) {q : Space2 (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0) (hq : matrixNormSumDef (IsMvpolyPolyNatDegNeZeroPred κ A Z q) < 1) :
    κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with h_step_hyp_24272
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have h_le_hyp_7938 : ‖IsMvpolyPolyNatDegNeZeroPred κ A Z q j‖ < 1 := by
    have hle : ‖IsMvpolyPolyNatDegNeZeroPred κ A Z q j‖ ^ 2 ≤ matrixNormSumDef (IsMvpolyPolyNatDegNeZeroPred κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖IsMvpolyPolyNatDegNeZeroPred κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (IsMvpolyPolyNatDegNeZeroPred κ A Z q j)]
  have zmodDef_48 : ‖IsMvpolyPolyNatDegNeZeroPred κ A Z q j‖ = κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600‖ ^ Z.eqn.natDegree := by
    simp [IsMvpolyPolyNatDegNeZeroPred, w, norm_pow, abs_of_pos hκ]
  rw [zmodDef_48, div_lt_one (by positivity)] at h_le_hyp_7938
  calc κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left h_le_hyp_7938 (by positivity)


private theorem norm_exists_of_mvpoly_poly_lem {K h_step_hyp_23368 : ℝ} {L h_step_hyp_52758 : ℕ} {Z : CombinatoricsGraphNs30 n} (hK : 0 < K) (h_le_hyp_7948 : 0 ≤ h_step_hyp_23368)
    (h_step_hyp_32494 : ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ≤ h_step_hyp_23368 * (1 + ‖ξ‖) ^ h_step_hyp_52758) {ξ : Space2 n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + h_step_hyp_23368 ^ Z.eqn.natDegree) * ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + h_step_hyp_52758) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ^ Z.eqn.natDegree) :
    ∃ t, abelianHeightsDef_36 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < mvpolyPolyNormDef K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with h_step_hyp_22732
  set δ := ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖
  set y := ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have h_lt_hyp_2154 : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have h_lt_hyp_366 : 0 < h_step_hyp_23368 := by
    rcases h_le_hyp_7948.lt_or_eq with h | h
    · exact h
    · have := h_step_hyp_32494 ξ; rw [← h, zero_mul] at this; linarith
  have h_mem_hyp_444 : M ^ (h_step_hyp_52758 * d) ≤ M ^ ((L + h_step_hyp_52758) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have val_fld_5832 : M ^ (L * d) ≤ M ^ ((L + h_step_hyp_52758) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have matrix_linear_le_lem_796 : y < 1 := by
    have h_step_hyp_18116 : δ ^ d ≤ h_step_hyp_23368 ^ d * M ^ ((L + h_step_hyp_52758) * d) := by
      calc δ ^ d ≤ (h_step_hyp_23368 * M ^ h_step_hyp_52758) ^ d := pow_le_pow_left₀ hδ.le (h_step_hyp_32494 ξ) d
        _ = h_step_hyp_23368 ^ d * M ^ (h_step_hyp_52758 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : h_step_hyp_23368 ^ d * M ^ ((L + h_step_hyp_52758) * d) * y < h_step_hyp_23368 ^ d * M ^ ((L + h_step_hyp_52758) * d) * 1 := by
      have : h_step_hyp_23368 ^ d * y * M ^ ((L + h_step_hyp_52758) * d) ≤ ((4 * K) ^ d + h_step_hyp_23368 ^ d) * y * M ^ ((L + h_step_hyp_52758) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h_step_hyp_32104 : mvpolyPolyNormDef K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [mvpolyPolyNormDef, ← h_step_hyp_22732, div_div]; congr 1; ring
  have h_lt_hyp_1738 : y < (mvpolyPolyNormDef K L Z ξ / 4) ^ d := by
    rw [h_step_hyp_32104, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + h_step_hyp_23368 ^ d) * y * M ^ ((L + h_step_hyp_52758) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + h_step_hyp_52758) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + h_step_hyp_52758) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have h_lt_hyp_1828 : 0 < mvpolyPolyNormDef K L Z ξ / 4 := by rw [h_step_hyp_32104]; positivity
  set ρ := min 1 (mvpolyPolyNormDef K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos h_lt_hyp_1828
  have h_lt_hyp_1766 : y < ρ ^ d := by
    rcases min_choice 1 (mvpolyPolyNormDef K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact matrix_linear_le_lem_796
    · rw [show ρ = mvpolyPolyNormDef K L Z ξ / 4 from h]; exact h_lt_hyp_1738
  obtain ⟨t, ht, hst⟩ := PolynomialRingsNs2226.norm_exists_of_nat_deg_lem_2 Z ξ s hρ h_lt_hyp_1766
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem diff_prop_of_mvpoly_poly_lem_4 {K : ℝ} {L : ℕ} {Z : CombinatoricsGraphNs30 n} (hK : 0 < K)
    (hsep : PolynomialRingsNs68 K L Z) {q : Space2 (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0) (ht : abelianHeightsDef_36 Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < mvpolyPolyNormDef K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (IsNormExistsPred96 K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := PolynomialRingsNs2232.has_deriv_ne_zero_of_mvpoly_poly_lem Z hΔ ht
  obtain ⟨φ, hφt, h_diff_hyp_44, h_eventually_hyp_174⟩ :=
    CoreArithmeticNs1434.diff_eventually_of_has_deriv_lem (PolynomialRingsNs2232.polynomial_rings_prop_of_mvpoly_poly_lem_304 Z.eqn _) hc hc0 ht
  let T : Space2 (n + 1) →L[ℂ] Space2 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := h_diff_hyp_44.comp q T.differentiableAt
  have h_eventually_hyp_10 : ∀ᶠ q' in 𝓝 q, abelianHeightsDef_36 Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually h_eventually_hyp_174
  have h_cont_hyp_46 : Continuous fun q' : Space2 (n + 1) => MvPolynomial.eval (T q') Z.matrix_linear_eq_lem_10600 :=
    (MvPolynomial.continuous_eval Z.matrix_linear_eq_lem_10600).comp T.continuous
  have h_eq_hyp_6872 : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.matrix_linear_eq_lem_10600 ≠ 0 :=
    h_cont_hyp_46.continuousAt.eventually_ne hΔ
  have h_cont_hyp_84 : Continuous fun q' : Space2 (n + 1) => mvpolyPolyNormDef K L Z (T q') / 2 := by
    unfold mvpolyPolyNormDef
    refine ((h_cont_hyp_46.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have h_cont_hyp_190 : ContinuousAt (fun q' : Space2 (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have h_lt_hyp_774 : 0 < mvpolyPolyNormDef K L Z (Fin.tail q) := by
    unfold mvpolyPolyNormDef; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have h_norm_eventually_hyp_6 : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < mvpolyPolyNormDef K L Z (T q') / 2 := by
    refine h_cont_hyp_190.eventually_lt h_cont_hyp_84.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < mvpolyPolyNormDef K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : IsNormExistsPred96 K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [h_eventually_hyp_10, h_eq_hyp_6872, h_norm_eventually_hyp_6] with q' h1 h2 h3
    exact polynomial_rings_eq_of_mvpoly_poly_lem_534 hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem polynomial_rings_eq_lem_4926 : CoreArithmeticNs2414 := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := PolynomialRingsNs2226.mvpoly_poly_norm_exists_lem_6 Z
  obtain ⟨K2, L2, hK2, h_step_hyp_47996⟩ := PolynomialRingsNs2226.norm_exists_lem_126 Z
  obtain ⟨h_step_hyp_23368, h_step_hyp_52758, h_le_hyp_7948, h_step_hyp_32494⟩ := ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028.mvpoly_poly_norm_le_lem_10 Z.matrix_linear_eq_lem_10600
  set d := Z.eqn.natDegree with hd
  set A := (L1 + h_step_hyp_52758) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + h_step_hyp_23368 ^ d) with h_step_hyp_31482
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt h_step_hyp_23368 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨matrix_linear_eq_lem_12938, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have h_eq_hyp_322 : ∀ q : Space2 (n + 1), MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0 →
      matrixNormSumDef (IsMvpolyPolyNatDegNeZeroPred κ A Z q) < 1 → ((4 * K1) ^ d + h_step_hyp_23368 ^ d) * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + h_step_hyp_52758) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600‖ ^ d := by
    intro q h1 h2
    have h := mvpoly_poly_nat_deg_lt_lem_6 hκ h1 h2
    have h_step_hyp_25644 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ h_step_hyp_25644.le
    calc 2 ^ A * (((4 * K1) ^ d + h_step_hyp_23368 ^ d) * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖abelianHeightsDef_36 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [h_step_hyp_31482]; ring
      _ < _ := h
  have h_lt_hyp_774 : ∀ ξ : Space2 n, MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0 → 0 < mvpolyPolyNormDef K1 L1 Z ξ := fun ξ hΔ => by
    unfold mvpolyPolyNormDef; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600 ≠ 0 ∧ matrixNormSumDef (IsMvpolyPolyNatDegNeZeroPred κ A Z q) < 1}, IsNormExistsPred96 K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + h_step_hyp_52758) + c1 + matrix_linear_eq_lem_12938 + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : Space2 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact CoreArithmeticNs1464.abs_ne_zero_of_cont_lem (g := fun q => MvPolynomial.eval (Fin.tail q) Z.matrix_linear_eq_lem_10600)
      hL ((MvPolynomial.continuous_eval Z.matrix_linear_eq_lem_10600).comp hT)
      (fun q _ => PolynomialRingsNs2232.mvpoly_poly_eq_lem_1666 Z.matrix_linear_eq_lem_10600 q) (fun q hq => polynomial_rings_prop_of_mvpoly_poly_lem_176 κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := norm_exists_of_mvpoly_poly_lem hK1 h_le_hyp_7948 h_step_hyp_32494 hq.1 (h_eq_hyp_322 q hq.1 hq.2)
    exact (diff_prop_of_mvpoly_poly_lem_4 hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := norm_exists_of_mvpoly_poly_lem hK1 h_le_hyp_7948 h_step_hyp_32494 hq.1 (h_eq_hyp_322 q hq.1 hq.2)
    have hσ := h_lt_hyp_774 _ hq.1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_534 hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [CombinatoricsGraphNs30.abelian_heights_eq_lem_3072] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with h_step_hyp_22732
    set δ := ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ with h_step_hyp_59250
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have h_step_hyp_41780 : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + matrixNormSumDef ξ := by linarith
    have hMN : M ≤ 2 + matrixNormSumDef ξ := by
      have hξ : ‖ξ‖ ≤ 1 + matrixNormSumDef ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have h_step_hyp_44218 : δ ≤ (2 + matrixNormSumDef ξ) ^ (c0 + h_step_hyp_52758) := by
      calc δ ≤ h_step_hyp_23368 * M ^ h_step_hyp_52758 := h_step_hyp_32494 ξ
        _ ≤ 2 ^ c0 * (2 + matrixNormSumDef ξ) ^ h_step_hyp_52758 := by gcongr
        _ ≤ (2 + matrixNormSumDef ξ) ^ c0 * (2 + matrixNormSumDef ξ) ^ h_step_hyp_52758 := by gcongr
        _ = (2 + matrixNormSumDef ξ) ^ (c0 + h_step_hyp_52758) := (pow_add _ _ _).symm
    have hi := polynomial_rings_lt_lem_132 (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      h_step_hyp_44218 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := polynomial_rings_lt_lem_132 (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      h_step_hyp_44218 hM1 hMN one_pos (by norm_num) (by omega) hs
    have h_eq_hyp_1670 := polynomial_rings_lt_lem_132 (k := d) (L := L2 + A) (c := matrix_linear_eq_lem_12938) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN h_step_hyp_44218 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have h_le_hyp_1738 : ‖s - t‖ < mvpolyPolyNormDef K1 L1 Z ξ / 2 := by
      have : mvpolyPolyNormDef K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [mvpolyPolyNormDef, ← h_step_hyp_22732, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := h_step_hyp_47996 ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : Space2 (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with h_step_hyp_53260
    have h_step_hyp_61424 : 0 ≤ X := by positivity
    have h_le_hyp_13642 : (n + 1 : ℝ) * X < 1 := by
      rw [h_step_hyp_53260, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := h_eq_hyp_1670
    have hX1 : X ≤ 1 := by nlinarith
    have h_le_hyp_7938 : ∀ j, ‖IsMvpolyPolyNatDegNeZeroPred κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have zmodDef_48 : ‖IsMvpolyPolyNatDegNeZeroPred κ A Z (Fin.cons s ξ) j‖ = κ * ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : Space2 (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [IsMvpolyPolyNatDegNeZeroPred, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [zmodDef_48, h_step_hyp_53260]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, polynomial_rings_eq_of_mvpoly_poly_lem_534 hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using h_le_hyp_1738)⟩
    calc matrixNormSumDef (IsMvpolyPolyNatDegNeZeroPred κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h_le_hyp_7938 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := h_le_hyp_13642

end Arithmetic2.Hyperbolic
