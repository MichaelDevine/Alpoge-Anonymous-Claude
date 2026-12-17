import Proofs.General.AuxLemmas407
import Proofs.MvPolynomial.MvpolyPolyComplexLe
import Proofs.MvPolynomial.MvpolyPolyComplexEq5
import Proofs.MvPolynomial.MvpolyPolyComplex11
import Proofs.Analytic.ComplexAnalyticDeriv3
import Proofs.Calculus.ComplexDerivTendstoEqZero

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459

open AuxNs3344.AuxNs4119

variable {n : ℕ}

private theorem aux_lt_lem_646 {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (h_step_39059 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_48822 : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le h_step_39059 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have aux_sym_4200 : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have h_step_7738 : 0 < (K * M ^ L) ^ 2 := by positivity
  have aux_sym_3898 : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← aux_sym_3898]; exact mul_lt_mul_of_pos_right h h_step_7738
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 aux_sym_4200
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def aux_sym_20 (K : ℝ) (L : ℕ) (Z : aux_sym_280 n) (ξ : AuxStruct22 n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ / (K * (1 + ‖ξ‖) ^ L)

private def AuxNs264 (K : ℝ) (L : ℕ) (Z : aux_sym_280 n) : Prop :=
  ∀ (ξ : AuxStruct22 n) (t t' : ℂ), MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0 → aux_sym_636 Z.eqn (ξ, t) = 0 →
    aux_sym_636 Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def aux_decl_940 (K : ℝ) (L : ℕ) (Z : aux_sym_280 n) (q : AuxStruct22 (n + 1)) : ℂ :=
  if h : ∃ t, aux_sym_636 Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < aux_sym_20 K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def mvpolyPolyComplexDef_20 (κ : ℝ) (A : ℕ) (Z : aux_sym_280 n) (q : AuxStruct22 (n + 1)) : AuxStruct22 (n + 1) := fun j =>
  (κ : ℂ) * aux_sym_636 Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ^ Z.eqn.natDegree

private theorem eq_of_mvpoly_complex_lem_30 {K : ℝ} {L : ℕ} {Z : aux_sym_280 n} (hK : 0 < K) (hsep : AuxNs264 K L Z)
    {ξ : AuxStruct22 n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0) (ht : aux_sym_636 Z.eqn (ξ, t) = 0)
    (ht' : aux_sym_636 Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < aux_sym_20 K L Z ξ) : t = t' := by
  by_contra aux_sym_8036
  have h1 := hsep ξ t t' hΔ ht ht' aux_sym_8036
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [aux_sym_20, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem eq_of_mvpoly_complex_lem_16 {K : ℝ} {L : ℕ} {Z : aux_sym_280 n} (hK : 0 < K) (hsep : AuxNs264 K L Z)
    {q : AuxStruct22 (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0)
    (ht : aux_sym_636 Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < aux_sym_20 K L Z (Fin.tail q) / 2) :
    aux_decl_940 K L Z q = t := by
  unfold aux_decl_940
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine eq_of_mvpoly_complex_lem_30 hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem complex_analytic_of_mvpoly_lem_3 (κ : ℝ) (A : ℕ) (Z : aux_sym_280 n) {q : AuxStruct22 (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0) : AnalyticAt ℂ (mvpolyPolyComplexDef_20 κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : AuxStruct22 (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : AuxStruct22 (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (MvpolyPolyNs89.complex_analytic_of_mvpoly_lem_20 Z.eqn q)).mul (hw.pow A)).div
    ((MvpolyPolyNs89.mvpoly_complex_lem_20 Z.aux_sym_8326 q).pow _) (pow_ne_zero _ hq)

private theorem mvpoly_poly_lem_48 {κ : ℝ} {A : ℕ} {Z : aux_sym_280 n} (hκ : 0 < κ) {q : AuxStruct22 (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0) (hq : aux_sym_1914 (mvpolyPolyComplexDef_20 κ A Z q) < 1) :
    κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with h_step_21501
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have h_step_28428 : ‖mvpolyPolyComplexDef_20 κ A Z q j‖ < 1 := by
    have hle : ‖mvpolyPolyComplexDef_20 κ A Z q j‖ ^ 2 ≤ aux_sym_1914 (mvpolyPolyComplexDef_20 κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖mvpolyPolyComplexDef_20 κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (mvpolyPolyComplexDef_20 κ A Z q j)]
  have aux_sym_1515 : ‖mvpolyPolyComplexDef_20 κ A Z q j‖ = κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326‖ ^ Z.eqn.natDegree := by
    simp [mvpolyPolyComplexDef_20, w, norm_pow, abs_of_pos hκ]
  rw [aux_sym_1515, div_lt_one (by positivity)] at h_step_28428
  calc κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left h_step_28428 (by positivity)


private theorem norm_eq_zero_of_mvpoly_poly_lem {K h_step_20689 : ℝ} {L h_step_46715 : ℕ} {Z : aux_sym_280 n} (hK : 0 < K) (h_step_28490 : 0 ≤ h_step_20689)
    (h_step_28644 : ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ≤ h_step_20689 * (1 + ‖ξ‖) ^ h_step_46715) {ξ : AuxStruct22 n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + h_step_20689 ^ Z.eqn.natDegree) * ‖aux_sym_636 Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + h_step_46715) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ^ Z.eqn.natDegree) :
    ∃ t, aux_sym_636 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < aux_sym_20 K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with h_step_20107
  set δ := ‖MvPolynomial.eval ξ Z.aux_sym_8326‖
  set y := ‖aux_sym_636 Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have h_step_52482 : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have h_step_9145 : 0 < h_step_20689 := by
    rcases h_step_28490.lt_or_eq with h | h
    · exact h
    · have := h_step_28644 ξ; rw [← h, zero_mul] at this; linarith
  have h_step_5088 : M ^ (h_step_46715 * d) ≤ M ^ ((L + h_step_46715) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have aux_sym_9596 : M ^ (L * d) ≤ M ^ ((L + h_step_46715) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have aux_sym_3753 : y < 1 := by
    have h_step_16014 : δ ^ d ≤ h_step_20689 ^ d * M ^ ((L + h_step_46715) * d) := by
      calc δ ^ d ≤ (h_step_20689 * M ^ h_step_46715) ^ d := pow_le_pow_left₀ hδ.le (h_step_28644 ξ) d
        _ = h_step_20689 ^ d * M ^ (h_step_46715 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : h_step_20689 ^ d * M ^ ((L + h_step_46715) * d) * y < h_step_20689 ^ d * M ^ ((L + h_step_46715) * d) * 1 := by
      have : h_step_20689 ^ d * y * M ^ ((L + h_step_46715) * d) ≤ ((4 * K) ^ d + h_step_20689 ^ d) * y * M ^ ((L + h_step_46715) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h_step_28318 : aux_sym_20 K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [aux_sym_20, ← h_step_20107, div_div]; congr 1; ring
  have h_step_41619 : y < (aux_sym_20 K L Z ξ / 4) ^ d := by
    rw [h_step_28318, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + h_step_20689 ^ d) * y * M ^ ((L + h_step_46715) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + h_step_46715) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + h_step_46715) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have h_step_44144 : 0 < aux_sym_20 K L Z ξ / 4 := by rw [h_step_28318]; positivity
  set ρ := min 1 (aux_sym_20 K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos h_step_44144
  have h_step_42386 : y < ρ ^ d := by
    rcases min_choice 1 (aux_sym_20 K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact aux_sym_3753
    · rw [show ρ = aux_sym_20 K L Z ξ / 4 from h]; exact h_step_41619
  obtain ⟨t, ht, hst⟩ := MvpolyPolyNs87.norm_eq_zero_of_poly_complex_lem Z ξ s hρ h_step_42386
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem complex_deriv_of_mvpoly_lem_19 {K : ℝ} {L : ℕ} {Z : aux_sym_280 n} (hK : 0 < K)
    (hsep : AuxNs264 K L Z) {q : AuxStruct22 (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0) (ht : aux_sym_636 Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < aux_sym_20 K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (aux_decl_940 K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := MvpolyPolyNs89.complex_deriv_ne_zero_of_mvpoly_lem Z hΔ ht
  obtain ⟨φ, hφt, h_step_20666, h_step_43550⟩ :=
    ComplexDerivNs10.complex_deriv_eq_zero_lem_4 (MvpolyPolyNs89.complex_of_mvpoly_poly_lem_3 Z.eqn _) hc hc0 ht
  let T : AuxStruct22 (n + 1) →L[ℂ] AuxStruct22 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := h_step_20666.comp q T.differentiableAt
  have h_step_2205 : ∀ᶠ q' in 𝓝 q, aux_sym_636 Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually h_step_43550
  have h_step_8729 : Continuous fun q' : AuxStruct22 (n + 1) => MvPolynomial.eval (T q') Z.aux_sym_8326 :=
    (MvPolynomial.continuous_eval Z.aux_sym_8326).comp T.continuous
  have h_step_39440 : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.aux_sym_8326 ≠ 0 :=
    h_step_8729.continuousAt.eventually_ne hΔ
  have h_step_15847 : Continuous fun q' : AuxStruct22 (n + 1) => aux_sym_20 K L Z (T q') / 2 := by
    unfold aux_sym_20
    refine ((h_step_8729.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have h_step_39712 : ContinuousAt (fun q' : AuxStruct22 (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have h_step_19439 : 0 < aux_sym_20 K L Z (Fin.tail q) := by
    unfold aux_sym_20; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have h_step_41626 : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < aux_sym_20 K L Z (T q') / 2 := by
    refine h_step_39712.eventually_lt h_step_15847.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < aux_sym_20 K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : aux_decl_940 K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [h_step_2205, h_step_39440, h_step_41626] with q' h1 h2 h3
    exact eq_of_mvpoly_complex_lem_16 hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem aux_lem_22158 : AuxNs4119 := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := MvpolyPolyNs87.mvpoly_complex_ne_zero_lem_4 Z
  obtain ⟨K2, L2, hK2, h_step_42453⟩ := MvpolyPolyNs87.complex_norm_eq_zero_lem_3 Z
  obtain ⟨h_step_20689, h_step_46715, h_step_28490, h_step_28644⟩ := AuxNs3344.AuxNs5818.MvpolyPolyNs78.mvpoly_complex_le_lem_14 Z.aux_sym_8326
  set d := Z.eqn.natDegree with hd
  set A := (L1 + h_step_46715) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + h_step_20689 ^ d) with h_step_27772
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt h_step_20689 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨aux_sym_10146, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have h_step_2030 : ∀ q : AuxStruct22 (n + 1), MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0 →
      aux_sym_1914 (mvpolyPolyComplexDef_20 κ A Z q) < 1 → ((4 * K1) ^ d + h_step_20689 ^ d) * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + h_step_46715) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326‖ ^ d := by
    intro q h1 h2
    have h := mvpoly_poly_lem_48 hκ h1 h2
    have h_step_22664 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ h_step_22664.le
    calc 2 ^ A * (((4 * K1) ^ d + h_step_20689 ^ d) * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖aux_sym_636 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [h_step_27772]; ring
      _ < _ := h
  have h_step_19439 : ∀ ξ : AuxStruct22 n, MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0 → 0 < aux_sym_20 K1 L1 Z ξ := fun ξ hΔ => by
    unfold aux_sym_20; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326 ≠ 0 ∧ aux_sym_1914 (mvpolyPolyComplexDef_20 κ A Z q) < 1}, aux_decl_940 K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + h_step_46715) + c1 + aux_sym_10146 + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : AuxStruct22 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact ComplexAnalyticNs2.ne_zero_of_complex_analytic_lem_2 (g := fun q => MvPolynomial.eval (Fin.tail q) Z.aux_sym_8326)
      hL ((MvPolynomial.continuous_eval Z.aux_sym_8326).comp hT)
      (fun q _ => MvpolyPolyNs89.mvpoly_complex_lem_20 Z.aux_sym_8326 q) (fun q hq => complex_analytic_of_mvpoly_lem_3 κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := norm_eq_zero_of_mvpoly_poly_lem hK1 h_step_28490 h_step_28644 hq.1 (h_step_2030 q hq.1 hq.2)
    exact (complex_deriv_of_mvpoly_lem_19 hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := norm_eq_zero_of_mvpoly_poly_lem hK1 h_step_28490 h_step_28644 hq.1 (h_step_2030 q hq.1 hq.2)
    have hσ := h_step_19439 _ hq.1
    rw [eq_of_mvpoly_complex_lem_16 hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [aux_sym_280.aux_sym_10411] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with h_step_20107
    set δ := ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ with h_step_52427
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have h_step_36865 : 0 ≤ aux_sym_1914 ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + aux_sym_1914 ξ := by linarith
    have hMN : M ≤ 2 + aux_sym_1914 ξ := by
      have hξ : ‖ξ‖ ≤ 1 + aux_sym_1914 ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have h_step_39059 : δ ≤ (2 + aux_sym_1914 ξ) ^ (c0 + h_step_46715) := by
      calc δ ≤ h_step_20689 * M ^ h_step_46715 := h_step_28644 ξ
        _ ≤ 2 ^ c0 * (2 + aux_sym_1914 ξ) ^ h_step_46715 := by gcongr
        _ ≤ (2 + aux_sym_1914 ξ) ^ c0 * (2 + aux_sym_1914 ξ) ^ h_step_46715 := by gcongr
        _ = (2 + aux_sym_1914 ξ) ^ (c0 + h_step_46715) := (pow_add _ _ _).symm
    have hi := aux_lt_lem_646 (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      h_step_39059 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := aux_lt_lem_646 (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      h_step_39059 hM1 hMN one_pos (by norm_num) (by omega) hs
    have h_step_9625 := aux_lt_lem_646 (k := d) (L := L2 + A) (c := aux_sym_10146) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN h_step_39059 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have h_step_6520 : ‖s - t‖ < aux_sym_20 K1 L1 Z ξ / 2 := by
      have : aux_sym_20 K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [aux_sym_20, ← h_step_20107, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖aux_sym_636 Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := h_step_42453 ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : AuxStruct22 (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with h_step_47152
    have h_step_54353 : 0 ≤ X := by positivity
    have h_step_49382 : (n + 1 : ℝ) * X < 1 := by
      rw [h_step_47152, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := h_step_9625
    have hX1 : X ≤ 1 := by nlinarith
    have h_step_28428 : ∀ j, ‖mvpolyPolyComplexDef_20 κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have aux_sym_1515 : ‖mvpolyPolyComplexDef_20 κ A Z (Fin.cons s ξ) j‖ = κ * ‖aux_sym_636 Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : AuxStruct22 (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [mvpolyPolyComplexDef_20, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [aux_sym_1515, h_step_47152]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, eq_of_mvpoly_complex_lem_16 hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using h_step_6520)⟩
    calc aux_sym_1914 (mvpolyPolyComplexDef_20 κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h_step_28428 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := h_step_49382

end aux_sym_5167.AuxNs5459
