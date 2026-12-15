import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs1092.ComplexAnalyticNs72

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private def contSumDef (l : Space2 N) : Space2 N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma mvpoly_poly_eq_lem_1872 (l w : Space2 N) : contSumDef l w = l ⬝ᵥ w := by
  simp [contSumDef, dotProduct]

private lemma euclid_deriv_eq_of_mvpoly_poly_lem_8 (P : MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    HasFDerivAt (fun x : Space2 N => MvPolynomial.eval x P) (contSumDef (deriv_sum_eq_lem_42 P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : contSumDef (deriv_sum_eq_lem_42 (MvPolynomial.C a) y) = 0 := by
      ext w; simp [mvpoly_poly_eq_lem_1872, deriv_sum_eq_lem_42, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [mvpoly_poly_eq_lem_1872, deriv_sum_eq_lem_42, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : Space2 N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [mvpoly_poly_eq_lem_1872, deriv_sum_eq_lem_42, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma complex_analytic_prop_lem_8 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → Space2 N} {f' : G →L[ℂ] Space2 N} {w : G} (hf : HasFDerivAt f f' w)
    (h_mem_hyp_2430 : ∀ᶠ w' in 𝓝 w, f w' ∈ C.matrix_linear_nonempty_lem_12) (e : G) : C.ConvexMeasureConeNs6 (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((contSumDef (deriv_sum_eq_lem_42 (C.eqn j) (f w))).comp f') w := (euclid_deriv_eq_of_mvpoly_poly_lem_8 _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [h_mem_hyp_2430] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [mvpoly_poly_eq_lem_1872] using this

private lemma complex_analytic_eq_lem_568 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → Space2 N} {f' : G →L[ℂ] Space2 N} {w : G} (hf : HasFDerivAt f f' w) (l : Space2 N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((contSumDef l).comp f') w := by
    convert (contSumDef l).hasFDerivAt.comp w hf using 1
    funext w'; simp [mvpoly_poly_eq_lem_1872]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [mvpoly_poly_eq_lem_1872] using this

private lemma complex_analytic_prop_lem_40 (val_fld_4704 : IsMvpolyPolyCompactIffPred) (C : Cone N n) {p : Space2 N} {D : Fin (n + 1) → Space2 N}
    (h : C.IsFrame p D) {c : ℂ} (hc : c ≠ 0) : C.IsFrame (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((val_fld_4704 N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma norm_sum_le_lem_132 (l w : Space2 N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma matrix_linear_eq_lem_7844 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → Space2 N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def contDef_32 : Space2 n →L[ℂ] Space2 (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => Space2 n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma complex_analytic_eq_zero_lem_14 (w : Space2 n) : contDef_32 w 0 = 0 := by simp [contDef_32]

private lemma norm_le_lem_764 (w : Space2 n) (j : Fin n) : contDef_32 w j.succ = w j := by simp [contDef_32]

private lemma norm_abs_le_lem_122 (w : Space2 n) : ‖contDef_32 w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [complex_analytic_eq_zero_lem_14]
  | succ j => rw [norm_le_lem_764]; exact norm_le_pi_norm w j

private lemma deriv_eq_of_diff_lem_76 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N} {y : Space2 N} {L : Fin (n + 1) → Space2 N}
    (ι : G →L[ℂ] Space2 (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] Space2 N).prod ((0 : G →L[ℂ] (Fin (n + 1) → Space2 N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma deriv_eq_lem_728 (C : Cone N n) {h_step_hyp_48196 : ℝ}
    {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N} {y : Space2 N} {L : Fin (n + 1) → Space2 N}
    (hE : ∀ v ∈ closedBall (0 : Space2 (n + 1)) h_step_hyp_48196, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.matrix_linear_nonempty_lem_12 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : Space2 (n + 1)} (core_arithmetic_eq_lem_15176 : v ∈ ball (0 : Space2 (n + 1)) h_step_hyp_48196) :
    C.IsFrame (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := deriv_eq_of_diff_lem_76 (G := Space2 (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall core_arithmetic_eq_lem_15176)).1.differentiableAt
  have h_step_hyp_47996 : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : Space2 (n + 1)) h_step_hyp_48196 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds core_arithmetic_eq_lem_15176) ball_subset_closedBall
  have h_sum_hyp_218 : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := complex_analytic_eq_lem_568 hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (h_step_hyp_47996.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall core_arithmetic_eq_lem_15176)).2.1, fun a => ?_, ?_⟩
  · have := complex_analytic_prop_lem_8 C hd (h_step_hyp_47996.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (contSumDef (L a)) hg
    simpa [map_sum, mvpoly_poly_eq_lem_1872, h_sum_hyp_218] using this

theorem complex_analytic_mem_lem_30 (val_fld_4704 : IsMvpolyPolyCompactIffPred) (h_card_hyp_78 : ComplexAnalyticNs64) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → Space2 N) B L (V : ℂ → Space2 N) Y, C.IsMatrixLinearEqPred736 T X B L → IsAnalyticDerivNormLePred T V →
      C.ComplexAnalyticStruct8 ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → Space2 N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.IsFrame (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨h_step_hyp_48196, h_mem_hyp_3336, E, hE⟩ := h_card_hyp_78 N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (h_step_hyp_48196 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (h_step_hyp_48196 / (4 * K))) with h_le_hyp_12318
  have h_lt_hyp_612 : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, h_le_hyp_11880, h_step_hyp_18248, h_ne_zero_hyp_1758⟩ := hX
  obtain ⟨h_mem_hyp_928, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have h_step_hyp_44056 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have h_sum_hyp_218 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have h_le_hyp_5712 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (h_ne_zero_hyp_1758.2.1 z hz)
  have h_norm_le_hyp_84 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := norm_sum_le_lem_132 (L z 0) (X z)
    rw [h_sum_hyp_218 z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact h_le_hyp_5712 z hz 0
  have h_step_hyp_260 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : Space2 (n + 1)) h_step_hyp_48196,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.matrix_linear_nonempty_lem_12 ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have h_eq_hyp_8498 : ‖X z‖ ≤ T := h_le_hyp_11880.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), h_norm_le_hyp_84 z hz]) ?_ (by linarith [h_ne_zero_hyp_1758.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, h_step_hyp_18248.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have matrix_linear_eq_lem_9940 : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → Space2 n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → Space2 N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, contDef_32 (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_58940 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ contDef_32 (u t z) ∈ ball (0 : Space2 (n + 1)) h_step_hyp_48196 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < h_step_hyp_48196 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have h_eq_hyp_5348 : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := norm_sum_le_lem_132 _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_le_hyp_5712 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) h_step_hyp_44056
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have abs_eq_lem_1044 : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, h_sum_hyp_218 z hz 0]; simp
    have core_arithmetic_mem_lem_832 : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := h_eq_hyp_5348 0
      rw [← abs_eq_lem_1044] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have h_ne_zero_hyp_144 : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at core_arithmetic_mem_lem_832; linarith
    refine ⟨h_ne_zero_hyp_144, ?_⟩
    have combinatoricsGraphDef_132 : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, h_sum_hyp_218 z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [h_eq_hyp_5348 j.succ, mul_le_mul_of_nonneg_left core_arithmetic_mem_lem_832 (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [norm_abs_le_lem_122 (u t z)]
  have matrix_eq_zero_lem_168 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, contDef_32 (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨h_ne_zero_hyp_144, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_58940 t ht z hz
    have h_step_hyp_52078 : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (h_mem_hyp_928 t (hsub ht) z hz).1
    have h_step_hyp_36432 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (h_ne_zero_hyp_1758.1 z hz).comp analyticAt_snd
    have h_step_hyp_31534 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (h_le_hyp_11880.1 z hz).comp analyticAt_snd
    have h_eq_hyp_4546 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => Space2 N) a).analyticAt _).comp h_step_hyp_36432
    have h_step_hyp_61688 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact matrix_linear_eq_lem_7844 (h_eq_hyp_4546 0) h_step_hyp_52078
    have h_abs_le_hyp_170 : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (matrix_linear_eq_lem_7844 (h_eq_hyp_4546 j.succ) h_step_hyp_52078).div h_step_hyp_61688 h_ne_zero_hyp_144
    have h_mem_hyp_18 : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, contDef_32 (u p.1 p.2))) (t, z) :=
      h_step_hyp_31534.prod (h_step_hyp_36432.prod ((contDef_32.analyticAt _).comp h_abs_le_hyp_170))
    have h_step_hyp_8266 : AnalyticAt ℂ E (X z, L z, contDef_32 (u t z)) := ((h_step_hyp_260 z hz).2 _ (ball_subset_closedBall core_arithmetic_eq_lem_15176)).1
    have h_zmod_eq_hyp_14 : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, contDef_32 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq h_step_hyp_8266 h_mem_hyp_18 rfl
    have h_step_hyp_14018 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, contDef_32 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq h_step_hyp_8266.fderiv h_mem_hyp_18 rfl
    refine ⟨h_step_hyp_61688.smul h_zmod_eq_hyp_14, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, contDef_32 (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (Space2 N)
        (((0 : Space2 N), (0 : Fin (n + 1) → Space2 N), (Pi.single a 1 : Space2 (n + 1))))).analyticAt _).comp
          h_step_hyp_14018
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, contDef_32 (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact h_step_hyp_61688.smul (AnalyticAt.pi hD)
  have coreArithmeticDef_2274 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, contDef_32 (u t z)) := by
    intro z hz
    have h_mem_hyp_210 : X z ∈ C.matrix_linear_nonempty_lem_12 := (hfr z hz).1.1
    have h_mem_hyp_3610 : ∀ w ∈ ball (0 : Space2 n) h_step_hyp_48196, contDef_32 w ∈ closedBall (0 : Space2 (n + 1)) h_step_hyp_48196 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (norm_abs_le_lem_122 w).trans hw.le
    set χ : Space2 n → Space2 N := fun w => E (X z, L z, contDef_32 w) with hχ
    have h_step_hyp_15156 : ∀ w ∈ ball (0 : Space2 n) h_step_hyp_48196, ∀ a,
        L z a ⬝ᵥ χ w = contDef_32 w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((h_step_hyp_260 z hz).2 _ (h_mem_hyp_3610 w hw)).2.2 a
      rw [dotProduct_sub, h_sum_hyp_218 z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, contDef_32 w) = _
      linear_combination this
    have h_step_hyp_23934 : ∀ w ∈ ball (0 : Space2 n) h_step_hyp_48196, HasFDerivAt χ ((fderiv ℂ E (X z, L z, contDef_32 w)).comp
        ((0 : Space2 n →L[ℂ] Space2 N).prod ((0 : Space2 n →L[ℂ] (Fin (n + 1) → Space2 N)).prod contDef_32))) w :=
      fun w hw => deriv_eq_of_diff_lem_76 contDef_32 ((h_step_hyp_260 z hz).2 _ (h_mem_hyp_3610 w hw)).1.differentiableAt
    have h_step_hyp_54714 : AnalyticAt ℂ χ 0 := by
      have h0 := ((h_step_hyp_260 z hz).2 (contDef_32 0) (h_mem_hyp_3610 0 (mem_ball_self h_mem_hyp_3336))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (contDef_32.analyticAt 0))) rfl
    have h_le_hyp_8654 : χ 0 = X z := by
      show E (X z, L z, contDef_32 0) = X z
      rw [map_zero]; exact (h_step_hyp_260 z hz).1
    have h_eventually_hyp_94 : ∀ᶠ w in 𝓝 (0 : Space2 n), C.IsFrame (χ w) (derivDef_128 χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h_mem_hyp_3336)] with w hw
      have h_mem_hyp_2430 : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.matrix_linear_nonempty_lem_12 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((h_step_hyp_260 z hz).2 _ (h_mem_hyp_3610 w' hw')).2.1
      have h_mem_hyp_3452 : χ w ∈ C.matrix_linear_nonempty_lem_12 := h_mem_hyp_2430.self_of_nhds
      have hfd := h_step_hyp_23934 w hw
      have h_step_hyp_42908 : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = contDef_32 e a := by
        intro e a
        rw [hfd.fderiv]
        refine complex_analytic_eq_lem_568 hfd (L z a) ((ContinuousLinearMap.proj a).comp contDef_32)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [h_step_hyp_15156 w' hw' a]; rfl
      refine ⟨h_mem_hyp_3452, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((val_fld_4704 N n C).2.2 _ h_mem_hyp_3452).2.1
          simpa [derivDef_128] using hV'.2.1 0
        | succ j =>
          simp only [derivDef_128, Fin.cons_succ]
          rw [hfd.fderiv]
          exact complex_analytic_prop_lem_8 C hfd h_mem_hyp_2430 (convexMeasureDef_898 j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (contDef_32 w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * contDef_32 (convexMeasureDef_898 j) a = 0 := by
          intro a
          have := congrArg (contSumDef (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [mvpoly_poly_eq_lem_1872, derivDef_128, h_step_hyp_15156 w hw a, h_step_hyp_42908] using this
        have hg0 : g 0 = 0 := by simpa [complex_analytic_eq_zero_lem_14] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [norm_le_lem_764, hg0, convexMeasureDef_898, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((val_fld_4704 N n C).2.2 (X z) h_mem_hyp_210).2.2.2.2 χ 0 h_step_hyp_54714 h_le_hyp_8654 h_eventually_hyp_94 (ball (0 : Space2 n) h_step_hyp_48196)
      (isOpen_ball.mem_nhds (mem_ball_self h_mem_hyp_3336))
    have h_mem_hyp_1202 : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (h_mem_hyp_928 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have h_mem_hyp_2608 : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.matrix_linear_nonempty_lem_12] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (h_mem_hyp_1202 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, h_mem_hyp_2608] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (h_mem_hyp_928 t ht z hz).2
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, contDef_32 (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', h_step_hyp_40744⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, h_step_hyp_40744, dotProduct_smul, h_step_hyp_15156 w hw 0, complex_analytic_eq_zero_lem_14]; simp
      have h_poly_hyp_90 : c' ≠ 0 := by
        rintro rfl
        have := (h_mem_hyp_928 t ht z hz).2.1
        rw [h_step_hyp_40744, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', h_step_hyp_40744, dotProduct_smul, h_step_hyp_15156 w hw j.succ, norm_le_lem_764]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, contDef_32 (u t z))
      rw [hu', hc', h_step_hyp_40744]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => h_mem_hyp_1202 t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (matrix_eq_zero_lem_168 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self h_lt_hyp_612) matrix_linear_eq_of_mvpoly_poly_lem_12 ht
  have h_mem_hyp_1218 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(matrix_eq_zero_lem_168 t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨h_ne_zero_hyp_144, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_58940 t ht z hz
    rw [hF, coreArithmeticDef_2274 z hz t ht]
    exact complex_analytic_prop_lem_40 val_fld_4704 C (deriv_eq_lem_728 C (h_step_hyp_260 z hz).2 core_arithmetic_eq_lem_15176) h_ne_zero_hyp_144
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, h_mem_hyp_1218 t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, h_mem_hyp_1218 t ht, hc0]
    rw [hF, hF, hc0, hu0]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs1092.ComplexAnalyticNs72
