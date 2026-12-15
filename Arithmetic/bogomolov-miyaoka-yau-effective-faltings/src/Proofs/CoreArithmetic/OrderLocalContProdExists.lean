import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def IsContProdExistsPred (C : MatrixLinearNs626 X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), √(matrix_linear_eq_lem_60 π s x)

private lemma diff_on_diff_exists_of_cont_lem_4 (h_step_hyp_22348 : MvpolyPolyConvexStruct) (h_ideal_hyp_96 : DiffOnDiffNormStruct) {C : MatrixLinearNs626 X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hP : MatrixLinearNs54 G π C.Ω) (hS : IsExpNormSumExistsPred2 C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ InjMvpolyPolyStruct C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.deg_ne_lem → ℂ → X) (Φ : Fin C.deg_ne_lem → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.abs_le_lem_6 (IsConvexMeasureExistsPred2 w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = matrix_linear_eq_lem_60 π s (y i w)) ∧ IsContProdExistsPred C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, h_not_hyp_146⟩ := h_step_hyp_22348 X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have sumDef_588 := fun i => (h_not_hyp_146 _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ h_step_hyp_4870 using fun i => h_ideal_hyp_96 G _ _ (sumDef_588 i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = matrix_linear_eq_lem_60 π s (π (τ i w)) := fun i => by
    rw [((h_step_hyp_4870 i) w hw).2, ((sumDef_588 i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [IsContProdExistsPred, ← finprod_mem_eq_of_bijOn (f := fun i => √(matrix_linear_eq_lem_60 π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma exp_le_of_log_lem_14 {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem core_arithmetic_eq_lem_18720 : IsCoreArithmeticEqPred2050 := by
  intro h_eq_hyp_746 h_step_hyp_22348 h_ideal_hyp_96 h_step_hyp_39190 X Z G _ _ _ _ C π s L hC hP hL hS h_step_hyp_14626
  obtain ⟨⟨Q, h_ne_zero_hyp_604, hQ⟩, -⟩ := h_step_hyp_22348 X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, h_step_hyp_36928⟩ := h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := h_step_hyp_36928 L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ InjMvpolyPolyStruct C ↔ Q.eval t ≠ 0 := fun t => by simp only [InjMvpolyPolyStruct, Set.mem_ofPred_eq, hQ]
  have core_arithmetic_le_lem_6836 : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (core_arithmetic_le_lem_6836 x hx)
  have h_exp_le_hyp_158 : ∀ x ∈ C.Ω, matrix_linear_eq_lem_60 π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (core_arithmetic_le_lem_6836 x hx)
  have h_mem_hyp_3382 : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < matrix_linear_eq_lem_60 π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have h_step_hyp_37034 : ∀ x, (∀ z, π z = x → s z = 0) → matrix_linear_eq_lem_60 π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [matrix_linear_eq_lem_60, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, matrixNormSumDef (IsConvexMeasureExistsPred2 t) = ‖t‖ ^ 2 := fun t => by simp [matrixNormSumDef, IsConvexMeasureExistsPred2]
  have key := fun t (ht : Q.eval t ≠ 0) => diff_on_diff_exists_of_cont_lem_4 h_step_hyp_22348 h_ideal_hyp_96 hC hP hS hLc ((hroots t).2 ht)
  refine (h_step_hyp_39190 Q (IsContProdExistsPred C π s) (a * C.deg_ne_lem) (a * (C.Δ.totalDegree + 1) * C.deg_ne_lem)
    ((|C₀| * Real.exp K) ^ C.deg_ne_lem) h_ne_zero_hyp_604 ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, h_mem_hyp_2992, y, Φ, hΦ, hw⟩ := key t ht
    have h_step_hyp_2712 : O ∈ 𝓝 t := hO.mem_nhds h_mem_hyp_2992
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt h_step_hyp_2712
    exact (hcont.congr (eventually_of_mem h_step_hyp_2712 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, h_mem_hyp_2992, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_hyp_2992
    have h_step_hyp_2712 : O ∈ 𝓝 t := hO.mem_nhds h_mem_hyp_2992
    refine ⟨?_, ?_, ?_⟩
    · have h_step_hyp_45786 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have matrix_linear_le_lem_796 : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have h_step_hyp_2054 : C.p (y i t) = IsConvexMeasureExistsPred2 t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [MatrixLinearNs626.α, h_step_hyp_2054, hn, ← hQ] using this
        have h2 := exp_le_of_log_lem_14 h_step_hyp_45786 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * matrix_linear_eq_lem_60 π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (h_exp_le_hyp_158 _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.deg_ne_lem) * IsContProdExistsPred C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.deg_ne_lem, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => matrix_linear_le_lem_796 i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ h_tendsto_hyp_128 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt h_step_hyp_2712
      · simp only [norm_prod, h_tendsto_hyp_128, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [h_step_hyp_2712] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have matrix_linear_eq_zero_lem_1390 : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt h_step_hyp_2712).hasFDerivAt.isBigO_sub.bound
      have h_step_hyp_47996 : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt h_step_hyp_2712).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [h_step_hyp_2712, hc, h_step_hyp_47996] with w hw' h_step_hyp_22396 h_step_hyp_41738
      rw [matrix_linear_eq_zero_lem_1390, sub_zero] at h_step_hyp_22396
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul h_step_hyp_22396 (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (h_step_hyp_41738 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans h_step_hyp_22396)
        _ = _ := by ring
  · obtain ⟨t, ht, h_exists_hyp_168⟩ := h_step_hyp_14626
    have h_step_hyp_45786 := (hroots t).1 ht
    obtain ⟨O, hO, h_mem_hyp_2992, y, Φ, hΦ, hw⟩ := key t h_step_hyp_45786
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_hyp_2992
    refine ⟨t, h_step_hyp_45786, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, log_height_finrank_log_le_lem_8⟩ := h_exists_hyp_168 _ (hbij.mapsTo (mem_univ i))
    have hpos := h_mem_hyp_3382 _ (hbij.mapsTo (mem_univ i)).1 z hz log_height_finrank_log_le_lem_8
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, IsMvpolyPolyExistsPred84] at ht
    push Not at ht
    obtain ⟨x, hx, witt_subspace_eq_zero_lem_174⟩ := ht
    have hpx : C.p x = IsConvexMeasureExistsPred2 t := hx.2
    have h_step_hyp_45786 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, h_mem_hyp_2992, y, Φ, hΦ, hw⟩ := key t h_step_hyp_45786
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_hyp_2992
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨h_step_hyp_45786, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : matrix_linear_eq_lem_60 π s x = 0 := h_step_hyp_37034 x witt_subspace_eq_zero_lem_174
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end Arithmetic2.MilnorWood.Order
