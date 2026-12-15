import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_subset_lem_38 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.matrix_linear_eventually_lem_2 φ ⊆ U.matrix_linear_eventually_lem_2 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold MatrixLinearNs626.mass_2
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma matrix_linear_eq_lem_8074 {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma card_norm_le_lem_32 {N : ℕ} (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma log_le_lem_1576 {X : Type} {N : ℕ} (U : MatrixLinearNs626 X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (card_norm_le_lem_32 _))

private lemma matrix_linear_le_lem_1416 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {φ ψ : X → ℝ} (hψ : U.ConvexMeasureAlgebraNs ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.matrix_linear_eventually_lem_2 φ) ≤ dim (U.matrix_linear_eventually_lem_2 ψ) := by
  have := ((l.val_fld_2340 _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (matrix_linear_subset_lem_38 U h))

private lemma matrix_linear_eventually_lem_76 {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, det_eq_lem_132⟩ := (h.and ha').exists
  linarith

private lemma matrix_linear_le_lem_2108 (l : CoreArithmeticNs134) (val_fld_2960 : IsMatrixLinearNeZeroPred8) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : MatrixLinearNs626 X N) (hW : W.IsMatrixLinearEqPred1430) {ψ P Q : X → ℝ} (hψ : W.ConvexMeasureAlgebraNs ψ) (hP : W.ConvexMeasureAlgebraNs P) (hQ : W.ConvexMeasureAlgebraNs Q)
    (hP0 : ∀ x, 0 ≤ P x) (h_ne_zero_hyp_604 : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.core_arithmetic_eq_lem_244 (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.matrix_linear_eventually_lem_2 (s • (ψ + ε • Q))) ≤ dim (W.matrix_linear_eventually_lem_2 (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have matrix_linear_exists_lem_1318 : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one matrix_linear_exists_lem_1318
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [h_step_hyp_16728]
    field_simp
  have matrix_linear_mem_lem_2736 : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_508.le ha, mul_nonneg matrix_linear_exists_lem_1318 ha]
  have val_fld_5822 : W.ConvexMeasureAlgebraNs (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have h_step_hyp_55652 : W.ConvexMeasureAlgebraNs (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have val_fld_6406 : W.ConvexMeasureAlgebraNs (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (val_fld_2960 N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (matrix_linear_eq_lem_8074 W) val_fld_5822 h_step_hyp_55652 hg hg0).1
  refine hmul.trans (matrix_linear_le_lem_1416 l W hW.1 val_fld_6406 fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (h_ne_zero_hyp_604 x), mul_le_mul_of_nonneg_right matrix_linear_mem_lem_2736 (hP0 x)]

private lemma matrix_linear_le_lem_1182 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.matrix_linear_eventually_lem_2 (s • (φ + ε • V.α))) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (φ + δ • U.α)))) :
    V.convex_measure_eq_lem_7024 φ ≤ U.convex_measure_eq_lem_7024 φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold MatrixLinearNs626.convex_measure_eq_lem_7024
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h δ δ.2
  have h_step_hyp_61352 : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 _ X U hU).2.2.2.2.2.2.1
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_hyp_61352)
  obtain ⟨C, hC⟩ := ((l.val_fld_2340 _ X U hU).2 _ h_eq_hyp_1204).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine matrix_linear_eventually_lem_76 ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.matrix_linear_eventually_lem_2 (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma mvpoly_poly_tot_deg_le_lem_186 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) (hU : U.IsMvpolyPolyAbsNeZeroPred2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.matrix_linear_prop_of_norm_lem_16 N X U hU).1 U.Δ
  have val_fld_5610 : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans val_fld_5610, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + matrixNormSumDef (U.p x) := le_add_of_nonneg_right (card_norm_le_lem_32 _)
  have hP0 : 0 ≤ 1 + matrixNormSumDef (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans val_fld_5610) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + matrixNormSumDef (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ val_fld_5610 (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans val_fld_5610) _)
    _ = (max 1 C₀ * (1 + matrixNormSumDef (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma mvpoly_poly_tot_deg_le_lem_28 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, h_le_hyp_3296, hC₁⟩ := mvpoly_poly_tot_deg_le_lem_186 l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + matrixNormSumDef (U.p x) := add_nonneg zero_le_one (card_norm_le_lem_32 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + matrixNormSumDef (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + matrixNormSumDef (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma matrix_linear_exists_lem_1102 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : MatrixLinearNs626 X n) (J : X → ℂ)
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hUV : U.IsCoeffEqZeroPred6 V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.core_arithmetic_eq_lem_244 ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, h_step_hyp_61992, hpf⟩, h_step_hyp_59130, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := mvpoly_poly_tot_deg_le_lem_28 l U hU hh
  choose a ha using fun i => mvpoly_poly_tot_deg_le_lem_28 l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C val_fld_5594 hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.ComplexAnalyticNs154 fun x => MvPolynomial.eval (U.p x) U.Δ := (h_step_hyp_59130 _ ((l.matrix_linear_prop_of_norm_lem_16 n X U hU).1 U.Δ)).1
  have h_le_hyp_3440 : V.ComplexAnalyticNs154 h := (h_step_hyp_59130 h hh).1
  have h_step_hyp_14928 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [h_step_hyp_61992] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (h_le_hyp_3440 O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [h_step_hyp_61992] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + matrixNormSumDef (U.p x) := add_pos_of_pos_of_nonneg one_pos (card_norm_le_lem_32 _)
    have hQ : 0 < 1 + matrixNormSumDef (V.p x) := add_pos_of_pos_of_nonneg one_pos (card_norm_le_lem_32 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, MatrixLinearNs626.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have matrix_linear_eq_lem_4104 : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + matrixNormSumDef (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + matrixNormSumDef (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold Hyperbolic.matrixNormSumDef
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + matrixNormSumDef (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + matrixNormSumDef (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add matrix_linear_eq_lem_4104 (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + matrixNormSumDef (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ h_step_hyp_14928.1)) h_step_hyp_14928.2 this

theorem matrix_linear_eq_lem_10422 : IsMatrixLinearEqPred96 := by
  intro l _ val_fld_2960 _ val_fld_806 n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have polynomial_rings_eq_lem_148 := l.change (n + 1) X U V J hU hUV
  have hV : V.IsMatrixLinearEqPred1430 := polynomial_rings_eq_lem_148.1
  have h_step_hyp_7674 : ∀ ψ, U.ConvexMeasureAlgebraNs ψ → V.ConvexMeasureAlgebraNs ψ := polynomial_rings_eq_lem_148.2.2.1
  have hcov := polynomial_rings_eq_lem_148.2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)
  have matrixLinearDef_1196 := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs
  have h_eq_hyp_7484 := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X V hV.1
  have h_step_hyp_61352 : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span matrixLinearDef_1196.2.2.2.2.2.2.1
  have h_step_hyp_34350 : V.ConvexMeasureAlgebraNs V.α := Submodule.subset_span h_eq_hyp_7484.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.ConvexMeasureAlgebraNs ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (matrixLinearDef_1196.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.ConvexMeasureAlgebraNs ψ → dim (V.matrix_linear_eventually_lem_2 ψ) = dim (U.matrix_linear_eventually_lem_2 ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.ConvexMeasureAlgebraNs (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_hyp_61352))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := matrix_linear_exists_lem_1102 l U V J hUs hUV
    refine matrix_linear_le_lem_1182 l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_le_lem_2108 l val_fld_2960 V hV (h_step_hyp_7674 φ hφ) (h_step_hyp_7674 _ h_step_hyp_61352) h_step_hyp_34350 (log_le_lem_1576 U)
      (log_le_lem_1576 V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (val_fld_806 n X V U.α hV (h_step_hyp_7674 _ h_step_hyp_61352)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine matrix_linear_le_lem_1182 l V U hV.1 (h_step_hyp_7674 φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_le_lem_2108 l val_fld_2960 V hV (h_step_hyp_7674 φ hφ) h_step_hyp_34350 (h_step_hyp_7674 _ h_step_hyp_61352) (log_le_lem_1576 V)
      (log_le_lem_1576 U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, h_step_hyp_61992, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, core_arithmetic_eq_zero_lem_46⟩
      have h_step_hyp_248 : U.ConvexMeasureAlgebraNs ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ h_step_hyp_248)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 core_arithmetic_eq_zero_lem_46
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [h_step_hyp_61992] at hx
        exact hx.1
      have hgV : V.ComplexAnalyticNs154 g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have h_mem_hyp_3400 : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have deriv_sum_eq_of_analytic_lem := l.deriv_sum_eq_of_analytic_lem (n + 1) X U hUs
        have hclo := (deriv_sum_eq_of_analytic_lem.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, h_mem_hyp_3400, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have h_step_hyp_17194 : ContinuousOn h U.Ω := deriv_sum_eq_of_analytic_lem.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, h_step_hyp_8640⟩ := continuousOn_iff'.1 h_step_hyp_17194 {0}ᶜ isOpen_compl_singleton
        have h_step_hyp_14928 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [h_step_hyp_61992] at hx₀
          exact hx₀
        have h_mem_hyp_2622 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨h_step_hyp_14928.2, h_step_hyp_14928.1⟩
          rw [h_step_hyp_8640] at this
          exact this.1
        obtain ⟨y, polynomial_rings_le_lem_1006, hyU, hy⟩ := mem_closure_iff.1 (hclo h_step_hyp_14928.1) t ht h_mem_hyp_2622
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨polynomial_rings_le_lem_1006, hyU⟩
          rw [← h_step_hyp_8640] at this
          rw [h_step_hyp_61992]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end Arithmetic2.MilnorWood.CoreArithmeticNs56
