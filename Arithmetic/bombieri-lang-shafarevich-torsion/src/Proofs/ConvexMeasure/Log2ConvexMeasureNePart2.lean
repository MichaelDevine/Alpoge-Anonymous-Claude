import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs3376Slice
import Proofs.ConvexMeasure.ConvexMeasureNs1054PolynomialRingsLe
import Proofs.ConvexMeasure.ConvexMeasureNs1664NormLe182
import Proofs.ConvexMeasure.Log2ContEq56

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private lemma convex_measure_ne_zero_lem_140 (v : Space2 N) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity

private lemma sqrt_norm_le_lem_2 (v : Space2 N) : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma polynomial_rings_eq_zero_lem_200 : matrixNormSumDef (0 : Space2 N) = 0 := by simp [matrixNormSumDef]

private lemma log_exists_lem_68 (X : ℂ → Space2 N) : 0 ≤ derivIntegralDef X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (convex_measure_ne_zero_lem_140 _) (convex_measure_ne_zero_lem_140 _)

private lemma polynomial_rings_eq_lem_1604 (hG : CoreArithmeticStruct482) {y : Space2 N} (hy : y ≠ 0) (V : Space2 N) {c : ℂ} (hc : c ≠ 0) :
    matrixNormDef (c • y) (c • V) = matrixNormDef y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_eq_of_diff_on_diff_lem_2 {X : ℂ → Space2 N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section MatrixLinearClassesNs
variable (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ)

private lemma polynomial_rings_eq_lem_6330 (hP : IsSumIffPred8) {x : Space2 N} {X : ℂ → Space2 N} (hX : C.MatrixLinearNs106 x X)
    {c : ℂ} (hc : c ≠ 0) : C.MatrixLinearNs106 x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have coeff_ne_zero_of_val_lem : matrixNormSumDef (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have norm_le_lem_26 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_eq_of_diff_on_diff_lem_2 hd c hz, norm_le_lem_182]
  field_simp

private lemma polynomial_rings_eq_lem_550 {X : ℂ → Space2 N} (hX : C.toPair.IsDisc X) {c : ℂ} (hc : c ≠ 0) :
    derivIntegralDef (fun z => c • X z) = derivIntegralDef X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have coeff_ne_zero_of_val_lem : matrixNormSumDef (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have norm_le_lem_26 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_eq_of_diff_on_diff_lem_2 hX.1 c hz, norm_le_lem_182]
  field_simp

private lemma convex_measure_eq_lem_1704 (hF : IsContMatrixAbsExistsPred2) (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} (hX : C.toPair.IsDisc X)
    {c : ℂ} (hc : c ≠ 0) : C.derivLogNormDef δ φ (fun z => c • X z) = C.derivLogNormDef δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_eq_of_diff_on_diff_lem_2 hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma polynomial_rings_eq_lem_4194 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) (hφ : IsMatrixLinearNeZeroPred2 φ) (ε : ℝ) {X : ℂ → Space2 N}
    (hX : C.toPair.IsDisc X) {c : ℂ} (hc : c ≠ 0) : C.wittSubspaceDef_534 δ φ ε (fun z => c • X z) = C.wittSubspaceDef_534 δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [MatrixLinearClassesNs.wittSubspaceDef_534, convex_measure_eq_lem_1704 C δ φ hF hφ hX hc, polynomial_rings_eq_lem_550 C hX hc, deriv_eq_of_diff_on_diff_lem_2 hX.1 c h0,
    polynomial_rings_eq_lem_1604 hG (hX.2 0 h0).1.1 _ hc]

private lemma polynomial_rings_eq_zero_lem_322 {x : Space2 N} (hx : x ∈ C.tot_deg_ne_zero_lem_2) : C.MatrixLinearNs106 x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [matrixNormSumDef]⟩

private lemma polynomial_rings_eq_zero_lem_342 (hF : IsContMatrixAbsExistsPred2) (hφ : IsMatrixLinearNeZeroPred2 φ) (ε : ℝ) {x : Space2 N} (hx : x ∈ C.matrix_linear_nonempty_lem_12) :
    C.wittSubspaceDef_534 δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have sumDef_264 : C.sum_eq_lem_32 δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [convexMeasureDef_116]
  simp [MatrixLinearClassesNs.wittSubspaceDef_534, MatrixLinearClassesNs.derivLogNormDef, derivIntegralDef, matrixNormDef, matrixNormSumDef, sumDef_264]

private lemma matrix_linear_le_lem_232 (hG : CoreArithmeticStruct482) (hP : IsSumIffPred8) {x : Space2 N} {D : ℝ} (h_step_hyp_40508 : C.toPair.IsDerivLePred x D)
    {X : ℂ → Space2 N} (hX : C.MatrixLinearNs106 x X) : matrixNormDef (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_hyp_61424 : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h_step_hyp_61424 hc
  have hdisc : C.toPair.IsDisc fun z => c⁻¹ • X z := (polynomial_rings_eq_lem_6330 C hP hX (inv_ne_zero hc0)).1
  have h := h_step_hyp_40508 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_eq_of_diff_on_diff_lem_2 hd.1 _ h0] at h
  have he : matrixNormDef (X 0) (deriv X 0) = matrixNormDef x (c⁻¹ • deriv X 0) := by
    rw [← polynomial_rings_eq_lem_1604 hG h_step_hyp_61424 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end MatrixLinearClassesNs

section MatrixLinearClassesNs
variable (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ)

private lemma abelian_heights_le_lem_226 (hG : CoreArithmeticStruct482) (hP : IsSumIffPred8) {x : Space2 N} {D A ε : ℝ} (h_step_hyp_40508 : C.toPair.IsDerivLePred x D)
    (hA : ∀ X, C.MatrixLinearNs106 x X → -A ≤ C.derivLogNormDef δ φ X) {X : ℂ → Space2 N} (hX : C.MatrixLinearNs106 x X) :
    C.wittSubspaceDef_534 δ φ ε X ≤ D + A - ε * derivIntegralDef X := by
  have h1 := matrix_linear_le_lem_232 C hG hP h_step_hyp_40508 hX
  have h2 := hA X hX
  simp only [MatrixLinearClassesNs.wittSubspaceDef_534]
  linarith

private lemma polynomial_rings_exists_lem_772 (hH : ConvexMeasureNs814) (hG : CoreArithmeticStruct482) (hP : IsSumIffPred8) (hF : IsContMatrixAbsExistsPred2)
    (hE : IsDiffOnDiffIntegrableExistsPred) (hD : IsDerivLogAbsExistsPred) (h_le_hyp_12138 : IsTendstoNeZeroPred4) (hφ : IsMatrixLinearNeZeroPred2 φ) {x : Space2 N} {D A : ℝ} (hx : x ∈ C.tot_deg_ne_zero_lem_2)
    (h_step_hyp_40508 : C.toPair.IsDerivLePred x D) (hA : ∀ X, C.MatrixLinearNs106 x X → -A ≤ C.derivLogNormDef δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.IsMvpolyPolyLePred δ φ ε x X := by
  set S := {g | ∃ X, C.MatrixLinearNs106 x X ∧ C.wittSubspaceDef_534 δ φ ε X = g} with hS
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨_, fun _ => x, polynomial_rings_eq_zero_lem_322 C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := abelian_heights_le_lem_226 C δ φ (ε := ε) hG hP h_step_hyp_40508 hA hX
    nlinarith [log_exists_lem_68 X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.MatrixLinearNs106 x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.wittSubspaceDef_534 δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup coeff_ne_zero_of_val_lem (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, polynomial_rings_eq_lem_6330 C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [polynomial_rings_eq_lem_4194 C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X h_step_hyp_5936 h_step_hyp_61424 h_eq_hyp_3916 using hseq
  set L := (D + A - M + 1) / ε with hL
  have h_finrank_le_hyp_168 : ∀ k, derivIntegralDef (X k) ≤ L := by
    intro k
    have h1 := abelian_heights_le_lem_226 C δ φ (ε := ε) hG hP h_step_hyp_40508 hA (h_step_hyp_5936 k)
    have h2 := h_eq_hyp_3916 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < matrixNormSumDef x := by
    rcases (convex_measure_ne_zero_lem_140 x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * matrixNormSumDef x ≤ matrixNormSumDef (X k z) ∧ matrixNormSumDef (X k z) ≤ Real.exp κ * matrixNormSumDef x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := ConvexMeasureNs1054.diff_on_diff_integrable_ne_zero_lem (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (h_step_hyp_5936 k).1.1 (fun z hz => ((h_step_hyp_5936 k).1.2 z hz).1.1) (h_step_hyp_5936 k).2.2 (h_finrank_le_hyp_168 k) z hz
    rwa [h_step_hyp_61424 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 r hr
    exact ⟨Real.sqrt (Real.exp κ * matrixNormSumDef x), fun k z hz =>
      (sqrt_norm_le_lem_2 _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, h_tot_deg_le_hyp_96, hconv⟩ :=
    CoreArithmeticNs3376.diff_on_diff_tendsto_exists_lem hH X (fun k => (h_step_hyp_5936 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_hyp_36436 : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz h_step_hyp_61844
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 ‖z‖ (by simpa using hz)
    have h_step_hyp_41780 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by unfold matrixNormSumDef; fun_prop
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Real.exp (-κ) * matrixNormSumDef x ≤ matrixNormSumDef (Y z) :=
      ge_of_tendsto ((h_step_hyp_41780.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [h_step_hyp_61844, polynomial_rings_eq_zero_lem_200] at polynomial_rings_le_of_mvpoly_poly_lem_152
    have : 0 < Real.exp (-κ) * matrixNormSumDef x := by positivity
    linarith
  have h_mem_hyp_2608 : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [h_step_hyp_61424] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have h_step_hyp_22868 : C.toPair.IsDisc Y :=
    h_le_hyp_12138 N n C.toPair (fun k => X (σ k)) Y (fun k => (h_step_hyp_5936 (σ k)).1) hconv h_step_hyp_36436 (h_mem_hyp_2608 ▸ hx)
  obtain ⟨h_step_hyp_52078, h_frequently_hyp⟩ := ConvexMeasureNs1980.convex_measure_frequently_of_tendsto_lem hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => h_step_hyp_5936 (σ k)) (fun k => h_step_hyp_61424 (σ k)) (fun k => h_finrank_le_hyp_168 (σ k)) Y h_step_hyp_22868 hconv
  have h_le_hyp_13354 : M ≤ C.wittSubspaceDef_534 δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, h_le_hyp_14978⟩ := ((h_frequently_hyp (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := h_eq_hyp_3916 (σ k)
    have h_le_hyp_8620 : (K : ℝ) ≤ σ k := by exact_mod_cast h_le_hyp_14978.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, h_step_hyp_52078, fun Z IsConvexMeasureExistsPred82 => (le_csSup hbdd ⟨Z, IsConvexMeasureExistsPred82, rfl⟩).trans h_le_hyp_13354⟩

end MatrixLinearClassesNs

theorem polynomial_rings_eq_lem_6256 : IsCoreArithmeticEqPred2252 := by
  intro hH hG _ hE hP hF hD hT h_le_hyp_12138 N n C δ φ x D hφ hx h_step_hyp_40508 h_log_hyp_276 η hη
  obtain ⟨A, hA⟩ :=
    ConvexMeasureNs1664.convex_measure_exists_lem_408 hG hP hF hD hT C δ φ hφ x h_log_hyp_276
  have schemes_curves_eq_lem_3492 : ∀ ε : ℝ, 0 < ε → ∃ X, C.IsMvpolyPolyLePred δ φ ε x X := fun ε hε =>
    polynomial_rings_exists_lem_772 C δ φ hH hG hP hF hE hD h_le_hyp_12138 hφ hx h_step_hyp_40508 hA hε
  choose! h_step_hyp_12612 hXe using schemes_curves_eq_lem_3492
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with h_step_hyp_55846
  have he : ∀ k, 0 < e k := fun k => by positivity
  have h_step_hyp_34494 : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [h_step_hyp_55846, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.wittSubspaceDef_534 δ φ (e k) (h_step_hyp_12612 (e k)) with h_step_hyp_7092
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (polynomial_rings_eq_zero_lem_322 C hx)
    rwa [polynomial_rings_eq_zero_lem_342 C δ φ hF hφ _ hx.1] at this
  have h_le_hyp_3044 : ∀ k, a k ≤ D + A := fun k => by
    have := abelian_heights_le_lem_226 C δ φ (ε := e k) hG hP h_step_hyp_40508 hA (hXe (e k) (he k)).1
    nlinarith [log_exists_lem_68 (h_step_hyp_12612 (e k)), he k]
  have core_arithmetic_exists_lem_630 : ∀ k, a k + e k / 2 * derivIntegralDef (h_step_hyp_12612 (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [h_step_hyp_7092, MatrixLinearClassesNs.wittSubspaceDef_534, h_step_hyp_34494] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have h_finrank_le_hyp_142 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [h_finrank_le_hyp_142 m, h_le_hyp_3044 m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have h_le_hyp_12408 : e k ≤ η / 2 := by
    simp only [h_step_hyp_55846]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, h_step_hyp_12612 (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := core_arithmetic_exists_lem_630 k
    nlinarith
  · have h1 := matrix_linear_le_lem_232 C hG hP h_step_hyp_40508 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (log_exists_lem_68 (h_step_hyp_12612 (e k)))
    simp only [h_step_hyp_7092, MatrixLinearClassesNs.wittSubspaceDef_534] at h2
    linarith

end Arithmetic2.Hyperbolic.Log2
