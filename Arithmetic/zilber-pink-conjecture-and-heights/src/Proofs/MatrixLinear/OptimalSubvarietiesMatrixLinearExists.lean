import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRings280

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def matrix_linear_exists_lem {G : ℕ} (F : AbelianHeightsNs14 G ℂ) (A B : ArtinGaloisNs1088 G) : Matrix (artinGaloisDef_1040 G) (Fin G) ℂ := F * (fromRows A B : Matrix (artinGaloisDef_1040 G) (Fin G) ℂ)
theorem card_abs_sum_mem_lem {G n : ℕ} (F : AbelianHeightsNs14 G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → ArtinGaloisNs1088 G) (a : artinGaloisDef_1040 G) (j : Fin G) :
    matrix_linear_exists_lem F 1 (∑ s, t s • Ξ s) a j = matrix_linear_exists_lem F 1 0 a j + ∑ s, t s * matrix_linear_exists_lem F 0 (Ξ s) a j := by
  have : fromRows (1 : ArtinGaloisNs1088 G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [matrix_linear_exists_lem, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, matrix_linear_exists_lem]
theorem matrix_linear_eq_lem_7772 {G : ℕ} (T k : ArtinGaloisNs1088 G) (i j : Fin G) :
    (matrixDef_106 T * k) (inl i) j = (T * k) i j ∧ (matrixDef_106 T * k) (inr i) j = k i j := by simp [matrixDef_106, fromRows_mul]
theorem matrix_linear_eq_lem_13622 {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] diffDerivDef_2 G) (Λ : ArtinGaloisNs1088 G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem matrix_linear_prop_of_analytic_matrix_lem (l : coreArithmeticDef_1042) {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {𝔮 : Lie (g + r)} (hu : subsetEqualIndicator g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → MatrixLinearNs1734 r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (CoreArithmeticNs2740 : ∀ a : Fin u → ℂ, ∑ i, a i • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i)) = 0 → ∀ i, a i = 0)
    {p : ArtinGaloisNs1088 (g + r)} {β : (Fin z → ℂ) → ArtinGaloisNs1088 (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (mvpoly_poly_eq_lem_1986 : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (polynomial_rings_eq_lem_4406 : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, ConvexMeasureNs1540 𝔮 (β w) ∧ β w ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ submodule_abs_mem_lem_20 (subsetEqualIndicator g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → diffDerivDef_2 (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (ConvexMeasureNs1540 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i))) := by
  let S' : Fin u → ArtinGaloisNs1088 r := fun i => (Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] diffDerivDef_2 (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => IsMatrixCoeffMatrixEqZeroPred g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = IsMatrixCoeffMatrixEqZeroPred g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (matrixLinearDef_1476 g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → diffDerivDef_2 (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have h_step_hyp_20704 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    tensor_liouville_prop_lem_198 fun i j => mvpoly_poly_eq_lem_1986 i j _ (hR w hw)
  have core_arithmetic_mem_lem_248 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((h_step_hyp_20704 w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have schemesCurvesDef_832 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((h_step_hyp_20704 w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have coreArithmeticDef_2210 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ConvexMeasureNs1540 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p :=
    fun w hw => by
      obtain ⟨x1, core_arithmetic_le_lem_5742, -⟩ := polynomial_rings_eq_lem_4406 _ (hR w hw)
      have y : Matrix.of (B w) ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) (β (R w)) := by
        rw [(((l.val_fld_3830 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 hu _ y), y.1, fun f hf h0 =>
        (convex_measure_eq_zero_lem_1000 hf ((D.sep _ x1.1 _ y.1).2 (artin_galois_mem_lem_1248 _ y))).2 (core_arithmetic_le_lem_5742.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨core_arithmetic_mem_lem_248 w hw, coreArithmeticDef_2210 w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (schemesCurvesDef_832 w hw a).symm.trans e
    have matrix_linear_eq_lem_9940 : R a = 0 := (polynomial_rings_eq_lem_4406 _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change matrixLinearDef_1476 g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (submodule_mem_lem_160 (S1 i) _)))
    rw [matrix_linear_eq_lem_9940, map_zero, zero_add] at e2
    have matrix_linear_eq_lem_662 := tensor_liouville_eq_lem_666 ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have matrix_linear_eq_lem_8308 := CoreArithmeticNs2740 (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using matrix_linear_eq_lem_662)
    exact Fin.addCases (fun i => congrFun matrix_linear_eq_lem_9940 i) fun i => (mul_eq_zero.1 (matrix_linear_eq_lem_8308 i)).resolve_right hp
  · change _ = IsMatrixCoeffMatrixEqZeroPred g (S' i)
    have abelianHeightsDef_526 : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (abelian_heights_ne_lem_18 a i) _
    rw [schemesCurvesDef_832 w hw, abelianHeightsDef_526, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem det_sum_exists_lem_6 (l : coreArithmeticDef_1042) {ι : Type} {B : ι → ArtinGaloisNs1088 (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, ConvexMeasureNs1540 𝔮 (B w)) : ∃ (ω : ℕ) (MatrixLinearNs718 : AbelianHeightsNs14 (g + r) ℂ) (Ξ : Fin ω → ArtinGaloisNs1088 (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (IsCoreArithmeticLePred110 : ArtinGaloisNs1088 (g + r)), IsCoreArithmeticLePred110.det ≠ 0 ∧ matrixDef_106 (B w) * IsCoreArithmeticLePred110 = matrix_linear_exists_lem MatrixLinearNs718 1 (∑ s, t s • Ξ s)) ∧
    ∀ h_step_hyp_27536 T, ArtinGaloisNs1668 h_step_hyp_27536 T → (∀ w ∈ O, B w ∈ submoduleAbsDef h_step_hyp_27536 T) → ω ≤ finrankDef_12 h_step_hyp_27536 T := by
  classical
  have ex : ∃ n, ∃ 𝔩, ArtinGaloisNs1668 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ submoduleAbsDef 𝔩 (B o)) ∧ finrankDef_12 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).matrix_linear_prop_lem_2132 l, fun w hw => (h o ho).artin_galois_iff_lem_678.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.val_fld_3120 g r 𝔩 _ n1
  refine ⟨_, matrixLinearDef_1116 (B o), Ξ, fun w hw => ?_, fun h_step_hyp_27536 T x y => ?_⟩
  · have := polynomial_rings_not_lem_24 w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, measurableDef_2⟩ := this
    obtain ⟨IsCoreArithmeticLePred110, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ch.rat t ht
    rw [measurableDef_2] at linear_recurrence_eq_lem_500
    exact ⟨t, IsCoreArithmeticLePred110, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
  · obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := (l.val_fld_546 g r h_step_hyp_27536 T x).2.1 _ (y o ho)
    rw [convexMeasureDef_106]; exact Nat.find_min' ex ⟨h_step_hyp_27536, x1, by rw [core_arithmetic_le_lem_5742]; exact y, core_arithmetic_le_lem_5916⟩

theorem matrix_linear_eq_lem_9930 {M : ℕ} (𝒥 : MatrixLinearNs166 g r M) (T Δ : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M) :
    derivDef_6 𝒥.η T Δ (inr (inl k)) = derivDef_6 (F.linear_recurrence_le_lem (co M) 𝒥.c₀) T Δ k := rfl
theorem matrix_linear_exists_lem_1120 {M : ℕ} (𝒥 : MatrixLinearNs166 g r M) (T : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M) : 𝒥.η T (inr (inl k)) = F.linear_recurrence_le_lem (co M) 𝒥.c₀ T k := rfl
theorem matrix_linear_eq_lem_2110 {G ω : ℕ} (MatrixLinearNs718 : AbelianHeightsNs14 G ℂ) (Ξ : Fin ω → ArtinGaloisNs1088 G) : ∃ IsAbelianHeightsLePred24 : PolynomialRingsPointsNs G ω → ℂ, ∀ ε i j,
    IsAbelianHeightsLePred24 (ε, none, (i, j)) = matrix_linear_exists_lem MatrixLinearNs718 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, IsAbelianHeightsLePred24 (ε, some s, (i, j)) = matrix_linear_exists_lem MatrixLinearNs718 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (matrix_linear_exists_lem MatrixLinearNs718 1 0) (fun s => matrix_linear_exists_lem MatrixLinearNs718 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem matrix_linear_exists_lem_1104 {M ω : ℕ} (𝒥 : MatrixLinearNs166 g r M) (IsAbelianHeightsLePred24 : PolynomialRingsPointsNs (g + r) ω → ℂ) {f : (tensorLiouvilleDef_74 g r M → ℂ) → ℂ} (h : MatrixLinearNs1980 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.linear_recurrence_le_lem (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) IsAbelianHeightsLePred24) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, h_step_hyp_13986, coreArithmeticDef_482⟩ := MatrixLinearNs1980.ev o (e := fun (x : polynomialRingsDef_280 𝒥 ⊕ PolynomialRingsPointsNs (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => MatrixLinearNs1980.polynomialRingsDef_42 _
  refine ⟨Q, h_step_hyp_13986, fun T => ?_⟩
  rw [e, ← coreArithmeticDef_482]
  simp only [Sum.elim_inl, matrix_linear_exists_lem_1120]
theorem convex_measure_eq_lem_128 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (SchemesCurvesStruct118 : IsAnalyticMatrixDerivExistsPred) : IsMvpolyPolyAnalyticEventuallyPred := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 polynomial_rings_iff_lem_290 u S S1 CoreArithmeticNs2740 p hp
  obtain ⟨β, ρ, hρ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := SchemesCurvesStruct118 g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.mvpolyPolyIdealDef_142 p = z at β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 ⊢
  obtain ⟨B, hB⟩ := matrix_linear_prop_of_analytic_matrix_lem l D hu S1 CoreArithmeticNs2740 hρ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have core_arithmetic_mem_lem_248 := fun w hw => (hB w hw).1
  have coreArithmeticDef_2210 := fun w hw => (hB w hw).2.1
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, h_measurable_hyp_16, m0⟩ := polynomial_rings_iff_lem_290 _ (coreArithmeticDef_2210 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[absDef_574 g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(core_arithmetic_mem_lem_248 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (coreArithmeticDef_2210 s hs).1.1⟩
  obtain ⟨ρ', h_le_hyp_10960, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have h_ne_zero_hyp_1868 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) h_le_hyp_10960
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, h_ne_zero_hyp_1868⟩
  have matrix_linear_eq_lem_13958 := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => matrix_has_deriv_deriv_eq_lem b.hB1 𝒥 (core_arithmetic_mem_lem_248 w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, MatrixLinearNs718, Ξ, ch, polynomial_rings_le_lem_1608⟩ := det_sum_exists_lem_6 l (B := fun s => Matrix.of (B s)) h_ne_zero_hyp_1868 fun w hw => (coreArithmeticDef_2210 w (hb hw).2).1
  obtain ⟨IsAbelianHeightsLePred24, hc⟩ := matrix_linear_eq_lem_2110 MatrixLinearNs718 Ξ
  have := 𝒥.card_le_of_mvpoly_poly_lem_20.1
  obtain ⟨w, hw, gen⟩ := k.val_fld_6564 _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) IsAbelianHeightsLePred24) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((mvpoly_poly_abs_eq_lem_74 _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact mvpoly_poly_eq_lem_680 (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (matrix_linear_eq_lem_13958 s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, IsCoreArithmeticLePred110, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320⟩ := ch w hw
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, sqrtNormIntegralDef⟩ := matrix_linear_eq_zero_lem_178 b.hB1 (b.val_fld_5832 g r M c 𝒯 hg) matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  have IsMatrixSumEqPred2 := matrix_deriv_prop_of_diff_lem (core_arithmetic_mem_lem_248 w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := matrix_linear_eq_of_lin_indep_lem.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (sqrtNormIntegralDef _ (IsMatrixSumEqPred2 a) ((matrix_linear_eq_lem_13622 _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have artin_galois_le_lem_818 := fun 𝒳 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => l.val_fld_6568 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (core_arithmetic_mem_lem_248 s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 core_arithmetic_le_lem_5742 (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) core_arithmetic_le_lem_5916⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, MatrixLinearNs1980 𝒥.k₀ f → f (F.linear_recurrence_le_lem (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.linear_recurrence_le_lem (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, h_step_hyp_13986, coreArithmeticDef_482⟩ := matrix_linear_exists_lem_1104 𝒥 IsAbelianHeightsLePred24 hf
    rw [coreArithmeticDef_482] at h0 ⊢
    exact gen _ ⟨Q, h_step_hyp_13986, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := artin_galois_le_lem_818 ((fun γ : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction γ.1 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (artin_galois_eq_lem_4852 g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (polynomial_rings_exists_lem_456 G l D.symm (tensor_liouville_eq_lem_816 l hγ) matrix_linear_le_lem_2040).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, core_arithmetic_le_lem_5742⟩ := ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.AlgebraicNumbers inferInstance _ matrix_linear_le_lem_2040).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgebraicNumbers).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.card_le_of_mvpoly_poly_lem_20.2 (h2 m), fun _ => rfl⟩ (by
              rw [convex_measure_prop_of_zmod_lem_308, artin_galois_eq_zero_of_mvpoly_poly_lem_26 h1]; exact mul_eq_zero_of_right _ h0)
            rw [convex_measure_prop_of_zmod_lem_308, artin_galois_eq_zero_of_mvpoly_poly_lem_26 h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, core_arithmetic_le_lem_5742.symm⟩
    exact fun s hs => (polynomial_rings_exists_lem_456 G l D.symm (tensor_liouville_eq_lem_816 l hγ) matrix_linear_le_lem_2040).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, matrix_linear_le_lem_1238⟩ : ∃ x : ContainsSpecialLinear 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) IsAbelianHeightsLePred24 k) ∧
      (∀ j k, x (inr (inl (j, k))) = derivDef_6 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) IsAbelianHeightsLePred24)
      (Sum.elim (fun e => derivDef_6 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, matrix_linear_prop_of_mvpoly_poly_lem_16 x ε i j = (matrixDef_106 (Matrix.of (B w)) * IsCoreArithmeticLePred110) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [linear_recurrence_eq_lem_320, card_abs_sum_mem_lem]
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : matrix_linear_prop_of_mvpoly_poly_lem_16 x true = IsCoreArithmeticLePred110 := by ext i j; exact (el _ i j).trans (matrix_linear_eq_lem_7772 _ _ i j).2
  have e2 : matrix_linear_prop_of_mvpoly_poly_lem_16 x false = Matrix.of (B w) * IsCoreArithmeticLePred110 := by ext i j; exact (el _ i j).trans (matrix_linear_eq_lem_7772 _ _ i j).1
  refine ⟨𝒥, h_measurable_hyp_16, ω, polynomial_rings_le_lem_1608 𝔮 p (hp.matrix_linear_prop_lem_2132 l) fun s hs => hp.artin_galois_iff_lem_678.2 (coreArithmeticDef_2210 s (hb hs).2).1, Matrix.of (B w), x,
    (coreArithmeticDef_2210 w (hb hw).2).1, (hb hw).1, (coreArithmeticDef_2210 w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, IsMatrixSumEqPred2 _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := has_deriv_eq_of_mvpoly_poly_lem_6 (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) IsAbelianHeightsLePred24)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (matrix_linear_eq_lem_13958 w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, matrix_linear_eq_lem_9930, (hB w (hb hw).2).2.2.2 i, matrix_linear_eq_lem_10318 l b.hB1 matrix_linear_le_lem_2040 _ (D.symm _ (S1 i)), Sum.elim_inl, matrix_linear_exists_lem_1120]
  · simp only [matrix_linear_le_lem_1238, v2, matrix_linear_eq_lem_9930, l1]; exact hl j j'
  · obtain ⟨X, core_arithmetic_le_lem_1694, y2⟩ := artin_galois_le_lem_818 𝒳 x1 core_arithmetic_le_lem_5742 fun s hs => core_arithmetic_le_lem_5916 _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, core_arithmetic_le_lem_1694, y2 ⟨w, hw, rfl⟩, fun h_step_hyp_27536 h_val_hyp_172 IsWittSubspaceLtPred50 => ?_⟩
    obtain ⟨h_eventually_hyp_96, h_eq_hyp_5448, -⟩ := (l.val_fld_546 g r h_step_hyp_27536 _ h_val_hyp_172).2.2.2.1 _ ((((l.val_fld_3830 g r).2.2 _ matrix_linear_le_lem_2040).2.2.2.2.2 𝔲 D.symm).1.matrix_linear_prop_lem_2132 l)
    exact polynomial_rings_le_lem_1608 _ _ h_eventually_hyp_96 fun s hs => by rw [h_eq_hyp_5448]; exact ⟨IsWittSubspaceLtPred50 (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end OptimalSubvarieties
