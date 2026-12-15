import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F

namespace TensorLiouvilleNs4

noncomputable section

open Filter Topology
open scoped ContDiff

theorem tensor_liouville_eq_lem_796 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold ConvexMeasureNs1122.arg ConvexMeasureNs1122.nu_2 complexAnalyticDef_42
  have h_step_hyp_46074 : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (h_step_hyp_46074 i)

theorem diff_eq_lem_80 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (tensor_liouville_eq_lem_796 π m y).differentiableAt

def IsMvpolyPolyMvpolyLePred2 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem has_deriv_sum_eq_lem_2 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.nu_2 m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.nu_2 m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have matrixLinearDef_1242 : ∀ u : ℂ, π.nu_2 m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [ConvexMeasureNs1122.nu_2, complexAnalyticDef_42, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall matrixLinearDef_1242)
    simp [ConvexMeasureNs1122.nu_2, complexAnalyticDef_42]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem deriv_eq_of_diff_lem_84 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = IsMvpolyPolyMvpolyLePred2 π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (diff_eq_lem_80 π m y)
  have h_step_hyp_45128 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_hyp_45128 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (has_deriv_sum_eq_lem_2 π m y v) (by simp)
  exact h1.unique h2

theorem deriv_eq_lem_248 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    IsMvpolyPolyMvpolyLePred2 π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold IsMvpolyPolyMvpolyLePred2
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem tensor_liouville_prop_lem_18 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (IsMvpolyPolyMvpolyLePred2 π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem tensor_liouville_mem_of_tendsto_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (hB : Base T S) (hA : ConvexMeasureNs1540 T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    ArtinGaloisNs2186 S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, h_step_hyp_15360⟩ := hB
  have val_fld_5822 : Tendsto (fun m => T m ^ (-η)) PolynomialRingsNs2228 (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have val_fld_6406 : Tendsto (fun m => T m ^ (-(1 : ℝ))) PolynomialRingsNs2228 (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [h_step_hyp_15360, hA 1, π.tendsto_eventually_lem_16 (Metric.ball_mem_nhds 0 hε), val_fld_5822 (Iio_mem_nhds hε),
    val_fld_6406 (Iio_mem_nhds hε)] with m hm1 matrix_linear_eq_zero_lem_508 prop_fld_212 h_le_hyp_3382 h_dvd_hyp_100 x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using prop_fld_212
  have h4 : T m ^ (-η) < ε := h_le_hyp_3382
  have h5 : T m ^ (-(1 : ℝ)) < ε := h_dvd_hyp_100
  apply hball
  rw [mem_ball_zero_iff]
  simp only [ConvexMeasureNs1122.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((matrix_linear_eq_zero_lem_508 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem deriv_eq_zero_of_diff_lem_4 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h_lin_indep_not_hyp : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (IsCoreArithmeticLtPred56 j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (coreArithmeticDef_1900 N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (coreArithmeticDef_1900 N k)) with core_arithmetic_eq_lem_15176
  have h_step_hyp_45128 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_hyp_45128 (by simp)
  have h_eq_hyp_322 : ∀ u : ℂ, IsCoreArithmeticLtPred56 j (A (w + u • v).2.2) = IsCoreArithmeticLtPred56 j (A w.2.2) := by
    intro u
    funext i
    simp only [IsCoreArithmeticLtPred56, core_arithmetic_eq_lem_15176, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, coreArithmeticDef_1900, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using h_step_hyp_45128.continuousAt.tendsto
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually h_lin_indep_not_hyp] with u hu
    rw [hu, h_eq_hyp_322 u, h_lin_indep_not_hyp.self_of_nhds]
    simp [core_arithmetic_eq_lem_15176]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12
  exact h1.unique h2

theorem deriv_prod_eq_of_diff_lem {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (h_lin_indep_not_hyp : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (IsCoreArithmeticLtPred56 (j : ℕ) (A w'.2.2)))) :
    complexAnalyticDef_28 π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (coreArithmeticDef_1900 N j)) := by
  have h_step_hyp_1538 : ∀ j k : Fin s, fderiv ℂ (complexAnalyticDef_64 π P m j) x (complexAnalyticDef_16 A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (coreArithmeticDef_1900 N k)) := by
    intro j k
    rw [show complexAnalyticDef_64 π P m j = fun y => P j (π.arg m y) from rfl, deriv_eq_of_diff_lem_84 π m (P j) x _ (hd j)]
    exact deriv_eq_lem_248 π (P j) _ _
  unfold complexAnalyticDef_28
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, h_step_hyp_1538]
  · intro j k hkj
    simp only [Matrix.of_apply, h_step_hyp_1538]
    exact deriv_eq_zero_of_diff_lem_4 A j k (by simpa using hkj) (P j) _ (h_lin_indep_not_hyp j) (hd j)

def tensorLiouvilleDef_42 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (ComplexAnalyticStruct22 N s ℓ → ℂ) where
  toFun := complexAnalyticDef_74 A s
  map_add' z z' := by funext i; cases i <;> simp [complexAnalyticDef_74]
  map_smul' c z := by funext i; cases i <;> simp [complexAnalyticDef_74]

theorem tensor_liouville_eq_lem_866 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    tensorLiouvilleDef_42 A s z = complexAnalyticDef_74 A s z := rfl

theorem tensor_liouville_eq_lem_702 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    complexAnalyticDef_74 A s (z - z') = complexAnalyticDef_74 A s z - complexAnalyticDef_74 A s z' :=
  map_sub (tensorLiouvilleDef_42 A s) z z'

theorem tensor_liouville_eq_lem_514 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : ComplexAnalyticStruct22 N s ℓ) :
    complexAnalyticDef_74 A s (complexAnalyticDef_126 A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [complexAnalyticDef_74, complexAnalyticDef_126, Sum.elim_inl, LinearEquiv.apply_symm_apply, coreArithmeticDef_1900, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [complexAnalyticDef_74, complexAnalyticDef_126]
  | inr l =>
    cases i' with
    | inl k' => simp [complexAnalyticDef_74, complexAnalyticDef_126]
    | inr l' => simp [complexAnalyticDef_74, complexAnalyticDef_126, coreArithmeticDef_1900, Pi.single_apply, Fin.ext_iff]

theorem sum_eq_lem_1494 {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : complexAnalyticDef_74 A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • complexAnalyticDef_16 (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [complexAnalyticDef_74, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, complexAnalyticDef_16, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, coreArithmeticDef_1900, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, complexAnalyticDef_16, Prod.snd_sum]

theorem matrix_det_eq_of_sum_lem_26 {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (core_arithmetic_eq_lem_15176 : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [core_arithmetic_eq_lem_15176, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have h_step_hyp_8892 : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, h_step_hyp_8892]

theorem deriv_inj_eventually_lem_2 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (IsConvexMeasureExistsPred82 : ∀ j, P j (π.arg m x) = 0)
    (matrix_eq_zero_lem_168 : complexAnalyticDef_28 π A P m x ≠ 0) :
    ∃ Ψ : (ComplexAnalyticStruct22 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ PolynomialRingsNs988 π P m ∧ complexAnalyticDef_74 A s (Ψ y) = complexAnalyticDef_74 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : ComplexAnalyticStruct22 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * complexAnalyticDef_28 π A P m (Ψ y) =
            complexAnalyticDef_144 π A P h m i (Ψ y) := by
  classical
  have h_eq_hyp_7576 : ∀ j, AnalyticAt ℂ (complexAnalyticDef_64 π P m j) x := fun j => (hP j).comp (tensor_liouville_eq_lem_796 π m x)
  let coreArithmeticDef_2754 : X N ℓ →L[ℂ] (ComplexAnalyticStruct22 N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (tensorLiouvilleDef_42 A s)
  have h_mem_hyp_2310 : ∀ z, coreArithmeticDef_2754 z = complexAnalyticDef_74 A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ) := fun z => (fun j => complexAnalyticDef_64 π P m j z, coreArithmeticDef_2754 z)
  have h_step_hyp_33128 : ∀ z, F z = (fun j => complexAnalyticDef_64 π P m j z, complexAnalyticDef_74 A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi h_eq_hyp_7576).prod (coreArithmeticDef_2754.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (complexAnalyticDef_64 π P m j) x).prod coreArithmeticDef_2754
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (h_eq_hyp_7576 j).differentiableAt.hasFDerivAt).prodMk coreArithmeticDef_2754.hasFDerivAt
  have h_abs_le_hyp_108 : ∀ v : X N ℓ, complexAnalyticDef_74 A s v = 0 → (∀ j, fderiv ℂ (complexAnalyticDef_64 π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := sum_eq_lem_1494 hs A v hb
    have h_cont_hyp_126 : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (complexAnalyticDef_64 π P m j) x (complexAnalyticDef_16 A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero matrix_eq_zero_lem_168 h_cont_hyp_126
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v core_arithmetic_eq_lem_15176
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at core_arithmetic_eq_lem_15176
    exact h_abs_le_hyp_108 v core_arithmetic_eq_lem_15176.2 fun j => congrFun core_arithmetic_eq_lem_15176.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have h_eq_hyp_8116 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (ComplexAnalyticStruct22 N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse h_eq_hyp_8116 hn
  have h_le_hyp_4510 : AnalyticAt ℂ G (F x) := (hFc.to_localInverse h_eq_hyp_8116 hn).analyticAt
  have h_ne_zero_hyp_1812 : G (F x) = x := hFc.localInverse_apply_image h_eq_hyp_8116 hn
  have h_mem_hyp_3442 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' h_eq_hyp_8116 hn).eventually_right_inverse
  let Ψ : (ComplexAnalyticStruct22 N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have h_ne_zero_hyp_1302 : F x = ((0 : Fin s → ℂ), complexAnalyticDef_74 A s x) := by
    rw [h_step_hyp_33128]
    congr 1
    funext j
    exact IsConvexMeasureExistsPred82 j
  have h_mem_hyp_2010 : Tendsto (fun y : ComplexAnalyticStruct22 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : ComplexAnalyticStruct22 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have h_step_hyp_48078 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : ComplexAnalyticStruct22 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq h_le_hyp_4510 hc (by simp)
  have h_eq_hyp_3550 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : ComplexAnalyticStruct22 N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact h_ne_zero_hyp_1812
  have h_eventually_hyp_40 : ∀ᶠ y in 𝓝 (0 : ComplexAnalyticStruct22 N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), complexAnalyticDef_74 A s x + y) := by
    filter_upwards [h_mem_hyp_2010.eventually h_mem_hyp_3442] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, h_ne_zero_hyp_1302]
    simp
  have h_mem_hyp_488 : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (complexAnalyticDef_64 π P m j) z :=
    eventually_all.2 fun j => (h_eq_hyp_7576 j).eventually_analyticAt
  have h_tendsto_hyp_132 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := h_step_hyp_48078.continuousAt.tendsto
    rwa [h_eq_hyp_3550] at this
  have diff_deriv_eq_lem_12 : ∀ᶠ y in 𝓝 (0 : ComplexAnalyticStruct22 N s ℓ → ℂ), ∀ v, complexAnalyticDef_74 A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (complexAnalyticDef_64 π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [h_eventually_hyp_40.eventually_nhds, h_step_hyp_48078.eventually_analyticAt, h_tendsto_hyp_132.eventually h_mem_hyp_488]
      with y hy hya polynomial_rings_eq_lem_5492 v
    have h_step_hyp_37684 := hya.differentiableAt
    constructor
    · have h1 : (fun y' => coreArithmeticDef_2754 (Ψ y')) =ᶠ[𝓝 y] fun y' => complexAnalyticDef_74 A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [h_step_hyp_33128] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => coreArithmeticDef_2754 (Ψ y')) (coreArithmeticDef_2754.comp (fderiv ℂ Ψ y)) y :=
        coreArithmeticDef_2754.hasFDerivAt.comp y h_step_hyp_37684.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [h_mem_hyp_2310] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => complexAnalyticDef_64 π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [h_step_hyp_33128] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => complexAnalyticDef_64 π P m j (Ψ y'))
          ((fderiv ℂ (complexAnalyticDef_64 π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (polynomial_rings_eq_lem_5492 j).differentiableAt.hasFDerivAt.comp y h_step_hyp_37684.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, h_step_hyp_48078, h_eq_hyp_3550, ?_, ?_, ?_⟩
  · intro v v' h_eq_hyp_9068
    have h1 := (diff_deriv_eq_lem_12.self_of_nhds v).1
    have h2 := (diff_deriv_eq_lem_12.self_of_nhds v').1
    rw [← h1, ← h2, h_eq_hyp_9068]
  · filter_upwards [h_eventually_hyp_40] with y hy
    rw [h_step_hyp_33128] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [diff_deriv_eq_lem_12, h_step_hyp_48078.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := sum_eq_lem_1494 hs A (fderiv ℂ Ψ y (Pi.single i 1) - complexAnalyticDef_126 A s i)
      (by rw [tensor_liouville_eq_lem_702, hb, tensor_liouville_eq_lem_514, sub_self])
    rw [hL]
    exact (matrix_det_eq_of_sum_lem_26 h (fun j => (fderiv ℂ (complexAnalyticDef_64 π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => complexAnalyticDef_16 A k) (complexAnalyticDef_126 A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end TensorLiouvilleNs4

open Filter Topology

theorem tensor_liouville_eq_lem_658 : IsTendstoDerivInjEventuallyPred := by
  intro N ℓ s T hT S π A P hB h_eq_hyp_5880
  obtain ⟨hs, h_step_hyp_14174, hP⟩ := h_eq_hyp_5880
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (IsCoreArithmeticLtPred56 (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have h_mem_hyp_1824 := TensorLiouvilleNs4.tensor_liouville_mem_of_tendsto_lem T hT S π hB h_step_hyp_14174 hU
  have val_fld_1524 : ArtinGaloisNs2186 S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (coreArithmeticDef_1900 N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [h_mem_hyp_1824, val_fld_1524] with m hm1 matrix_linear_eq_zero_lem_508 x hx
  have h_step_hyp_58940 := hm1 x hx
  have matrix_eq_zero_lem_168 : complexAnalyticDef_28 π A P m x ≠ 0 := by
    rw [TensorLiouvilleNs4.deriv_prod_eq_of_diff_lem π A P m x (fun j => (h_step_hyp_58940 j).1.differentiableAt) (fun j => (h_step_hyp_58940 j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (matrix_linear_eq_zero_lem_508 x hx j).2
  exact ⟨matrix_eq_zero_lem_168, TensorLiouvilleNs4.deriv_inj_eventually_lem_2 π A P hs m x (fun j => (h_step_hyp_58940 j).1) (fun j => (matrix_linear_eq_zero_lem_508 x hx j).1) matrix_eq_zero_lem_168⟩

namespace TensorLiouvilleNs4

noncomputable section

def tendstoDef_12 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0)) :
    ConvexMeasureNs1122 ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  coprime_ne_zero_lem_8 := π.coprime_ne_zero_lem_8
  tendsto_eventually_lem_16 := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.tendsto_eventually_lem_16 q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def tensorLiouvilleDef_38 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : ComplexAnalyticStruct22 N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (complexAnalyticDef_126 A s i) fun k => complexAnalyticDef_16 A k

def tensorLiouvilleDef_60 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : ComplexAnalyticStruct22 N s ℓ) (IsCoreArithmeticExistsPred468 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + IsCoreArithmeticExistsPred468 b) fun j =>
      IsMvpolyPolyMvpolyLePred2 π (P j) (tensorLiouvilleDef_38 A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem det_eq_of_matrix_lem_162 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (polynomial_rings_lt_lem_158 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) polynomial_rings_lt_lem_158) :
    AnalyticAt ℂ (fun w => (M w).det) polynomial_rings_lt_lem_158 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem tensor_liouville_prop_lem_20 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : ComplexAnalyticStruct22 N s ℓ) (IsCoreArithmeticExistsPred468 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (tensorLiouvilleDef_60 π A P i IsCoreArithmeticExistsPred468) 0 := by
  classical
  have h_step_hyp_27034 : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold tensorLiouvilleDef_60
  refine det_eq_of_matrix_lem_162 _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (tensor_liouville_prop_lem_18 π (P j) (tensorLiouvilleDef_38 A i b) (hP j)) h_step_hyp_27034 rfl

theorem tendsto_exists_of_norm_lem {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ IsCoreArithmeticExistsPred468, Tendsto ρ PolynomialRingsNs2228 (𝓝 IsCoreArithmeticExistsPred468) := by
  obtain ⟨IsCoreArithmeticExistsPred468, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨IsCoreArithmeticExistsPred468, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end TensorLiouvilleNs4

theorem tensor_liouville_eq_lem_226 : IsTendstoEqPred := by
  intro N ℓ s T hT S π A P hB h_eq_hyp_5880 h i
  classical
  obtain ⟨hs, h_step_hyp_14174, hP⟩ := h_eq_hyp_5880
  obtain ⟨γ, h_le_hyp_8336, ρ, hρ, h_step_hyp_53074⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (TensorLiouvilleNs4.tensorLiouvilleDef_38 A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (TensorLiouvilleNs4.tensorLiouvilleDef_38 A i b)
    have coeff_ne_zero_of_val_lem : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), coeff_ne_zero_of_val_lem,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (coeff_ne_zero_of_val_lem m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨IsCoreArithmeticExistsPred468, h_eq_hyp_5982⟩ := TensorLiouvilleNs4.tendsto_exists_of_norm_lem ρ h_step_hyp_53074
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - IsCoreArithmeticExistsPred468 (finSuccEquiv s q)
  have hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 h_eq_hyp_5982 (finSuccEquiv s q)).sub_const (IsCoreArithmeticExistsPred468 (finSuccEquiv s q))
    simpa using this
  let h_eq_hyp_3556 := TensorLiouvilleNs4.tendstoDef_12 π (s + 1) μ hμ
  refine ⟨h_eq_hyp_3556, TensorLiouvilleNs4.tensorLiouvilleDef_60 π A P i IsCoreArithmeticExistsPred468, h_step_hyp_14174,
    TensorLiouvilleNs4.tensor_liouville_prop_lem_20 π A P i IsCoreArithmeticExistsPred468 (fun j => (hP j).1), γ, h_le_hyp_8336, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [TensorLiouvilleNs4.tensor_liouville_mem_of_tendsto_lem T hT S π hB h_step_hyp_14174 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (TensorLiouvilleNs4.tensor_liouville_eq_lem_796 π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let h_matrix_hyp_48 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => TensorLiouvilleNs4.IsMvpolyPolyMvpolyLePred2 π (P j) (TensorLiouvilleNs4.tensorLiouvilleDef_38 A i b) (π.arg m y)
  have hΦ : TensorLiouvilleNs4.tensorLiouvilleDef_60 π A P i IsCoreArithmeticExistsPred468 (h_eq_hyp_3556.arg m y) = h_matrix_hyp_48.det := by
    rw [show h_eq_hyp_3556.arg m y = (Fin.append (π.lam m) (μ m), π.nu_2 m y.2, y.1) from rfl]
    unfold TensorLiouvilleNs4.tensorLiouvilleDef_60
    congr 1
    ext a b
    cases a with
    | none => simp [h_matrix_hyp_48, μ]
    | some j => simp [h_matrix_hyp_48, ConvexMeasureNs1122.arg]
  have hD : complexAnalyticDef_144 π A P (h m) m i y = (h_matrix_hyp_48.updateRow none (γ m • h_matrix_hyp_48 none)).det := by
    unfold complexAnalyticDef_144
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, h_matrix_hyp_48]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, h_matrix_hyp_48]
      exact TensorLiouvilleNs4.deriv_eq_of_diff_lem_84 π m (P j) y (TensorLiouvilleNs4.tensorLiouvilleDef_38 A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end TensorLiouvilleNs66.F
