import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F

namespace AuxNs115

noncomputable section

open Filter Topology
open scoped ContDiff

theorem complex_analytic_lem_123 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold aux_sym_5591.arg aux_sym_5591.aux_sym_344 aux_sym_2758
  have h_step_40667 : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (h_step_40667 i)

theorem complex_deriv_lem_145 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (complex_analytic_lem_123 π m y).differentiableAt

def aux_sym_6817 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem complex_deriv_lem_50 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.aux_sym_344 m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.aux_sym_344 m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have aux_sym_8385 : ∀ u : ℂ, π.aux_sym_344 m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [aux_sym_5591.aux_sym_344, aux_sym_2758, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall aux_sym_8385)
    simp [aux_sym_5591.aux_sym_344, aux_sym_2758]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem complex_deriv_eq_lem_57 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = aux_sym_6817 π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (complex_deriv_lem_145 π m y)
  have h_step_39849 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_39849 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (complex_deriv_lem_50 π m y v) (by simp)
  exact h1.unique h2

theorem complex_deriv_eq_lem_17 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    aux_sym_6817 π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold aux_sym_6817
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem complex_analytic_lem_12 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (aux_sym_6817 π Q v) 0 := by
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

theorem mem_of_tendsto_nhds_lem_3 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (hB : Base T S) (hA : aux_sym_7570 T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    aux_sym_7508 S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, h_step_13568⟩ := hB
  have aux_sym_9572 : Tendsto (fun m => T m ^ (-η)) aux_sym_10496 (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have aux_sym_10464 : Tendsto (fun m => T m ^ (-(1 : ℝ))) aux_sym_10496 (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [h_step_13568, hA 1, π.aux_sym_4491 (Metric.ball_mem_nhds 0 hε), aux_sym_9572 (Iio_mem_nhds hε),
    aux_sym_10464 (Iio_mem_nhds hε)] with m hm1 aux_sym_3668 aux_sym_1236 h_step_12318 h_step_21979 x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using aux_sym_1236
  have h4 : T m ^ (-η) < ε := h_step_12318
  have h5 : T m ^ (-(1 : ℝ)) < ε := h_step_21979
  apply hball
  rw [mem_ball_zero_iff]
  simp only [aux_sym_5591.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((aux_sym_3668 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem complex_deriv_eq_zero_of_linear_map_lem {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h_step_32633 : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (aux_sym_6659 j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (aux_sym_7117 N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (aux_sym_7117 N k)) with aux_sym_6589
  have h_step_39849 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_39849 (by simp)
  have h_step_2030 : ∀ u : ℂ, aux_sym_6659 j (A (w + u • v).2.2) = aux_sym_6659 j (A w.2.2) := by
    intro u
    funext i
    simp only [aux_sym_6659, aux_sym_6589, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, aux_sym_7117, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using h_step_39849.continuousAt.tendsto
  have aux_sym_398 : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually h_step_32633] with u hu
    rw [hu, h_step_2030 u, h_step_32633.self_of_nhds]
    simp [aux_sym_6589]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq aux_sym_398
  exact h1.unique h2

theorem complex_deriv_eq_of_linear_map_lem {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (h_step_32633 : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (aux_sym_6659 (j : ℕ) (A w'.2.2)))) :
    aux_sym_1891 π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (aux_sym_7117 N j)) := by
  have h_step_1308 : ∀ j k : Fin s, fderiv ℂ (aux_sym_4627 π P m j) x (linearMapComplexDef_3 A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (aux_sym_7117 N k)) := by
    intro j k
    rw [show aux_sym_4627 π P m j = fun y => P j (π.arg m y) from rfl, complex_deriv_eq_lem_57 π m (P j) x _ (hd j)]
    exact complex_deriv_eq_lem_17 π (P j) _ _
  unfold aux_sym_1891
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, h_step_1308]
  · intro j k hkj
    simp only [Matrix.of_apply, h_step_1308]
    exact complex_deriv_eq_zero_of_linear_map_lem A j k (by simpa using hkj) (P j) _ (h_step_32633 j) (hd j)

def linearMapComplexDef_6 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (aux_sym_10561 N s ℓ → ℂ) where
  toFun := linearMapComplexDef_24 A s
  map_add' z z' := by funext i; cases i <;> simp [linearMapComplexDef_24]
  map_smul' c z := by funext i; cases i <;> simp [linearMapComplexDef_24]

theorem eq_of_linear_map_complex_lem_22 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    linearMapComplexDef_6 A s z = linearMapComplexDef_24 A s z := rfl

theorem eq_of_linear_map_complex_lem_18 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    linearMapComplexDef_24 A s (z - z') = linearMapComplexDef_24 A s z - linearMapComplexDef_24 A s z' :=
  map_sub (linearMapComplexDef_6 A s) z z'

theorem eq_of_linear_map_complex_lem_14 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : aux_sym_10561 N s ℓ) :
    linearMapComplexDef_24 A s (linearMapComplexDef_45 A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [linearMapComplexDef_24, linearMapComplexDef_45, Sum.elim_inl, LinearEquiv.apply_symm_apply, aux_sym_7117, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [linearMapComplexDef_24, linearMapComplexDef_45]
  | inr l =>
    cases i' with
    | inl k' => simp [linearMapComplexDef_24, linearMapComplexDef_45]
    | inr l' => simp [linearMapComplexDef_24, linearMapComplexDef_45, aux_sym_7117, Pi.single_apply, Fin.ext_iff]

theorem aux_decl_758 {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : linearMapComplexDef_24 A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • linearMapComplexDef_3 (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [linearMapComplexDef_24, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, linearMapComplexDef_3, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, aux_sym_7117, smul_eq_mul, mul_ite, mul_one, mul_zero]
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
  · simp [h2, linearMapComplexDef_3, Prod.snd_sum]

theorem matrix_det_of_linear_map_lem_2 {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (aux_sym_6589 : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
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
      simp [aux_sym_6589, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have h_step_7816 : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, h_step_7816]

theorem linear_map_complex_eq_lem_5 {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (aux_sym_5944 : ∀ j, P j (π.arg m x) = 0)
    (aux_sym_5952 : aux_sym_1891 π A P m x ≠ 0) :
    ∃ Ψ : (aux_sym_10561 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ aux_sym_4529 π P m ∧ linearMapComplexDef_24 A s (Ψ y) = linearMapComplexDef_24 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : aux_sym_10561 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * aux_sym_1891 π A P m (Ψ y) =
            matrixDetLinearMapDef_8 π A P h m i (Ψ y) := by
  classical
  have h_step_43411 : ∀ j, AnalyticAt ℂ (aux_sym_4627 π P m j) x := fun j => (hP j).comp (complex_analytic_lem_123 π m x)
  let aux_sym_10347 : X N ℓ →L[ℂ] (aux_sym_10561 N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (linearMapComplexDef_6 A s)
  have h_step_30018 : ∀ z, aux_sym_10347 z = linearMapComplexDef_24 A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ) := fun z => (fun j => aux_sym_4627 π P m j z, aux_sym_10347 z)
  have h_step_29193 : ∀ z, F z = (fun j => aux_sym_4627 π P m j z, linearMapComplexDef_24 A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi h_step_43411).prod (aux_sym_10347.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (aux_sym_4627 π P m j) x).prod aux_sym_10347
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (h_step_43411 j).differentiableAt.hasFDerivAt).prodMk aux_sym_10347.hasFDerivAt
  have h_step_19576 : ∀ v : X N ℓ, linearMapComplexDef_24 A s v = 0 → (∀ j, fderiv ℂ (aux_sym_4627 π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := aux_decl_758 hs A v hb
    have h_step_27897 : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (aux_sym_4627 π P m j) x (linearMapComplexDef_3 A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_5952 h_step_27897
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v aux_sym_6589
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at aux_sym_6589
    exact h_step_19576 v aux_sym_6589.2 fun j => congrFun aux_sym_6589.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have h_step_46593 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (aux_sym_10561 N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse h_step_46593 hn
  have h_step_16401 : AnalyticAt ℂ G (F x) := (hFc.to_localInverse h_step_46593 hn).analyticAt
  have h_step_48548 : G (F x) = x := hFc.localInverse_apply_image h_step_46593 hn
  have h_step_44704 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' h_step_46593 hn).eventually_right_inverse
  let Ψ : (aux_sym_10561 N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have h_step_36299 : F x = ((0 : Fin s → ℂ), linearMapComplexDef_24 A s x) := by
    rw [h_step_29193]
    congr 1
    funext j
    exact aux_sym_5944 j
  have h_step_25907 : Tendsto (fun y : aux_sym_10561 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : aux_sym_10561 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have h_step_42535 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : aux_sym_10561 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq h_step_16401 hc (by simp)
  have h_step_20187 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : aux_sym_10561 N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact h_step_48548
  have h_step_8568 : ∀ᶠ y in 𝓝 (0 : aux_sym_10561 N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), linearMapComplexDef_24 A s x + y) := by
    filter_upwards [h_step_25907.eventually h_step_44704] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, h_step_36299]
    simp
  have h_step_5792 : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (aux_sym_4627 π P m j) z :=
    eventually_all.2 fun j => (h_step_43411 j).eventually_analyticAt
  have h_step_51098 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := h_step_42535.continuousAt.tendsto
    rwa [h_step_20187] at this
  have aux_sym_2511 : ∀ᶠ y in 𝓝 (0 : aux_sym_10561 N s ℓ → ℂ), ∀ v, linearMapComplexDef_24 A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (aux_sym_4627 π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [h_step_8568.eventually_nhds, h_step_42535.eventually_analyticAt, h_step_51098.eventually h_step_5792]
      with y hy hya aux_sym_8175 v
    have h_step_33282 := hya.differentiableAt
    constructor
    · have h1 : (fun y' => aux_sym_10347 (Ψ y')) =ᶠ[𝓝 y] fun y' => linearMapComplexDef_24 A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [h_step_29193] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => aux_sym_10347 (Ψ y')) (aux_sym_10347.comp (fderiv ℂ Ψ y)) y :=
        aux_sym_10347.hasFDerivAt.comp y h_step_33282.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [h_step_30018] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => aux_sym_4627 π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [h_step_29193] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => aux_sym_4627 π P m j (Ψ y'))
          ((fderiv ℂ (aux_sym_4627 π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (aux_sym_8175 j).differentiableAt.hasFDerivAt.comp y h_step_33282.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, h_step_42535, h_step_20187, ?_, ?_, ?_⟩
  · intro v v' h_step_51869
    have h1 := (aux_sym_2511.self_of_nhds v).1
    have h2 := (aux_sym_2511.self_of_nhds v').1
    rw [← h1, ← h2, h_step_51869]
  · filter_upwards [h_step_8568] with y hy
    rw [h_step_29193] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [aux_sym_2511, h_step_42535.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := aux_decl_758 hs A (fderiv ℂ Ψ y (Pi.single i 1) - linearMapComplexDef_45 A s i)
      (by rw [eq_of_linear_map_complex_lem_18, hb, eq_of_linear_map_complex_lem_14, sub_self])
    rw [hL]
    exact (matrix_det_of_linear_map_lem_2 h (fun j => (fderiv ℂ (aux_sym_4627 π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => linearMapComplexDef_3 A k) (linearMapComplexDef_45 A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end AuxNs115

open Filter Topology

theorem aux_lem_22410 : linearMapComplexAnalyticDef_8 := by
  intro N ℓ s T hT S π A P hB h_step_33833
  obtain ⟨hs, h_step_12497, hP⟩ := h_step_33833
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (aux_sym_6659 (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have h_step_23016 := AuxNs115.mem_of_tendsto_nhds_lem_3 T hT S π hB h_step_12497 hU
  have aux_sym_2708 : aux_sym_7508 S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (aux_sym_7117 N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [h_step_23016, aux_sym_2708] with m hm1 aux_sym_3668 x hx
  have h_step_52168 := hm1 x hx
  have aux_sym_5952 : aux_sym_1891 π A P m x ≠ 0 := by
    rw [AuxNs115.complex_deriv_eq_of_linear_map_lem π A P m x (fun j => (h_step_52168 j).1.differentiableAt) (fun j => (h_step_52168 j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (aux_sym_3668 x hx j).2
  exact ⟨aux_sym_5952, AuxNs115.linear_map_complex_eq_lem_5 π A P hs m x (fun j => (h_step_52168 j).1) (fun j => (aux_sym_3668 x hx j).1) aux_sym_5952⟩

namespace AuxNs115

noncomputable section

def complexTendstoNhdsDef_4 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ aux_sym_10496 (𝓝 0)) :
    aux_sym_5591 ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  aux_sym_5045 := π.aux_sym_5045
  aux_sym_4491 := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.aux_sym_4491 q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def linearMapComplexOptionDef {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : aux_sym_10561 N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (linearMapComplexDef_45 A s i) fun k => linearMapComplexDef_3 A k

def matrixDetLinearMapDef {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : aux_sym_10561 N s ℓ) (aux_sym_9724 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + aux_sym_9724 b) fun j =>
      aux_sym_6817 π (P j) (linearMapComplexOptionDef A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem det_complex_of_matrix_lem_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (aux_sym_6643 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) aux_sym_6643) :
    AnalyticAt ℂ (fun w => (M w).det) aux_sym_6643 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem complex_analytic_of_linear_map_lem {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : aux_sym_10561 N s ℓ) (aux_sym_9724 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (matrixDetLinearMapDef π A P i aux_sym_9724) 0 := by
  classical
  have h_step_23906 : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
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
  unfold matrixDetLinearMapDef
  refine det_complex_of_matrix_lem_12 _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (complex_analytic_lem_12 π (P j) (linearMapComplexOptionDef A i b) (hP j)) h_step_23906 rfl

theorem tendsto_nhds_exists_of_complex_lem {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ aux_sym_9724, Tendsto ρ aux_sym_10496 (𝓝 aux_sym_9724) := by
  obtain ⟨aux_sym_9724, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨aux_sym_9724, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end AuxNs115

theorem aux_lem_7768 : linearMapComplexTendstoDef := by
  intro N ℓ s T hT S π A P hB h_step_33833 h i
  classical
  obtain ⟨hs, h_step_12497, hP⟩ := h_step_33833
  obtain ⟨γ, h_step_29846, ρ, hρ, h_step_46986⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (AuxNs115.linearMapComplexOptionDef A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (AuxNs115.linearMapComplexOptionDef A i b)
    have aux_sym_8036 : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), aux_sym_8036,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (aux_sym_8036 m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨aux_sym_9724, h_step_34418⟩ := AuxNs115.tendsto_nhds_exists_of_complex_lem ρ h_step_46986
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - aux_sym_9724 (finSuccEquiv s q)
  have hμ : Tendsto μ aux_sym_10496 (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 h_step_34418 (finSuccEquiv s q)).sub_const (aux_sym_9724 (finSuccEquiv s q))
    simpa using this
  let h_step_20213 := AuxNs115.complexTendstoNhdsDef_4 π (s + 1) μ hμ
  refine ⟨h_step_20213, AuxNs115.matrixDetLinearMapDef π A P i aux_sym_9724, h_step_12497,
    AuxNs115.complex_analytic_of_linear_map_lem π A P i aux_sym_9724 (fun j => (hP j).1), γ, h_step_29846, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [AuxNs115.mem_of_tendsto_nhds_lem_3 T hT S π hB h_step_12497 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (AuxNs115.complex_analytic_lem_123 π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let h_step_35429 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => AuxNs115.aux_sym_6817 π (P j) (AuxNs115.linearMapComplexOptionDef A i b) (π.arg m y)
  have hΦ : AuxNs115.matrixDetLinearMapDef π A P i aux_sym_9724 (h_step_20213.arg m y) = h_step_35429.det := by
    rw [show h_step_20213.arg m y = (Fin.append (π.lam m) (μ m), π.aux_sym_344 m y.2, y.1) from rfl]
    unfold AuxNs115.matrixDetLinearMapDef
    congr 1
    ext a b
    cases a with
    | none => simp [h_step_35429, μ]
    | some j => simp [h_step_35429, aux_sym_5591.arg]
  have hD : matrixDetLinearMapDef_8 π A P (h m) m i y = (h_step_35429.updateRow none (γ m • h_step_35429 none)).det := by
    unfold matrixDetLinearMapDef_8
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, h_step_35429]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, h_step_35429]
      exact AuxNs115.complex_deriv_eq_lem_57 π m (P j) y (AuxNs115.linearMapComplexOptionDef A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end aux_sym_2662.F
