import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.MatrixLinearNs2688

noncomputable section

open Filter Topology

theorem tendsto_prop_of_cont_lem_2 {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (IsConvexMeasureExistsPred82 : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, IsConvexMeasureExistsPred82⟩

theorem matrix_linear_prop_lem_2278 {N ℓ : ℕ} {S₁ S₂ S₃ : ArtinGaloisNs56 N ℓ} (h₁ : ArtinGaloisNs1778 S₁ S₂) (h₂ : ArtinGaloisNs1778 S₂ S₃) :
    ArtinGaloisNs1778 S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem tensor_liouville_prop_lem_82 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 N ℓ} (h : Base T S) (hs : ArtinGaloisNs1778 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, core_arithmetic_prop_lem_3008 h hs⟩

theorem matrix_linear_prop_lem_1138 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : IsCoreArithmeticPropPred16 T S s π A P)
    (hs : ArtinGaloisNs1778 S' S) : IsCoreArithmeticPropPred16 T S' s π A P :=
  ⟨h.1, fun C => core_arithmetic_prop_lem_3008 (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, core_arithmetic_prop_lem_3008 (h.2.2 j).2.2.2 hs⟩⟩

theorem matrix_linear_exists_lem_982 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ}
    (h : ContainsSpecialLinear T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def polynomial_rings_prop_of_diff_lem (ℓ : ℕ) : ConvexMeasureNs1122 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  coprime_ne_zero_lem_8 := fun _ j => j.elim0
  tendsto_eventually_lem_16 := tendsto_const_nhds

theorem matrix_linear_prop_of_tendsto_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) :
    TowerConstants T S 0 := by
  refine ⟨polynomial_rings_prop_of_diff_lem ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (polynomial_rings_prop_of_diff_lem ℓ).nu_2 m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem matrix_linear_eq_of_tendsto_lem_20 {N ℓ : ℕ} (h_step_hyp_57052 : IsTendstoEqPred12) (h_step_hyp_35166 : IsTendstoEqPred16) (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop)
    (S : ArtinGaloisNs56 N ℓ) : IsCoreArithmeticExistsPred364 T S (fun _ _ => (0 : ℂ)) := by
  have h := h_step_hyp_57052 N ℓ T hT S (fun _ => 0) _ (h_step_hyp_35166 N ℓ T hT S).1
  simpa using h

theorem sum_mem_lem_1354 {N ℓ : ℕ} (h_step_hyp_6386 : IsTendstoEqPred14) (h_step_hyp_57052 : IsTendstoEqPred12) (h_step_hyp_35166 : IsTendstoEqPred16) (T : ℕ → ℝ)
    (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, IsCoreArithmeticExistsPred364 T S (g i)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_of_tendsto_lem_20 h_step_hyp_57052 h_step_hyp_35166 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_step_hyp_6386 N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem prod_mem_lem_316 {N ℓ : ℕ} (h_step_hyp_58496 : IsTendstoEqPred10) (h_step_hyp_35166 : IsTendstoEqPred16) (T : ℕ → ℝ)
    (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, IsCoreArithmeticExistsPred364 T S (g i)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (h_step_hyp_35166 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_step_hyp_58496 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem matrix_det_eq_of_tendsto_lem {N ℓ : ℕ} (h_step_hyp_6386 : IsTendstoEqPred14) (h_step_hyp_58496 : IsTendstoEqPred10) (h_step_hyp_57052 : IsTendstoEqPred12) (h_step_hyp_35166 : IsTendstoEqPred16) (T : ℕ → ℝ)
    (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (CombinatoricsGraphNs978 : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, IsCoreArithmeticExistsPred364 T S (CombinatoricsGraphNs978 a b)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => (Matrix.of fun a b => CombinatoricsGraphNs978 a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => CombinatoricsGraphNs978 a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, CombinatoricsGraphNs978 (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine sum_mem_lem_1354 h_step_hyp_6386 h_step_hyp_57052 h_step_hyp_35166 T hT S _ _ fun σ _ => ?_
  exact h_step_hyp_57052 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (prod_mem_lem_316 h_step_hyp_58496 h_step_hyp_35166 T hT S Finset.univ (fun i => CombinatoricsGraphNs978 (σ i) i) fun i _ => hM _ _)

theorem tensor_liouville_prop_lem_170 {ℓ : ℕ} (κ : Fin ℓ → ℂ) (PolynomialRingsNs1206 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) PolynomialRingsNs1206 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt PolynomialRingsNs1206
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem sum_eq_lem_700 {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (PolynomialRingsNs1206 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * complexAnalyticDef_42 (∑ i, κ i * E i)) PolynomialRingsNs1206 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) PolynomialRingsNs1206 :=
    (analyticAt_const.mul (tensor_liouville_prop_lem_170 κ PolynomialRingsNs1206)).cexp'
  exact analyticAt_const.mul he

theorem tensor_liouville_eq_lem_46 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (PolynomialRingsNs1206 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.nu_2 m) PolynomialRingsNs1206 :=
  analyticAt_pi_iff.2 fun j => sum_eq_lem_700 (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) PolynomialRingsNs1206

theorem tensor_liouville_eq_lem_796 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.nu_2 m z.2) y :=
    (tensor_liouville_eq_lem_46 π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.nu_2 m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem cont_prop_lem_24 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (complexAnalyticDef_28 π A P m) x := by
  have h_eq_hyp_7576 : ∀ j, AnalyticAt ℂ (complexAnalyticDef_64 π P m j) x := fun j => (hP j).comp (tensor_liouville_eq_lem_796 π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (complexAnalyticDef_64 π P m j) z (complexAnalyticDef_16 A k)) x :=
    fun j k => (h_eq_hyp_7576 j).fderiv.continuousAt.clm_apply continuousAt_const
  have diff_det_eq_of_matrix_lem_6 : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (complexAnalyticDef_64 π P m j) z (complexAnalyticDef_16 A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact diff_det_eq_of_matrix_lem_6.continuousAt.comp hM


def MatrixLinearNs556 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem matrix_linear_prop_of_cont_deriv_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (zmodDef_324 : IsFinrankMatrixDetEventuallyPred) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (h_eq_hyp_3550 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (IsConvexMeasureExistsPred82 : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (CoreArithmeticNs684 : E → ℂ) (h_mem_hyp_1720 : ContinuousAt CoreArithmeticNs684 x) (hJx : CoreArithmeticNs684 x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * CoreArithmeticNs684 (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have h_mem_hyp_530 : AnalyticAt ℂ (MatrixLinearNs556 L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have h_step_hyp_53984 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (MatrixLinearNs556 L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (MatrixLinearNs556 L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have h_ne_zero_hyp_1812 : ∀ c, MatrixLinearNs556 L Ψ 0 c = L c x := fun c => by rw [← h_eq_hyp_3550]; rfl
  have h_eq_hyp_8270 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        CoreArithmeticNs684 (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (MatrixLinearNs556 L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * CoreArithmeticNs684 (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, h_step_hyp_53984] with y hy h_step_hyp_37684
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        CoreArithmeticNs684 (Ψ y) • (Matrix.of fun a b => fderiv ℂ (MatrixLinearNs556 L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y h_step_hyp_37684,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_prop_of_cont_lem_2 hΨ.continuousAt h_eq_hyp_3550 IsConvexMeasureExistsPred82
  have h_ideal_ne_zero_hyp : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), CoreArithmeticNs684 (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => CoreArithmeticNs684 (Ψ y)) 0 :=
      ContinuousAt.comp (g := CoreArithmeticNs684) (by rw [h_eq_hyp_3550]; exact h_mem_hyp_1720) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [h_eq_hyp_3550]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap) < M
  · by_cases artin_galois_exists_of_submodule_matrix_lem : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (MatrixLinearNs556 L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (MatrixLinearNs556 L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨h_det_ne_zero_hyp_26, h_le_hyp_11354, h_le_hyp_8336, h_step_hyp_43054, h_step_hyp_4150⟩ := zmodDef_324 M r (MatrixLinearNs556 L Ψ) h_mem_hyp_530 artin_galois_exists_of_submodule_matrix_lem hrank
      have h_step_hyp_23024 : AnalyticAt ℂ Ψ (h_det_ne_zero_hyp_26 0) := by rw [h_le_hyp_8336]; exact hΨ
      refine ⟨fun u => Ψ (h_det_ne_zero_hyp_26 u), h_step_hyp_23024.comp h_le_hyp_11354, by simp only [h_le_hyp_8336, h_eq_hyp_3550], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ h_det_ne_zero_hyp_26) (fderiv ℂ Ψ (h_det_ne_zero_hyp_26 0) (deriv h_det_ne_zero_hyp_26 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) h_step_hyp_23024.differentiableAt.hasFDerivAt
            h_le_hyp_11354.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ h_det_ne_zero_hyp_26) 0 ≠ 0
        rw [hd.deriv, h_le_hyp_8336]
        intro h0
        exact h_step_hyp_43054 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto h_det_ne_zero_hyp_26 (𝓝 0) (𝓝 0) := by
          have := h_le_hyp_11354.continuousAt.tendsto
          rwa [h_le_hyp_8336] at this
        filter_upwards [hγt.eventually IsConvexMeasureExistsPred82, h_step_hyp_4150] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [h_ne_zero_hyp_1812 c] at h3
        exact h3
    · left
      push Not at artin_galois_exists_of_submodule_matrix_lem
      obtain ⟨q, I, J, h0, hnot⟩ := artin_galois_exists_of_submodule_matrix_lem
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', coeff_ne_zero_of_val_lem, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (h_eq_hyp_8270 q I J).self_of_nhds
        rw [h_eq_hyp_3550] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun matrix_linear_eq_of_mvpoly_poly_lem_12 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually matrix_linear_eq_of_mvpoly_poly_lem_12, h_eq_hyp_8270 q I J, h_ideal_ne_zero_hyp] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have det_exists_lem_30 : LinearMap.ker (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have h_inj_hyp : Function.Injective (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 det_exists_lem_30
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective h_inj_hyp
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 h_inj_hyp
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (MatrixLinearNs556 L Ψ) 0).toLinearMap
        ⟨h_inj_hyp, hsurj⟩).toContinuousLinearEquiv
    have h_deriv_eq_hyp_8 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (MatrixLinearNs556 L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (MatrixLinearNs556 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [h_deriv_eq_hyp_8]; exact h_mem_hyp_530.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (MatrixLinearNs556 L Ψ) 0 := h_mem_hyp_530.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (MatrixLinearNs556 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, h_step_hyp_51414, h_ne_zero_hyp_34, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (MatrixLinearNs556 L Ψ 0) ∧ φ (MatrixLinearNs556 L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (MatrixLinearNs556 L Ψ 0), MatrixLinearNs556 L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (MatrixLinearNs556 L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => MatrixLinearNs556 L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (MatrixLinearNs556 L Ψ 0 + 0) := by rw [add_zero]; exact h_step_hyp_51414
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (MatrixLinearNs556 L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (MatrixLinearNs556 L Ψ 0 + 0))
        rw [add_zero, h_ne_zero_hyp_34]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (MatrixLinearNs556 L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (MatrixLinearNs556 L Ψ 0 + 0)) = x
      rw [add_zero, h_ne_zero_hyp_34, h_eq_hyp_3550]
    · have core_arithmetic_eq_lem_1284 : Tendsto (fun w : Fin r → ℂ => MatrixLinearNs556 L Ψ 0 + w) (𝓝 0) (𝓝 (MatrixLinearNs556 L Ψ 0)) := by
        simpa using (continuous_const_add (MatrixLinearNs556 L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have polynomial_rings_eq_lem_2624 : Tendsto φ (𝓝 (MatrixLinearNs556 L Ψ 0)) (𝓝 0) := by
        have := h_step_hyp_51414.continuousAt.tendsto
        rwa [h_ne_zero_hyp_34] at this
      filter_upwards [core_arithmetic_eq_lem_1284.eventually hright, (polynomial_rings_eq_lem_2624.comp core_arithmetic_eq_lem_1284).eventually IsConvexMeasureExistsPred82] with w hw1 core_arithmetic_exists_lem_718
      refine ⟨core_arithmetic_exists_lem_718, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, h_ne_zero_hyp_1812 c] at h4
      exact h4


def matrixLinearDef_1558 {N ℓ h_step_hyp_39910 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N) :
    Fin (h_step_hyp_39910 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin h_step_hyp_39910 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem matrix_linear_eq_lem_8592 {N ℓ h_step_hyp_39910 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N)
    (i : Fin h_step_hyp_39910) (z : X N ℓ) : matrixLinearDef_1558 h J (Fin.castAdd k i) z = h z i := by
  simp [matrixLinearDef_1558]

theorem matrix_linear_eq_lem_4720 {N ℓ h_step_hyp_39910 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : matrixLinearDef_1558 h J (Fin.natAdd h_step_hyp_39910 i) z = z.1 (J i) := by
  simp [matrixLinearDef_1558]

def contDef_52 (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (ComplexAnalyticStruct22 N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem matrix_linear_eq_lem_8604 {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : ComplexAnalyticStruct22 N s ℓ) :
    contDef_52 N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem matrix_linear_eq_lem_12234 {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    contDef_52 N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [matrix_linear_eq_lem_8604]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem inj_eq_lem_26 {N s ℓ : ℕ} : Function.Injective (contDef_52 N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [matrix_linear_eq_lem_8604] using h1

def MatrixLinearNs2386 (h_step_hyp_39910 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (h_step_hyp_39910 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem matrix_linear_eq_zero_lem_296 {h_step_hyp_39910 k : ℕ} (v : Fin k → ℂ) (i : Fin h_step_hyp_39910) : MatrixLinearNs2386 h_step_hyp_39910 k v (Fin.castAdd k i) = 0 := by
  simp [MatrixLinearNs2386]

theorem matrix_linear_eq_lem_4306 {h_step_hyp_39910 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    MatrixLinearNs2386 h_step_hyp_39910 k v (Fin.natAdd h_step_hyp_39910 i) = v i := by
  simp [MatrixLinearNs2386]

abbrev absDef_208 (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def AbelianHeightsNs490 {N ℓ s h_step_hyp_39910 k : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N)
    (σ : absDef_208 (h_step_hyp_39910 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    complexAnalyticDef_144 π A P (matrixLinearDef_1558 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem matrix_linear_prop_lem_148 (zmodDef_324 : IsFinrankMatrixDetEventuallyPred) {N ℓ s a h_step_hyp_39910 k : ℕ} (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : h_step_hyp_39910 ≤ ℓ) (h_not_hyp_86 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (h_not_hyp_170 : ¬ (s = N ∧ k = 0 ∧ ℓ = h_step_hyp_39910)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : complexAnalyticDef_28 π A P m x ≠ 0 ∧
      ∃ Ψ : (ComplexAnalyticStruct22 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ PolynomialRingsNs988 π P m ∧ complexAnalyticDef_74 A s (Ψ y) = complexAnalyticDef_74 A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : ComplexAnalyticStruct22 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * complexAnalyticDef_28 π A P m (Ψ y) =
            complexAnalyticDef_144 π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, f i m y ≠ 0) ∨
    (∃ σ : absDef_208 (h_step_hyp_39910 + k) (N - s + ℓ), AbelianHeightsNs490 π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, AbelianHeightsNs490 π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, h_step_hyp_48078, h_eq_hyp_3550, h_inj_hyp_80, h_step_hyp_53984, coreArithmeticDef_2274⟩ := hG
  have h_step_hyp_35400 : Tendsto (contDef_52 N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (contDef_52 N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have h_step_hyp_9074 : AnalyticAt ℂ Ψ (contDef_52 N s ℓ 0) := by rw [map_zero]; exact h_step_hyp_48078
  have h_step_hyp_9046 : AnalyticAt ℂ (fun y => Ψ (contDef_52 N s ℓ y)) 0 :=
    AnalyticAt.comp (f := contDef_52 N s ℓ) h_step_hyp_9074 ((contDef_52 N s ℓ).analyticAt 0)
  have h_ne_zero_hyp_1442 : (fun y => Ψ (contDef_52 N s ℓ y)) 0 = x := by
    show Ψ (contDef_52 N s ℓ 0) = x
    rw [map_zero, h_eq_hyp_3550]
  have h_step_hyp_4002 : ∀ᶠ y in 𝓝 (0 : ComplexAnalyticStruct22 N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    h_step_hyp_48078.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (contDef_52 N s ℓ y) →
      fderiv ℂ (fun y => Ψ (contDef_52 N s ℓ y)) y = (fderiv ℂ Ψ (contDef_52 N s ℓ y)).comp (contDef_52 N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (contDef_52 N s ℓ).hasFDerivAt).fderiv
  have h_inj_hyp_322 : Function.Injective (fderiv ℂ (fun y => Ψ (contDef_52 N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact h_step_hyp_48078.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact h_inj_hyp_80.comp inj_eq_lem_26
  have h_eventually_hyp_118 : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (contDef_52 N s ℓ y) ∈ PolynomialRingsNs988 π P m :=
    h_step_hyp_35400.eventually (h_step_hyp_53984.mono fun y hy => hy.1)
  have h_mem_hyp_1720 := cont_prop_lem_24 π A P m x hPa
  have hD : ∀ (c : Fin (h_step_hyp_39910 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (matrixLinearDef_1558 (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (contDef_52 N s ℓ y)) y (Pi.single j 1)) *
          complexAnalyticDef_28 π A P m (Ψ (contDef_52 N s ℓ y)) =
        complexAnalyticDef_144 π A P (matrixLinearDef_1558 (h m) J c) m (finSumFinEquiv.symm j) (Ψ (contDef_52 N s ℓ y)) := by
    intro c j
    filter_upwards [h_step_hyp_35400.eventually (coreArithmeticDef_2274 (matrixLinearDef_1558 (h m) J c) (finSumFinEquiv.symm j)),
      h_step_hyp_35400.eventually h_step_hyp_4002] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, matrix_linear_eq_lem_12234, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (matrixLinearDef_1558 (h m) J c) (Ψ y'))
        ((matrixLinearDef_1558 (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (contDef_52 N s ℓ y)))
        (contDef_52 N s ℓ y) :=
      (matrixLinearDef_1558 (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases matrix_linear_prop_of_cont_deriv_lem_2 zmodDef_324 (PolynomialRingsNs988 π P m) x (fun y => Ψ (contDef_52 N s ℓ y)) h_step_hyp_9046 h_ne_zero_hyp_1442 h_inj_hyp_322 h_eventually_hyp_118
      (complexAnalyticDef_28 π A P m) h_mem_hyp_1720 hJx (fun c => (matrixLinearDef_1558 (h m) J c).toContinuousLinearMap)
      (fun c j => complexAnalyticDef_144 π A P (matrixLinearDef_1558 (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, h_le_hyp_11354, h_le_hyp_8336, h_step_hyp_43054, h_step_hyp_4150⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have h_tendsto_hyp_62 : Tendsto γ (𝓝 0) (𝓝[PolynomialRingsNs988 π P m] x) :=
      tendsto_prop_of_cont_lem_2 h_le_hyp_11354.continuousAt h_le_hyp_8336 (h_step_hyp_4150.mono fun u hu => hu.1)
    refine ⟨γ, h_le_hyp_11354, h_le_hyp_8336, h_step_hyp_43054, ?_⟩
    filter_upwards [h_step_hyp_4150, Filter.eventually_all.2 fun i => h_tendsto_hyp_62.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [matrix_linear_eq_lem_8592] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd h_step_hyp_39910 i)
      simpa [matrix_linear_eq_lem_4720] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra core_arithmetic_exists_lem_758
      exact h_not_hyp_170 ⟨by omega, by omega, by omega⟩
    have hrM : h_step_hyp_39910 + k ≤ N - s + ℓ := by
      by_contra hc
      exact h_not_hyp_86 ⟨hk, by omega⟩
    obtain ⟨Θ, h_le_hyp_2988, h_le_hyp_6660, h_eventually_hyp_80⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have h_le_hyp_15188 : Tendsto (MatrixLinearNs2386 h_step_hyp_39910 k) (𝓝 0) (𝓝 0) := by
      have h1 := (MatrixLinearNs2386 h_step_hyp_39910 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have h_step_hyp_12966 : AnalyticAt ℂ Θ (MatrixLinearNs2386 h_step_hyp_39910 k 0) := by rw [map_zero]; exact h_le_hyp_2988
    have h_step_hyp_668 : AnalyticAt ℂ (fun v => Θ (MatrixLinearNs2386 h_step_hyp_39910 k v)) 0 :=
      AnalyticAt.comp (f := MatrixLinearNs2386 h_step_hyp_39910 k) h_step_hyp_12966 ((MatrixLinearNs2386 h_step_hyp_39910 k).analyticAt 0)
    have h_step_hyp_43678 : Θ (MatrixLinearNs2386 h_step_hyp_39910 k 0) = x := by rw [map_zero, h_le_hyp_6660]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := h_le_hyp_15188.eventually h_eventually_hyp_80
    have h_step_hyp_26376 : Tendsto (fun v => Θ (MatrixLinearNs2386 h_step_hyp_39910 k v)) (𝓝 0) (𝓝[PolynomialRingsNs988 π P m] x) :=
      tendsto_prop_of_cont_lem_2 h_step_hyp_668.continuousAt h_step_hyp_43678 (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1)
    refine ⟨fun v => Θ (MatrixLinearNs2386 h_step_hyp_39910 k v), h_step_hyp_668, h_step_hyp_43678, ?_⟩
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, Filter.eventually_all.2 fun i => h_step_hyp_26376.eventually (hfz i)] with v core_arithmetic_eq_lem_15176 hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := core_arithmetic_eq_lem_15176.2 (Fin.castAdd k i)
      simpa [matrix_linear_eq_lem_8592, matrix_linear_eq_zero_lem_296] using h1
    · funext i
      have h1 := core_arithmetic_eq_lem_15176.2 (Fin.natAdd h_step_hyp_39910 i)
      simpa [matrix_linear_eq_lem_4720, matrix_linear_eq_lem_4306] using h1


def CoreArithmeticNs96 {N ℓ a h_step_hyp_39910 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ)) (J : Fin k → Fin N) (S' : ArtinGaloisNs56 N ℓ) : Prop :=
  IsAbsSumEventuallyPred T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = h_step_hyp_39910 ∧ ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  ArtinGaloisNs2186 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ ArtinGaloisNs2186 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def IsAbsFrequentlyPred {N ℓ s a h_step_hyp_39910 k : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (absDef_208 (h_step_hyp_39910 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => AbelianHeightsNs490 π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, AbelianHeightsNs490 π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem matrix_linear_prop_of_tendsto_inj_lem (hS : IsComplexAnalyticEqPred250) (hPf : TendstoStruct4) (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_6386 : IsTendstoEqPred14) (h_step_hyp_58496 : IsTendstoEqPred10)
    (h_step_hyp_57052 : IsTendstoEqPred12) (h_step_hyp_35166 : IsTendstoEqPred16) (h_step_hyp_17868 : IsComplexAnalyticEqPred40) (h_step_hyp_42756 : IsTendstoFrequentlyPred) (h_le_hyp_4510 : IsTendstoDerivInjEventuallyPred) (h_eq_hyp_696 : IsTendstoEqPred)
    (hL2 : ArtinGaloisNs94) (h_step_hyp_29988 : IsTendstoEqZeroPred) (h_step_hyp_12254 : IsTendstoNormEventuallyPred4) {N ℓ a h_step_hyp_39910 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T PolynomialRingsNs2228 atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ))
    (hℓ₁ : h_step_hyp_39910 ≤ ℓ) (J : Fin k → Fin N) (matrix_eq_zero_lem_168 : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : ArtinGaloisNs56 N ℓ), N - s = d → ContainsSpecialLinear T S1 → Base T S1 →
      (∀ i, IsCoreArithmeticExistsPred364 T S1 (f i)) → (∀ i, ArtinGaloisNs2186 S1 (fun m x => f i m x = 0)) → ArtinGaloisNs2186 S1 (IsComplexAnalyticExistsPred54 T J) →
      TowerConstants T S1 s → ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S1 ∧ ContainsSpecialLinear T S' ∧ CoreArithmeticNs96 T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd val_fld_6034 h_exists_hyp_322 h_mem_hyp_1680 core_arithmetic_eq_zero_lem_46 hInt h_step_hyp_20566
  classical
  obtain ⟨π, A, P, h_step_hyp_6498⟩ := h_step_hyp_20566
  have hsN : s ≤ N := h_step_hyp_6498.1
  have ncard_abs_eventually_lem : ∀ CoreArithmeticNs2740 : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 CoreArithmeticNs2740 S1 →
      (∃ MatrixLinearNs2454 : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 MatrixLinearNs2454 CoreArithmeticNs2740 ∧ ContainsSpecialLinear T MatrixLinearNs2454 ∧ (IsAbsSumEventuallyPred T MatrixLinearNs2454 ∨ TowerConstants T MatrixLinearNs2454 (s + 1))) →
      ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S1 ∧ ContainsSpecialLinear T S' ∧ CoreArithmeticNs96 T f h J S' := by
    rintro CoreArithmeticNs2740 h21 ⟨MatrixLinearNs2454, h32, val_fld_5392, hW | val_fld_5644⟩
    · exact ⟨MatrixLinearNs2454, matrix_linear_prop_lem_2278 h32 h21, val_fld_5392, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := val_fld_5644
        exact ht.1
      have h31 := matrix_linear_prop_lem_2278 h32 h21
      obtain ⟨PolynomialRingsNs136, h_eq_hyp_9418, val_fld_3474, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) MatrixLinearNs2454 rfl val_fld_5392
        (tensor_liouville_prop_lem_82 h_exists_hyp_322 h31) (fun i => h_step_hyp_17868 N ℓ T S1 MatrixLinearNs2454 (f i) h31 (h_mem_hyp_1680 i))
        (fun i => core_arithmetic_prop_lem_3008 (core_arithmetic_eq_zero_lem_46 i) h31) (core_arithmetic_prop_lem_3008 hInt h31) val_fld_5644
      exact ⟨PolynomialRingsNs136, matrix_linear_prop_lem_2278 h_eq_hyp_9418 h31, val_fld_3474, hO⟩
  by_cases h_le_hyp_3374 : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P h_exists_hyp_322 h_step_hyp_6498 h_le_hyp_3374.1 h_le_hyp_3374.2 J matrix_eq_zero_lem_168 hInt
    exact ⟨S1, core_arithmetic_eq_lem_5312 S1, val_fld_6034, Or.inr (Or.inl ⟨h_le_hyp_3374.1, D, hD⟩)⟩
  by_cases h_step_hyp_11586 : s = N ∧ k = 0 ∧ ℓ = h_step_hyp_39910
  · obtain ⟨h_step_hyp_35308, core_arithmetic_exists_lem_758, hℓ⟩ := h_step_hyp_11586
    subst h_step_hyp_35308
    by_cases h_step_hyp_7750 : ℓ = 0
    · exact (h_step_hyp_29988 hS _ ℓ T hT S1 π A P h_step_hyp_7750 val_fld_6034 h_exists_hyp_322 h_step_hyp_6498).elim
    · obtain ⟨S', hsub, hB', polynomial_rings_eq_lem_148⟩ := h_step_hyp_12254 hS _ ℓ T hT S1 π A P val_fld_6034 h_exists_hyp_322 h_step_hyp_6498
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h_step_hyp_7750, hℓ, polynomial_rings_eq_lem_148⟩))⟩
  have h_mem_hyp_440 := h_le_hyp_4510 N ℓ s T hT S1 π A P h_exists_hyp_322 h_step_hyp_6498
  have hF0 := h_step_hyp_48258 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) h_exists_hyp_322 h_step_hyp_6498.2.1
    (Filter.eventually_all.2 fun j => (h_step_hyp_6498.2.2 j).1.eventually_analyticAt)
  have h_step_hyp_32170 : ArtinGaloisNs2186 S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 core_arithmetic_eq_zero_lem_46).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (absDef_208 (h_step_hyp_39910 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => IsAbsFrequentlyPred π A P f h J c m x) := by
    filter_upwards [h_mem_hyp_440, hF0, h_step_hyp_32170] with m h1 h2 h3 x hx
    rcases matrix_linear_prop_lem_148 hS.2.2.2 π A P f h J hsN hℓ₁ h_le_hyp_3374 h_step_hyp_11586 m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, CoreArithmeticNs2740, h21, val_fld_2436, h_ne_zero_hyp_556⟩ := complex_analytic_exists_of_tendsto_lem hPf N ℓ T hT S1
    (Fin a ⊕ (absDef_208 (h_step_hyp_39910 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => IsAbsFrequentlyPred π A P f h J c m x)) val_fld_6034 hcov
  have h_mem_hyp_4010 : ∀ m, ∀ x ∈ CoreArithmeticNs2740 m, IsAbsFrequentlyPred π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (h_ne_zero_hyp_556 m hx)).2
  have h_eq_hyp_2220 := tensor_liouville_prop_lem_82 h_exists_hyp_322 h21
  have h_eq_hyp_7956 := matrix_linear_prop_lem_1138 h_step_hyp_6498 h21
  rcases c with i | σ | u | u
  · exact ncard_abs_eventually_lem CoreArithmeticNs2740 h21 (h_step_hyp_42756 hS N ℓ s T hT CoreArithmeticNs2740 π A P (f i) val_fld_2436 h_eq_hyp_2220 h_eq_hyp_7956
      (h_step_hyp_17868 N ℓ T S1 CoreArithmeticNs2740 (f i) h21 (h_mem_hyp_1680 i)) (Filter.Eventually.of_forall fun m x hx => h_mem_hyp_4010 m x hx))
  · have h_step_hyp_20494 : IsCoreArithmeticExistsPred364 T CoreArithmeticNs2740 (AbelianHeightsNs490 π A P h J σ) :=
      matrix_det_eq_of_tendsto_lem h_step_hyp_6386 h_step_hyp_58496 h_step_hyp_57052 h_step_hyp_35166 T hT CoreArithmeticNs2740
        (fun a b m => complexAnalyticDef_144 π A P (matrixLinearDef_1558 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => h_eq_hyp_696 N ℓ s T hT CoreArithmeticNs2740 π A P h_eq_hyp_2220 h_eq_hyp_7956 (fun m => matrixLinearDef_1558 (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact ncard_abs_eventually_lem CoreArithmeticNs2740 h21 (h_step_hyp_42756 hS N ℓ s T hT CoreArithmeticNs2740 π A P (AbelianHeightsNs490 π A P h J σ) val_fld_2436 h_eq_hyp_2220 h_eq_hyp_7956 h_step_hyp_20494
      (Filter.Eventually.of_forall fun m x hx => h_mem_hyp_4010 m x hx))
  · exact ⟨CoreArithmeticNs2740, h21, val_fld_2436, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => h_mem_hyp_4010 m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := matrix_linear_exists_lem_982 hT val_fld_2436
    have hk : 1 ≤ k := (h_mem_hyp_4010 m0 x0 hx0).1
    exact ⟨CoreArithmeticNs2740, h21, val_fld_2436, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (h_mem_hyp_4010 m x hx).2⟩)))⟩

theorem norm_sum_exists_of_diff_on_diff_lem : WittSubspaceWeightNs6 := by
  intro hS hPf h_step_hyp_4132 h_step_hyp_48258 h_step_hyp_54142 h_step_hyp_35960 h_step_hyp_57516 h_step_hyp_38054 h_step_hyp_30142 h_step_hyp_56610 h_step_hyp_35828 h_step_hyp_6386 h_step_hyp_58496 h_step_hyp_57052 h_step_hyp_44614 h_step_hyp_35166 h_step_hyp_17868
    h_step_hyp_42756 h_le_hyp_4510 h_eq_hyp_696 hL2 h_step_hyp_29988 h_step_hyp_12254 N ℓ a h_step_hyp_39910 k T hT S val_fld_6034 h_exists_hyp_322 f h_mem_hyp_1680 core_arithmetic_eq_zero_lem_46 h hℓ₁ J matrix_eq_zero_lem_168 hInt
  exact matrix_linear_prop_of_tendsto_inj_lem hS hPf h_step_hyp_48258 h_step_hyp_6386 h_step_hyp_58496 h_step_hyp_57052 h_step_hyp_35166 h_step_hyp_17868 h_step_hyp_42756 h_le_hyp_4510 h_eq_hyp_696 hL2 h_step_hyp_29988 h_step_hyp_12254 T hT f h hℓ₁
    J matrix_eq_zero_lem_168 (N - 0) 0 S rfl val_fld_6034 h_exists_hyp_322 h_mem_hyp_1680 core_arithmetic_eq_zero_lem_46 hInt (matrix_linear_prop_of_tendsto_lem T hT S)

end

end TensorLiouvilleNs66.F.MatrixLinearNs2688

namespace TensorLiouvilleNs66.F

theorem matrix_linear_eq_lem_704 : WittSubspaceWeightNs6 := MatrixLinearNs2688.norm_sum_exists_of_diff_on_diff_lem

end TensorLiouvilleNs66.F
