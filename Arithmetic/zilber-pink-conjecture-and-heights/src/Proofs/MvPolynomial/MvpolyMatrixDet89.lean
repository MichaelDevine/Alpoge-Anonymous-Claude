import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.MvpolyMatrixNs47

noncomputable section

open Filter Topology

theorem tendsto_nhds_of_eventually_lem_17 {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (aux_sym_5944 : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, aux_sym_5944⟩

theorem aux_lem_29724 {N ℓ : ℕ} {S₁ S₂ S₃ : AuxNs274 N ℓ} (h₁ : AuxNs3941 S₁ S₂) (h₂ : AuxNs3941 S₂ S₃) :
    AuxNs3941 S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem aux_lem_9855 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : AuxNs274 N ℓ} (h : Base T S) (hs : AuxNs3941 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, aux_lem_25635 h hs⟩

theorem of_linear_map_complex_lem_11 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : aux_decl_562 T S s π A P)
    (hs : AuxNs3941 S' S) : aux_decl_562 T S' s π A P :=
  ⟨h.1, fun C => aux_lem_25635 (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, aux_lem_25635 (h.2.2 j).2.2.2 hs⟩⟩

theorem aux_mem_lem_1790 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ}
    (h : aux_sym_6058 T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def aux_sym_3067 (ℓ : ℕ) : aux_sym_5591 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  aux_sym_5045 := fun _ j => j.elim0
  aux_sym_4491 := tendsto_const_nhds

theorem of_tendsto_filter_lem_10 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) :
    AuxStruct14 T S 0 := by
  refine ⟨aux_sym_3067 ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (aux_sym_3067 ℓ).aux_sym_344 m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem complex_of_tendsto_filter_lem_2 {N ℓ : ℕ} (h_step_50499 : complexTendstoFilterDef_2) (h_step_31007 : tendstoFilterDef_2) (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop)
    (S : AuxNs274 N ℓ) : complexDef_440 T S (fun _ _ => (0 : ℂ)) := by
  have h := h_step_50499 N ℓ T hT S (fun _ => 0) _ (h_step_31007 N ℓ T hT S).1
  simpa using h

theorem sum_mem_of_complex_finset_lem_12 {N ℓ : ℕ} (h_step_5589 : auxDef_5500) (h_step_50499 : complexTendstoFilterDef_2) (h_step_31007 : tendstoFilterDef_2) (T : ℕ → ℝ)
    (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, complexDef_440 T S (g i)) :
    complexDef_440 T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complex_of_tendsto_filter_lem_2 h_step_50499 h_step_31007 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_step_5589 N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem prod_mem_of_complex_finset_lem_14 {N ℓ : ℕ} (h_step_51783 : auxDef_3733) (h_step_31007 : tendstoFilterDef_2) (T : ℕ → ℝ)
    (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, complexDef_440 T S (g i)) :
    complexDef_440 T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (h_step_31007 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_step_51783 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem matrix_det_of_complex_lem_3 {N ℓ : ℕ} (h_step_5589 : auxDef_5500) (h_step_51783 : auxDef_3733) (h_step_50499 : complexTendstoFilterDef_2) (h_step_31007 : tendstoFilterDef_2) (T : ℕ → ℝ)
    (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (aux_sym_9930 : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, complexDef_440 T S (aux_sym_9930 a b)) :
    complexDef_440 T S (fun m x => (Matrix.of fun a b => aux_sym_9930 a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => aux_sym_9930 a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, aux_sym_9930 (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine sum_mem_of_complex_finset_lem_12 h_step_5589 h_step_50499 h_step_31007 T hT S _ _ fun σ _ => ?_
  exact h_step_50499 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (prod_mem_of_complex_finset_lem_14 h_step_51783 h_step_31007 T hT S Finset.univ (fun i => aux_sym_9930 (σ i) i) fun i _ => hM _ _)

theorem complex_analytic_lem_102 {ℓ : ℕ} (κ : Fin ℓ → ℂ) (aux_sym_5432 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) aux_sym_5432 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt aux_sym_5432
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem complex_analytic_lem_44 {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (aux_sym_5432 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * aux_sym_2758 (∑ i, κ i * E i)) aux_sym_5432 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) aux_sym_5432 :=
    (analyticAt_const.mul (complex_analytic_lem_102 κ aux_sym_5432)).cexp'
  exact analyticAt_const.mul he

theorem complex_analytic_lem_7 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (aux_sym_5432 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.aux_sym_344 m) aux_sym_5432 :=
  analyticAt_pi_iff.2 fun j => complex_analytic_lem_44 (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) aux_sym_5432

theorem complex_analytic_lem_123 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.aux_sym_344 m z.2) y :=
    (complex_analytic_lem_7 π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.aux_sym_344 m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem continuous_of_linear_map_complex_lem {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (aux_sym_1891 π A P m) x := by
  have h_step_43411 : ∀ j, AnalyticAt ℂ (aux_sym_4627 π P m j) x := fun j => (hP j).comp (complex_analytic_lem_123 π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (aux_sym_4627 π P m j) z (linearMapComplexDef_3 A k)) x :=
    fun j k => (h_step_43411 j).fderiv.continuousAt.clm_apply continuousAt_const
  have aux_sym_6395 : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (aux_sym_4627 π P m j) z (linearMapComplexDef_3 A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact aux_sym_6395.continuousAt.comp hM


def aux_sym_1905 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem aux_sym_3739 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (aux_sym_8794 : matrixDetFinrankDef_4) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (h_step_20187 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (aux_sym_5944 : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (aux_sym_1681 : E → ℂ) (h_step_21458 : ContinuousAt aux_sym_1681 x) (hJx : aux_sym_1681 x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * aux_sym_1681 (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have h_step_6545 : AnalyticAt ℂ (aux_sym_1905 L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have h_step_47780 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (aux_sym_1905 L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (aux_sym_1905 L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have h_step_48548 : ∀ c, aux_sym_1905 L Ψ 0 c = L c x := fun c => by rw [← h_step_20187]; rfl
  have h_step_47478 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        aux_sym_1681 (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (aux_sym_1905 L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * aux_sym_1681 (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, h_step_47780] with y hy h_step_33282
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        aux_sym_1681 (Ψ y) • (Matrix.of fun a b => fderiv ℂ (aux_sym_1905 L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y h_step_33282,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_nhds_of_eventually_lem_17 hΨ.continuousAt h_step_20187 aux_sym_5944
  have h_step_9750 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), aux_sym_1681 (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => aux_sym_1681 (Ψ y)) 0 :=
      ContinuousAt.comp (g := aux_sym_1681) (by rw [h_step_20187]; exact h_step_21458) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [h_step_20187]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap) < M
  · by_cases aux_sym_2099 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (aux_sym_1905 L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (aux_sym_1905 L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨h_step_18614, h_step_40705, h_step_29846, h_step_38020, h_step_3651⟩ := aux_sym_8794 M r (aux_sym_1905 L Ψ) h_step_6545 aux_sym_2099 hrank
      have h_step_20395 : AnalyticAt ℂ Ψ (h_step_18614 0) := by rw [h_step_29846]; exact hΨ
      refine ⟨fun u => Ψ (h_step_18614 u), h_step_20395.comp h_step_40705, by simp only [h_step_29846, h_step_20187], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ h_step_18614) (fderiv ℂ Ψ (h_step_18614 0) (deriv h_step_18614 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) h_step_20395.differentiableAt.hasFDerivAt
            h_step_40705.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ h_step_18614) 0 ≠ 0
        rw [hd.deriv, h_step_29846]
        intro h0
        exact h_step_38020 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto h_step_18614 (𝓝 0) (𝓝 0) := by
          have := h_step_40705.continuousAt.tendsto
          rwa [h_step_29846] at this
        filter_upwards [hγt.eventually aux_sym_5944, h_step_3651] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [h_step_48548 c] at h3
        exact h3
    · left
      push Not at aux_sym_2099
      obtain ⟨q, I, J, h0, hnot⟩ := aux_sym_2099
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', aux_sym_8036, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq aux_sym_8036 ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (h_step_47478 q I J).self_of_nhds
        rw [h_step_20187] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun aux_sym_398 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually aux_sym_398, h_step_47478 q I J, h_step_9750] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have aux_sym_5181 : LinearMap.ker (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have h_step_1398 : Function.Injective (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 aux_sym_5181
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective h_step_1398
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 h_step_1398
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (aux_sym_1905 L Ψ) 0).toLinearMap
        ⟨h_step_1398, hsurj⟩).toContinuousLinearEquiv
    have h_step_11906 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (aux_sym_1905 L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (aux_sym_1905 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [h_step_11906]; exact h_step_6545.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (aux_sym_1905 L Ψ) 0 := h_step_6545.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (aux_sym_1905 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, h_step_45542, h_step_1004, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (aux_sym_1905 L Ψ 0) ∧ φ (aux_sym_1905 L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (aux_sym_1905 L Ψ 0), aux_sym_1905 L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (aux_sym_1905 L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => aux_sym_1905 L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (aux_sym_1905 L Ψ 0 + 0) := by rw [add_zero]; exact h_step_45542
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (aux_sym_1905 L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (aux_sym_1905 L Ψ 0 + 0))
        rw [add_zero, h_step_1004]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (aux_sym_1905 L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (aux_sym_1905 L Ψ 0 + 0)) = x
      rw [add_zero, h_step_1004, h_step_20187]
    · have aux_sym_799 : Tendsto (fun w : Fin r → ℂ => aux_sym_1905 L Ψ 0 + w) (𝓝 0) (𝓝 (aux_sym_1905 L Ψ 0)) := by
        simpa using (continuous_const_add (aux_sym_1905 L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have aux_sym_4050 : Tendsto φ (𝓝 (aux_sym_1905 L Ψ 0)) (𝓝 0) := by
        have := h_step_45542.continuousAt.tendsto
        rwa [h_step_1004] at this
      filter_upwards [aux_sym_799.eventually hright, (aux_sym_4050.comp aux_sym_799).eventually aux_sym_5944] with w hw1 aux_sym_5848
      refine ⟨aux_sym_5848, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, h_step_48548 c] at h4
      exact h4


def linearMapComplexDef_50 {N ℓ h_step_35232 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N) :
    Fin (h_step_35232 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin h_step_35232 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem eq_of_linear_map_complex_lem_15 {N ℓ h_step_35232 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N)
    (i : Fin h_step_35232) (z : X N ℓ) : linearMapComplexDef_50 h J (Fin.castAdd k i) z = h z i := by
  simp [linearMapComplexDef_50]

theorem eq_of_linear_map_complex_lem_9 {N ℓ h_step_35232 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : linearMapComplexDef_50 h J (Fin.natAdd h_step_35232 i) z = z.1 (J i) := by
  simp [linearMapComplexDef_50]

def aux_sym_8776 (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (aux_sym_10561 N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem eq_of_complex_lem_660 {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : aux_sym_10561 N s ℓ) :
    aux_sym_8776 N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem aux_eq_lem_14473 {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    aux_sym_8776 N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [eq_of_complex_lem_660]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem aux_injective_lem_21 {N s ℓ : ℕ} : Function.Injective (aux_sym_8776 N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [eq_of_complex_lem_660] using h1

def AuxNs5709 (h_step_35232 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (h_step_35232 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem eq_zero_of_complex_lem_28 {h_step_35232 k : ℕ} (v : Fin k → ℂ) (i : Fin h_step_35232) : AuxNs5709 h_step_35232 k v (Fin.castAdd k i) = 0 := by
  simp [AuxNs5709]

theorem eq_of_complex_lem_329 {h_step_35232 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    AuxNs5709 h_step_35232 k v (Fin.natAdd h_step_35232 i) = v i := by
  simp [AuxNs5709]

abbrev auxDef_4613 (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def aux_sym_9049 {N ℓ s h_step_35232 k : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N)
    (σ : auxDef_4613 (h_step_35232 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    matrixDetLinearMapDef_8 π A P (linearMapComplexDef_50 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem aux_sym_912 (aux_sym_8794 : matrixDetFinrankDef_4) {N ℓ s a h_step_35232 k : ℕ} (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : h_step_35232 ≤ ℓ) (h_step_20725 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (h_step_43451 : ¬ (s = N ∧ k = 0 ∧ ℓ = h_step_35232)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : aux_sym_1891 π A P m x ≠ 0 ∧
      ∃ Ψ : (aux_sym_10561 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ aux_sym_4529 π P m ∧ linearMapComplexDef_24 A s (Ψ y) = linearMapComplexDef_24 A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : aux_sym_10561 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * aux_sym_1891 π A P m (Ψ y) =
            matrixDetLinearMapDef_8 π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, f i m y ≠ 0) ∨
    (∃ σ : auxDef_4613 (h_step_35232 + k) (N - s + ℓ), aux_sym_9049 π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, aux_sym_9049 π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[aux_sym_4529 π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, h_step_42535, h_step_20187, h_step_14171, h_step_47780, aux_sym_8526⟩ := hG
  have h_step_31211 : Tendsto (aux_sym_8776 N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (aux_sym_8776 N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have h_step_7977 : AnalyticAt ℂ Ψ (aux_sym_8776 N s ℓ 0) := by rw [map_zero]; exact h_step_42535
  have h_step_7957 : AnalyticAt ℂ (fun y => Ψ (aux_sym_8776 N s ℓ y)) 0 :=
    AnalyticAt.comp (f := aux_sym_8776 N s ℓ) h_step_7977 ((aux_sym_8776 N s ℓ).analyticAt 0)
  have h_step_40051 : (fun y => Ψ (aux_sym_8776 N s ℓ y)) 0 = x := by
    show Ψ (aux_sym_8776 N s ℓ 0) = x
    rw [map_zero, h_step_20187]
  have h_step_3514 : ∀ᶠ y in 𝓝 (0 : aux_sym_10561 N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    h_step_42535.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (aux_sym_8776 N s ℓ y) →
      fderiv ℂ (fun y => Ψ (aux_sym_8776 N s ℓ y)) y = (fderiv ℂ Ψ (aux_sym_8776 N s ℓ y)).comp (aux_sym_8776 N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (aux_sym_8776 N s ℓ).hasFDerivAt).fderiv
  have h_step_51479 : Function.Injective (fderiv ℂ (fun y => Ψ (aux_sym_8776 N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact h_step_42535.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact h_step_14171.comp aux_injective_lem_21
  have h_step_26916 : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (aux_sym_8776 N s ℓ y) ∈ aux_sym_4529 π P m :=
    h_step_31211.eventually (h_step_47780.mono fun y hy => hy.1)
  have h_step_21458 := continuous_of_linear_map_complex_lem π A P m x hPa
  have hD : ∀ (c : Fin (h_step_35232 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (linearMapComplexDef_50 (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (aux_sym_8776 N s ℓ y)) y (Pi.single j 1)) *
          aux_sym_1891 π A P m (Ψ (aux_sym_8776 N s ℓ y)) =
        matrixDetLinearMapDef_8 π A P (linearMapComplexDef_50 (h m) J c) m (finSumFinEquiv.symm j) (Ψ (aux_sym_8776 N s ℓ y)) := by
    intro c j
    filter_upwards [h_step_31211.eventually (aux_sym_8526 (linearMapComplexDef_50 (h m) J c) (finSumFinEquiv.symm j)),
      h_step_31211.eventually h_step_3514] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, aux_eq_lem_14473, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (linearMapComplexDef_50 (h m) J c) (Ψ y'))
        ((linearMapComplexDef_50 (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (aux_sym_8776 N s ℓ y)))
        (aux_sym_8776 N s ℓ y) :=
      (linearMapComplexDef_50 (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases aux_sym_3739 aux_sym_8794 (aux_sym_4529 π P m) x (fun y => Ψ (aux_sym_8776 N s ℓ y)) h_step_7957 h_step_40051 h_step_51479 h_step_26916
      (aux_sym_1891 π A P m) h_step_21458 hJx (fun c => (linearMapComplexDef_50 (h m) J c).toContinuousLinearMap)
      (fun c j => matrixDetLinearMapDef_8 π A P (linearMapComplexDef_50 (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, h_step_40705, h_step_29846, h_step_38020, h_step_3651⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have h_step_24948 : Tendsto γ (𝓝 0) (𝓝[aux_sym_4529 π P m] x) :=
      tendsto_nhds_of_eventually_lem_17 h_step_40705.continuousAt h_step_29846 (h_step_3651.mono fun u hu => hu.1)
    refine ⟨γ, h_step_40705, h_step_29846, h_step_38020, ?_⟩
    filter_upwards [h_step_3651, Filter.eventually_all.2 fun i => h_step_24948.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [eq_of_linear_map_complex_lem_15] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd h_step_35232 i)
      simpa [eq_of_linear_map_complex_lem_9] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra aux_sym_6142
      exact h_step_43451 ⟨by omega, by omega, by omega⟩
    have hrM : h_step_35232 + k ≤ N - s + ℓ := by
      by_contra hc
      exact h_step_20725 ⟨hk, by omega⟩
    obtain ⟨Θ, h_step_11001, h_step_23845, h_step_17337⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have h_step_55217 : Tendsto (AuxNs5709 h_step_35232 k) (𝓝 0) (𝓝 0) := by
      have h1 := (AuxNs5709 h_step_35232 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have h_step_11438 : AnalyticAt ℂ Θ (AuxNs5709 h_step_35232 k 0) := by rw [map_zero]; exact h_step_11001
    have h_step_543 : AnalyticAt ℂ (fun v => Θ (AuxNs5709 h_step_35232 k v)) 0 :=
      AnalyticAt.comp (f := AuxNs5709 h_step_35232 k) h_step_11438 ((AuxNs5709 h_step_35232 k).analyticAt 0)
    have h_step_38585 : Θ (AuxNs5709 h_step_35232 k 0) = x := by rw [map_zero, h_step_23845]
    have aux_sym_398 := h_step_55217.eventually h_step_17337
    have h_step_23329 : Tendsto (fun v => Θ (AuxNs5709 h_step_35232 k v)) (𝓝 0) (𝓝[aux_sym_4529 π P m] x) :=
      tendsto_nhds_of_eventually_lem_17 h_step_543.continuousAt h_step_38585 (aux_sym_398.mono fun v aux_sym_6589 => aux_sym_6589.1)
    refine ⟨fun v => Θ (AuxNs5709 h_step_35232 k v), h_step_543, h_step_38585, ?_⟩
    filter_upwards [aux_sym_398, Filter.eventually_all.2 fun i => h_step_23329.eventually (hfz i)] with v aux_sym_6589 hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := aux_sym_6589.2 (Fin.castAdd k i)
      simpa [eq_of_linear_map_complex_lem_15, eq_zero_of_complex_lem_28] using h1
    · funext i
      have h1 := aux_sym_6589.2 (Fin.natAdd h_step_35232 i)
      simpa [eq_of_linear_map_complex_lem_9, eq_of_complex_lem_329] using h1


def AuxStruct21 {N ℓ a h_step_35232 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ)) (J : Fin k → Fin N) (S' : AuxNs274 N ℓ) : Prop :=
  auxDef_2642 T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = h_step_35232 ∧ ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  aux_sym_7508 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ aux_sym_7508 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def linearMapComplexAnalyticDef_4 {N ℓ s a h_step_35232 k : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (auxDef_4613 (h_step_35232 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => aux_sym_9049 π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, aux_sym_9049 π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem eq_zero_of_linear_map_complex_lem_2 (hS : auxDef_10371) (hPf : tendstoEventuallyFilterDef) (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_5589 : auxDef_5500) (h_step_51783 : auxDef_3733)
    (h_step_50499 : complexTendstoFilterDef_2) (h_step_31007 : tendstoFilterDef_2) (h_step_15772 : complexDef_75) (h_step_37756 : linearMapComplexTendstoDef_3) (h_step_16401 : linearMapComplexAnalyticDef_8) (h_step_4260 : linearMapComplexTendstoDef)
    (hL2 : AuxNs459) (h_step_26476 : complexDef_213) (h_step_10802 : complexDef_427) {N ℓ a h_step_35232 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T aux_sym_10496 atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ))
    (hℓ₁ : h_step_35232 ≤ ℓ) (J : Fin k → Fin N) (aux_sym_5952 : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : AuxNs274 N ℓ), N - s = d → aux_sym_6058 T S1 → Base T S1 →
      (∀ i, complexDef_440 T S1 (f i)) → (∀ i, aux_sym_7508 S1 (fun m x => f i m x = 0)) → aux_sym_7508 S1 (complexDef_378 T J) →
      AuxStruct14 T S1 s → ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S1 ∧ aux_sym_6058 T S' ∧ AuxStruct21 T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd aux_sym_9862 h_step_39148 h_step_20863 aux_sym_706 hInt h_step_18195
  classical
  obtain ⟨π, A, P, h_step_5677⟩ := h_step_18195
  have hsN : s ≤ N := h_step_5677.1
  have aux_sym_9374 : ∀ aux_sym_7370 : AuxNs274 N ℓ, AuxNs3941 aux_sym_7370 S1 →
      (∃ aux_sym_9301 : AuxNs274 N ℓ, AuxNs3941 aux_sym_9301 aux_sym_7370 ∧ aux_sym_6058 T aux_sym_9301 ∧ (auxDef_2642 T aux_sym_9301 ∨ AuxStruct14 T aux_sym_9301 (s + 1))) →
      ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S1 ∧ aux_sym_6058 T S' ∧ AuxStruct21 T f h J S' := by
    rintro aux_sym_7370 h21 ⟨aux_sym_9301, h32, aux_sym_8842, hW | aux_sym_9278⟩
    · exact ⟨aux_sym_9301, aux_lem_29724 h32 h21, aux_sym_8842, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := aux_sym_9278
        exact ht.1
      have h31 := aux_lem_29724 h32 h21
      obtain ⟨aux_sym_448, h_step_53731, aux_sym_5852, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) aux_sym_9301 rfl aux_sym_8842
        (aux_lem_9855 h_step_39148 h31) (fun i => h_step_15772 N ℓ T S1 aux_sym_9301 (f i) h31 (h_step_20863 i))
        (fun i => aux_lem_25635 (aux_sym_706 i) h31) (aux_lem_25635 hInt h31) aux_sym_9278
      exact ⟨aux_sym_448, aux_lem_29724 h_step_53731 h31, aux_sym_5852, hO⟩
  by_cases h_step_12310 : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P h_step_39148 h_step_5677 h_step_12310.1 h_step_12310.2 J aux_sym_5952 hInt
    exact ⟨S1, aux_lem_6888 S1, aux_sym_9862, Or.inr (Or.inl ⟨h_step_12310.1, D, hD⟩)⟩
  by_cases h_step_10172 : s = N ∧ k = 0 ∧ ℓ = h_step_35232
  · obtain ⟨h_step_31126, aux_sym_6142, hℓ⟩ := h_step_10172
    subst h_step_31126
    by_cases h_step_6812 : ℓ = 0
    · exact (h_step_26476 hS _ ℓ T hT S1 π A P h_step_6812 aux_sym_9862 h_step_39148 h_step_5677).elim
    · obtain ⟨S', hsub, hB', aux_sym_446⟩ := h_step_10802 hS _ ℓ T hT S1 π A P aux_sym_9862 h_step_39148 h_step_5677
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h_step_6812, hℓ, aux_sym_446⟩))⟩
  have h_step_5078 := h_step_16401 N ℓ s T hT S1 π A P h_step_39148 h_step_5677
  have hF0 := h_step_42688 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) h_step_39148 h_step_5677.2.1
    (Filter.eventually_all.2 fun j => (h_step_5677.2.2 j).1.eventually_analyticAt)
  have h_step_28370 : aux_sym_7508 S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 aux_sym_706).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (auxDef_4613 (h_step_35232 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => linearMapComplexAnalyticDef_4 π A P f h J c m x) := by
    filter_upwards [h_step_5078, hF0, h_step_28370] with m h1 h2 h3 x hx
    rcases aux_sym_912 hS.2.2.2 π A P f h J hsN hℓ₁ h_step_12310 h_step_10172 m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, aux_sym_7370, h21, aux_sym_4104, h_step_15702⟩ := exists_of_tendsto_eventually_lem hPf N ℓ T hT S1
    (Fin a ⊕ (auxDef_4613 (h_step_35232 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => linearMapComplexAnalyticDef_4 π A P f h J c m x)) aux_sym_9862 hcov
  have h_step_51586 : ∀ m, ∀ x ∈ aux_sym_7370 m, linearMapComplexAnalyticDef_4 π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (h_step_15702 m hx)).2
  have h_step_12835 := aux_lem_9855 h_step_39148 h21
  have h_step_45737 := of_linear_map_complex_lem_11 h_step_5677 h21
  rcases c with i | σ | u | u
  · exact aux_sym_9374 aux_sym_7370 h21 (h_step_37756 hS N ℓ s T hT aux_sym_7370 π A P (f i) aux_sym_4104 h_step_12835 h_step_45737
      (h_step_15772 N ℓ T S1 aux_sym_7370 (f i) h21 (h_step_20863 i)) (Filter.Eventually.of_forall fun m x hx => h_step_51586 m x hx))
  · have h_step_18131 : complexDef_440 T aux_sym_7370 (aux_sym_9049 π A P h J σ) :=
      matrix_det_of_complex_lem_3 h_step_5589 h_step_51783 h_step_50499 h_step_31007 T hT aux_sym_7370
        (fun a b m => matrixDetLinearMapDef_8 π A P (linearMapComplexDef_50 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => h_step_4260 N ℓ s T hT aux_sym_7370 π A P h_step_12835 h_step_45737 (fun m => linearMapComplexDef_50 (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact aux_sym_9374 aux_sym_7370 h21 (h_step_37756 hS N ℓ s T hT aux_sym_7370 π A P (aux_sym_9049 π A P h J σ) aux_sym_4104 h_step_12835 h_step_45737 h_step_18131
      (Filter.Eventually.of_forall fun m x hx => h_step_51586 m x hx))
  · exact ⟨aux_sym_7370, h21, aux_sym_4104, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => h_step_51586 m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := aux_mem_lem_1790 hT aux_sym_4104
    have hk : 1 ≤ k := (h_step_51586 m0 x0 hx0).1
    exact ⟨aux_sym_7370, h21, aux_sym_4104, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (h_step_51586 m x hx).2⟩)))⟩

theorem aux_sym_1628 : AuxNs5739 := by
  intro hS hPf h_step_3640 h_step_42688 h_step_47925 h_step_31726 h_step_50902 h_step_33599 h_step_26613 h_step_50109 h_step_31590 h_step_5589 h_step_51783 h_step_50499 h_step_39404 h_step_31007 h_step_15772
    h_step_37756 h_step_16401 h_step_4260 hL2 h_step_26476 h_step_10802 N ℓ a h_step_35232 k T hT S aux_sym_9862 h_step_39148 f h_step_20863 aux_sym_706 h hℓ₁ J aux_sym_5952 hInt
  exact eq_zero_of_linear_map_complex_lem_2 hS hPf h_step_42688 h_step_5589 h_step_51783 h_step_50499 h_step_31007 h_step_15772 h_step_37756 h_step_16401 h_step_4260 hL2 h_step_26476 h_step_10802 T hT f h hℓ₁
    J aux_sym_5952 (N - 0) 0 S rfl aux_sym_9862 h_step_39148 h_step_20863 aux_sym_706 hInt (of_tendsto_filter_lem_10 T hT S)

end

end aux_sym_2662.F.MvpolyMatrixNs47

namespace aux_sym_2662.F

theorem aux_lem_1730 : AuxNs5739 := MvpolyMatrixNs47.aux_sym_1628

end aux_sym_2662.F
