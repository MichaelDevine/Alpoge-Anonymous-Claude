import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

section Deriv

variable {r p N : ℕ}

def tensorLiouvilleDef_190 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem tensor_liouville_prop_lem_166 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (tensorLiouvilleDef_190 v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem tensor_liouville_prop_lem_180 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((tensorLiouvilleDef_190 v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tensor_liouville_prop_lem_166 ih v

def tensorLiouvilleDef_182 (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := IsCoreArithmeticLtPred56 j
  map_add' := by
    intro a b; funext i; simp only [IsCoreArithmeticLtPred56, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [IsCoreArithmeticLtPred56, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def tensorLiouvilleDef_26 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ tensorLiouvilleDef_182 j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem tensor_liouville_eq_lem_468 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    tensorLiouvilleDef_26 A j w = (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 j (A w.2.2))) := rfl

theorem tensor_liouville_prop_lem_46 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : CoreArithmeticNs818 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (core_arithmetic_eq_lem_15176 : tensorLiouvilleDef_26 A j v = v) : CoreArithmeticNs818 A j (tensorLiouvilleDef_190 v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ tensorLiouvilleDef_26 A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (tensorLiouvilleDef_26 (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (tensorLiouvilleDef_26 (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (tensorLiouvilleDef_26 A j y) := hc.eventually hh.eventually_analyticAt
  unfold CoreArithmeticNs818
  filter_upwards [e', ha] with y hy hay
  simp only [tensorLiouvilleDef_190]
  rw [hy, fderiv_comp y hay.differentiableAt (tensorLiouvilleDef_26 A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, core_arithmetic_eq_lem_15176]
  rfl

theorem tensor_liouville_prop_lem_86 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : CoreArithmeticNs818 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (core_arithmetic_eq_lem_15176 : tensorLiouvilleDef_26 A j v = v) (i : ℕ) :
    CoreArithmeticNs818 A j ((tensorLiouvilleDef_190 v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tensor_liouville_prop_lem_46 (tensor_liouville_prop_lem_180 hh v i) ih v core_arithmetic_eq_lem_15176

theorem deriv_eq_of_diff_lem_58 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = tensorLiouvilleDef_190 v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def convexMeasureDef_662 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (tensorLiouvilleDef_190 v)^[i] h (u • v)

theorem deriv_eq_lem_126 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (convexMeasureDef_662 v h i) =ᶠ[𝓝 0] convexMeasureDef_662 v h (i + 1) := by
  filter_upwards [deriv_eq_of_diff_lem_58 (tensor_liouville_prop_lem_180 hh v i) v] with u hu
  show deriv (fun u => (tensorLiouvilleDef_190 v)^[i] h (u • v)) u = (tensorLiouvilleDef_190 v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem tensor_liouville_eq_lem_546 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    convexMeasureDef_662 v h i =ᶠ[𝓝 0] iteratedDeriv i (convexMeasureDef_662 v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (deriv_eq_lem_126 hh v i).symm.trans ih.deriv

theorem tensor_liouville_eq_lem_172 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : convexMeasureDef_662 v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    convexMeasureDef_662 v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (deriv_eq_lem_126 hh v (i + k)).symm.trans this

theorem tensor_liouville_exists_lem_38 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (coeff_ne_zero_of_val_lem : ¬ convexMeasureDef_662 v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, convexMeasureDef_662 v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply coeff_ne_zero_of_val_lem
  have hg : AnalyticAt ℂ (convexMeasureDef_662 v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, h_eq_hyp_5188⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (convexMeasureDef_662 v h 0) 0 = 0 := fun n =>
    ((tensor_liouville_eq_lem_546 hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz h_eq_hyp_5188.differentiableOn]
  simp [hd]

end Deriv

section CoreArithmeticNs502

variable {N : ℕ}

theorem tensor_liouville_exists_lem_26 (j : ℕ) (i : Fin N) : coreArithmeticDef_1900 N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem wittSubspaceDef_454 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (coreArithmeticDef_1900 N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (coreArithmeticDef_1900 N j) = A.symm (coreArithmeticDef_1900 N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (IsCoreArithmeticLtPred56 j (A' t)) = A.symm (IsCoreArithmeticLtPred56 j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - coreArithmeticDef_1900 N s with core_arithmetic_eq_lem_15176
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [core_arithmetic_eq_lem_15176, tensor_liouville_exists_lem_26, hc0]
  have h_step_hyp_58714 : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [core_arithmetic_eq_lem_15176, tensor_liouville_exists_lem_26, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have h_eq_hyp_4702 : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_eq_hyp_4702, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_eq_hyp_4702, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let h_eq_hyp_6944 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have h_exp_hyp_50 : ∀ u, h_eq_hyp_6944 u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, h_eq_hyp_6944 (IsCoreArithmeticLtPred56 j u) = IsCoreArithmeticLtPred56 j (h_eq_hyp_6944 u) := by
    intro j hj u; funext i
    simp only [h_exp_hyp_50, IsCoreArithmeticLtPred56, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [h_step_hyp_58714 i (by omega)]; ring
    · rfl
  refine ⟨A.trans h_eq_hyp_6944.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_exp_hyp_50]
    have : coreArithmeticDef_1900 N s ⟨s, hs⟩ = 1 := by simp [tensor_liouville_exists_lem_26]
    rw [this, one_smul, core_arithmetic_eq_lem_15176, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_exp_hyp_50]
    have : coreArithmeticDef_1900 N j ⟨s, hs⟩ = 0 := by simp [tensor_liouville_exists_lem_26]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end CoreArithmeticNs502

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem finish (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_47394 : TendstoStruct4) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop)
    {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear T S) (h_exists_hyp_322 : Base T S) (h_step_hyp_20566 : IsCoreArithmeticPropPred16 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : CoreArithmeticNs818 A s Φ) (hz : ArtinGaloisNs2186 S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (coeff_ne_zero_of_val_lem : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ TowerConstants T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with abs_sum_le_lem_246
  have h_step_hyp_45128 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [abs_sum_le_lem_246, Prod.smul_mk]
  have hgl : ∀ k : ℕ, convexMeasureDef_662 v0 Φ k = fun u => (tensorLiouvilleDef_190 v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [convexMeasureDef_662, h_step_hyp_45128]
  have hne' : ¬ convexMeasureDef_662 v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using coeff_ne_zero_of_val_lem
  have h_eq_hyp_4412 : IsCoreArithmeticLtPred56 s (A w) = A w := by
    funext i; simp only [IsCoreArithmeticLtPred56]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have h_step_hyp_25874 : tensorLiouvilleDef_26 (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [tensor_liouville_eq_lem_468]; simp [abs_sum_le_lem_246, h_eq_hyp_4412]
  obtain ⟨d, hd⟩ := tensor_liouville_exists_lem_38 hΦ v0 hne'
  have core_arithmetic_exists_lem_828 : (tensorLiouvilleDef_190 v0)^[d] Φ 0 ≠ 0 := by simpa [convexMeasureDef_662] using hd
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 (0 : π.W N), (tensorLiouvilleDef_190 v0)^[d] Φ y ≠ 0 :=
    (tensor_liouville_prop_lem_180 hΦ v0 d).continuousAt.eventually_ne core_arithmetic_exists_lem_828
  have h_mem_hyp_1824 := h_step_hyp_48258 N ℓ T hT S π _ h_exists_hyp_322 h_step_hyp_20566.2.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  let F : Fin d → ArtinGaloisNs56 N ℓ := fun i m => (S m).filter (fun x =>
    (tensorLiouvilleDef_190 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (tensorLiouvilleDef_190 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, h_mem_hyp_1824] with m hm1 matrix_linear_eq_zero_lem_508 x hx
    have h1 := hm1 x hx
    have h2 := (matrix_linear_eq_zero_lem_508 x hx).self_of_nhds
    have hex : ∃ k, (tensorLiouvilleDef_190 v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have core_arithmetic_exists_lem_758 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have abs_exists_lem_270 : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, h_step_hyp_29132, h_step_hyp_7138⟩ := h_step_hyp_47394 (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', h_step_hyp_7554, h_step_hyp_47412, h_step_hyp_47856⟩ := wittSubspaceDef_454 A s hs w hw0 hw1
  have h_step_hyp_8544 : ArtinGaloisNs2186 S' (fun m x => (tensorLiouvilleDef_190 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (tensorLiouvilleDef_190 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_hyp_7138 m hx)).2
  have h_step_hyp_36632 : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, CoreArithmeticNs818 A' j f ↔ CoreArithmeticNs818 A j f := by
    intro j hj f; unfold CoreArithmeticNs818; simp only [h_step_hyp_47856 j hj]
  refine ⟨S', hsub, h_step_hyp_29132, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (tensorLiouvilleDef_190 v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => core_arithmetic_prop_lem_3008 (h_step_hyp_20566.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_20566.2.2 ⟨j, hj⟩
    refine ⟨h1, (h_step_hyp_36632 j hj.le _).2 h2, ?_, ?_⟩
    · rw [h_step_hyp_47412 j hj]; exact h3
    · rw [h_step_hyp_47412 j hj]; exact core_arithmetic_prop_lem_3008 h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨tensor_liouville_prop_lem_180 hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, h_step_hyp_36632 s le_rfl]
      exact tensor_liouville_prop_lem_86 hΦ hD v0 h_step_hyp_25874 i
    · rw [hjs, h_step_hyp_7554]
      intro h0
      have h_deriv_hyp_28 : convexMeasureDef_662 v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (tensor_liouville_eq_lem_172 hΦ v0      i h_deriv_hyp_28 (d - i)).self_of_nhds
      have coreArithmeticDef_2274 : (i : ℕ) + (d - i) = d := by omega
      rw [coreArithmeticDef_2274] at this
      exact hd this
    · rw [hjs, h_step_hyp_7554]
      refine h_step_hyp_8544.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem tensor_liouville_eq_lem_242 (a b : ℂ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_add]; ring_nf

theorem tensor_liouville_ne_zero_lem_10 (a : ℂ) : complexAnalyticDef_42 a ≠ 0 := Complex.exp_ne_zero _

theorem exp_norm_eq_lem_24 (a b : ℂ) : complexAnalyticDef_42 (a - b) = complexAnalyticDef_42 a / complexAnalyticDef_42 b := by
  rw [eq_div_iff (tensor_liouville_ne_zero_lem_10 b), ← tensor_liouville_eq_lem_242, sub_add_cancel]

theorem exp_norm_eq_lem_42 (a : ℂ) : ‖complexAnalyticDef_42 a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold complexAnalyticDef_42; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem matrix_linear_exists_lem_122 (n : ℕ) (a : ℂ) : complexAnalyticDef_42 ((n : ℂ) * a) = complexAnalyticDef_42 a ^ n := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_nat_mul]; ring_nf

theorem sum_prod_eq_lem_26 {ι : Type} (s : Finset ι) (f : ι → ℂ) : complexAnalyticDef_42 (∑ i ∈ s, f i) = ∏ i ∈ s, complexAnalyticDef_42 (f i) := by
  unfold complexAnalyticDef_42; rw [Finset.mul_sum, Complex.exp_sum]

theorem abs_lt_lem_478 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem tensor_liouville_ne_zero_lem_24 {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem tensor_liouville_ne_zero_lem_8 {ι : Type} [Fintype ι] {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [abs_lt_lem_478]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (core_arithmetic_eq_lem_15176 i)

theorem norm_prod_eq_lem_4 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [abs_lt_lem_478, norm_prod]; simp [norm_pow]

theorem matrix_linear_eq_lem_2530 {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [abs_lt_lem_478, abs_lt_lem_478, abs_lt_lem_478, ← Finset.prod_mul_distrib]; simp [mul_pow]

def deg_ne_lem {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem convex_measure_eq_lem_3452 {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : deg_ne_lem α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem tensor_liouville_eq_lem_358 {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ deg_ne_lem α * mono v α := by
  rw [abs_lt_lem_478, abs_lt_lem_478, convex_measure_eq_lem_3452, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem sum_eq_lem_1894 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.nu_2 m E) β = mono (π.c m) β * complexAnalyticDef_42 (∑ i, ((ackermannBound π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.nu_2 m E = fun j => π.c m j * complexAnalyticDef_42 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, matrix_linear_eq_lem_2530]
  congr 1
  rw [abs_lt_lem_478]
  simp only [← matrix_linear_exists_lem_122, ← sum_prod_eq_lem_26]
  congr 1
  unfold ackermannBound
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_eq_of_abs_lem_4 {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) PolynomialRingsNs2228 atTop) :
    Tendsto f PolynomialRingsNs2228 atTop ∨ Tendsto (fun m => -f m) PolynomialRingsNs2228 atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem polynomial_rings_eventually_lem_18 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : CoreArithmeticStruct102 α}
    (hB : ContainsSpecialLinear T S) : ∀ᶠ m in PolynomialRingsNs2228, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem tensor_liouville_not_of_cont_tendsto_lem (h_step_hyp_48258 : IsTendstoEventuallyPred4) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ}
    {π : ConvexMeasureNs1122 ℓ} (hB : ContainsSpecialLinear T S) (h_exists_hyp_322 : Base T S) (hA : ConvexMeasureNs1540 T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : ArtinGaloisNs2186 S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have h_mem_hyp_1824 := h_step_hyp_48258 N ℓ T hT S π _ h_exists_hyp_322 hA matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((h_mem_hyp_1824.and hz).and (polynomial_rings_eventually_lem_18 hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendsto_eq_lem_34 {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f PolynomialRingsNs2228 (𝓝 0)) (hg : Tendsto g PolynomialRingsNs2228 (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) PolynomialRingsNs2228 (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def tendstoDef_10 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0)) : ConvexMeasureNs1122 ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  coprime_ne_zero_lem_8 := π.coprime_ne_zero_lem_8
  tendsto_eventually_lem_16 := tendsto_eq_lem_34 _ _ π.tendsto_eventually_lem_16 hμ

theorem tensor_liouville_eq_of_tendsto_lem_24 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0)) :
    (tendstoDef_10 π k μ hμ).nu_2 = π.nu_2 := rfl

theorem tensor_liouville_prop_of_tendsto_lem_10 {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0)) (h : ConvexMeasureNs1540 T π S) : ConvexMeasureNs1540 T (tendstoDef_10 π k μ hμ) S := h

def tensorLiouvilleDef_156 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : ConvexMeasureNs1122 ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  coprime_ne_zero_lem_8 := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.coprime_ne_zero_lem_8 m i
    · simp only [Fin.append_right]; exact hc m i
  tendsto_eventually_lem_16 := π.tendsto_eventually_lem_16

theorem sum_eq_lem_1690 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (tensorLiouvilleDef_156 π k c' κ' hc).nu_2 m E =
      Fin.append (π.nu_2 m E) (fun i => c' m i * complexAnalyticDef_42 (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_156, Fin.append_left]
  · simp [ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_156, Fin.append_right]

theorem tensor_liouville_prop_of_norm_sum_lem {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : ConvexMeasureNs1540 T π S)
    (hn : ∀ C : ℝ, ArtinGaloisNs2186 S (fun m x => ∀ i,
      ‖c' m i * complexAnalyticDef_42 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    ConvexMeasureNs1540 T (tensorLiouvilleDef_156 π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [sum_eq_lem_1690]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def IsMatrixLinearExistsPred212 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def IsWittSubspaceLtPred2 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem tensor_liouville_eq_lem_948 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : IsMatrixLinearExistsPred212 s (IsWittSubspaceLtPred2 s c) = c := by
  funext k; simp [IsMatrixLinearExistsPred212, IsWittSubspaceLtPred2]

theorem tensor_liouville_le_lem_44 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : IsWittSubspaceLtPred2 s (IsMatrixLinearExistsPred212 s u) = IsCoreArithmeticLtPred56 s u := by
  funext i; simp only [IsWittSubspaceLtPred2, IsMatrixLinearExistsPred212, IsCoreArithmeticLtPred56]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem tensor_liouville_eq_lem_502 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : IsMatrixLinearExistsPred212 s (IsCoreArithmeticLtPred56 s u) = IsMatrixLinearExistsPred212 s u := by
  funext k; simp [IsMatrixLinearExistsPred212, IsCoreArithmeticLtPred56]

theorem tensor_liouville_eq_zero_lem_44 (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : IsMatrixLinearExistsPred212 s (a • u) = a • IsMatrixLinearExistsPred212 s u := rfl

theorem tensor_liouville_eq_zero_lem_34 (s : ℕ) {N : ℕ} : IsMatrixLinearExistsPred212 s (0 : Fin N → ℂ) = 0 := rfl

def tensorLiouvilleDef_102 (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := IsMatrixLinearExistsPred212 s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def polynomialRingsDef_1154 (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := IsWittSubspaceLtPred2 s
  map_add' := by intro a b; funext i; simp only [IsWittSubspaceLtPred2, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [IsWittSubspaceLtPred2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem linear_recurrence_prop_lem_114 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem tensor_liouville_eq_lem_566 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [abs_lt_lem_478]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem tensor_liouville_prop_lem_198 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def polynomial_rings_eq_lem_1898 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def IsTendstoEqPred18 {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => polynomial_rings_eq_lem_1898 u m β' - polynomial_rings_eq_lem_1898 u m β) PolynomialRingsNs2228 atTop

theorem tensor_liouville_eq_lem_320 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    polynomial_rings_eq_lem_1898 u m (a + b) = polynomial_rings_eq_lem_1898 u m a + polynomial_rings_eq_lem_1898 u m b := by
  simp [polynomial_rings_eq_lem_1898, add_mul, Finset.sum_add_distrib]

theorem tendsto_abs_sum_ne_zero_lem {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : polynomial_rings_eq_lem_1898 u m 0 = 0 := by simp [polynomial_rings_eq_lem_1898]

theorem tensor_liouville_prop_of_tendsto_abs_lem {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) PolynomialRingsNs2228 atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (IsTendstoEqPred18 u) where
  trichotomous a b hab hba := by
    by_contra coeff_ne_zero_of_val_lem
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply coeff_ne_zero_of_val_lem; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => polynomial_rings_eq_lem_1898 u m b - polynomial_rings_eq_lem_1898 u m a := by
      funext m; simp [γ, polynomial_rings_eq_lem_1898, sub_mul, Finset.sum_sub_distrib]
    rcases tendsto_eq_of_abs_lem_4 (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold IsTendstoEqPred18
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold IsTendstoEqPred18 at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) PolynomialRingsNs2228 h
  trans a b c h1 h2 := by
    unfold IsTendstoEqPred18 at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 matrix_linear_eq_zero_lem_508
    linarith

theorem tensor_liouville_prop_lem_22 {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : IsTendstoEqPred18 u a b) : IsTendstoEqPred18 u (a + c) (b + c) := by
  unfold IsTendstoEqPred18 at *
  refine h.congr fun m => ?_
  rw [tensor_liouville_eq_lem_320, tensor_liouville_eq_lem_320]; ring

theorem tensor_liouville_prop_of_tendsto_log_lem {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop)
    (diff_on_diff_exists_lem_8 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    IsTendstoEqPred18 u 0 b := by
  unfold IsTendstoEqPred18
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' PolynomialRingsNs2228 ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [diff_on_diff_exists_lem_8, hT.eventually_ge_atTop 1] with m hm val_fld_5822
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (T m) := Real.log_nonneg val_fld_5822
  rw [tendsto_abs_sum_ne_zero_lem, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (h_ne_zero_hyp_608.trans (hm j))
  have h1 : (b ideal_zmod_eventually_lem : ℝ) * u m ideal_zmod_eventually_lem ≤ polynomial_rings_eq_lem_1898 u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ ideal_zmod_eventually_lem)
  have h2 : (1 : ℝ) ≤ b ideal_zmod_eventually_lem := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m ideal_zmod_eventually_lem ≤ (b ideal_zmod_eventually_lem : ℝ) * u m ideal_zmod_eventually_lem := by nlinarith [hm ideal_zmod_eventually_lem]
  linarith [hm ideal_zmod_eventually_lem]

theorem tendsto_norm_ne_zero_lem {ℓ : ℕ} (ρ : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.nu_2 m E j ≠ 0 :=
  mul_ne_zero (ρ.coprime_ne_zero_lem_8 m j) (tensor_liouville_ne_zero_lem_10 _)

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem norm_eq_of_tendsto_lem {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.tendstoDef_20 b hb val_fld_4140).nu_2 m E j‖ = ‖π.nu_2 m E j‖ / ‖b m j‖ := by
  simp only [ConvexMeasureNs1122.nu_2, ConvexMeasureNs1122.tendstoDef_20, norm_mul, norm_div]; ring

theorem tensor_liouville_eq_of_tendsto_lem_16 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.tendstoDef_20 b hb val_fld_4140).lam m (Fin.natAdd π.r j) * (π.tendstoDef_20 b hb val_fld_4140).nu_2 m E j = π.nu_2 m E j := by
  simp only [ConvexMeasureNs1122.nu_2, ConvexMeasureNs1122.tendstoDef_20, Fin.append_right]
  field_simp [hb m j]

theorem tensor_liouville_eq_of_tendsto_lem_22 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.tendstoDef_20 b hb val_fld_4140).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [ConvexMeasureNs1122.tendstoDef_20, Fin.append_left]

theorem mvpolyPolyDegDef (val_fld_2760 : MatrixLinearNs1124) (h_step_hyp_25196 : IsTendstoNormEventuallyPred2) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear T S) (hA : ConvexMeasureNs1540 T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : CoreArithmeticNs818 A s Φ) :
    ∃ (ρ : ConvexMeasureNs1122 ℓ) (h_mem_hyp_1050 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), CoreArithmeticLawsNs ρ π ∧ ConvexMeasureNs1540 T ρ S ∧
      AnalyticAt ℂ h_mem_hyp_1050 0 ∧ CoreArithmeticNs818 A s h_mem_hyp_1050 ∧ (∀ m y, h_mem_hyp_1050 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in PolynomialRingsNs2228, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu_2 m (x0 m).2 j‖|) PolynomialRingsNs2228 atTop := by
  classical
  have coeff_ne_zero_of_val_lem := polynomial_rings_eventually_lem_18 hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in PolynomialRingsNs2228, x0 m ∈ S m := coeff_ne_zero_of_val_lem.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.nu_2 m (x0 m).2 j‖
  obtain ⟨sh, h_step_hyp_27450, h_le_hyp_6204, h_step_hyp_24448⟩ := val_fld_2760 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b PolynomialRingsNs2228 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_step_hyp_27450 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have h_le_hyp_12640 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [h_le_hyp_6204, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨val_fld_4140, h_step_hyp_9436, h_step_hyp_52602⟩ := h_step_hyp_25196 N ℓ T hT S π b hb hbt h_le_hyp_12640
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.tendstoDef_20 b hb val_fld_4140).nu_2 m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [norm_eq_of_tendsto_lem, hnb, Real.log_div (norm_ne_zero_iff.mpr (tendsto_norm_ne_zero_lem π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h_step_hyp_49946 : ((fun i => (0 : (π.tendstoDef_20 b hb val_fld_4140).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.tendstoDef_20 b hb val_fld_4140).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.tendstoDef_20 b hb val_fld_4140).W N).2.1 j, (0 : (π.tendstoDef_20 b hb val_fld_4140).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.tendstoDef_20 b hb val_fld_4140, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, h_step_hyp_9436, h_step_hyp_52602 hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.tendstoDef_20 b hb val_fld_4140).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (tensor_liouville_prop_lem_198 fun i => ?_) (AnalyticAt.prod (tensor_liouville_prop_lem_198 fun j => ?_) ?_)
      · exact linear_recurrence_prop_lem_114 (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (linear_recurrence_prop_lem_114 (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (linear_recurrence_prop_lem_114 (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact linear_recurrence_prop_lem_114 (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h_step_hyp_49946
  ·
    have hc : Tendsto (fun w : (π.tendstoDef_20 b hb val_fld_4140).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.tendstoDef_20 b hb val_fld_4140).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h_step_hyp_49946] at this
    have := hc.eventually hD
    unfold CoreArithmeticNs818
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [ConvexMeasureNs1122.arg]
    congr 1
    refine Prod.ext (funext fun i => tensor_liouville_eq_of_tendsto_lem_22 π b hb val_fld_4140 m i) (Prod.ext (funext fun j => ?_) rfl)
    exact tensor_liouville_eq_of_tendsto_lem_16 π b hb val_fld_4140 m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.tendstoDef_20 b hb val_fld_4140).nu_2 m (x0 m).2 j‖|) PolynomialRingsNs2228 atTop
    simp only [hu]
    exact h_step_hyp_24448 γ hγ

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem matrix_linear_prop_of_matrix_lem (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_46740 : IsComplexAnalyticExistsPred6) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop)
    {S : ArtinGaloisNs56 N ℓ} {ρ : ConvexMeasureNs1122 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {h_mem_hyp_1050 : ρ.W N → ℂ}
    (h_exists_hyp_322 : Base T S) (hA : ConvexMeasureNs1540 T ρ S) (hΦ : AnalyticAt ℂ h_mem_hyp_1050 0) (hD : CoreArithmeticNs818 A s h_mem_hyp_1050)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in PolynomialRingsNs2228, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu_2 m (x0 m).2 j‖|) PolynomialRingsNs2228 atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp PolynomialRingsNs2228 (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (ackermannBound ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x, h_mem_hyp_1050 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (IsMatrixLinearExistsPred212 s (A y.1)) q.1 * mono (ρ.nu_2 m y.2) q.2 *
            U q (ρ.lam m, lp m, IsMatrixLinearExistsPred212 s (A y.1), ρ.nu_2 m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.nu_2 m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (IsTendstoEqPred18 u) := tensor_liouville_prop_of_tendsto_abs_lem (u := u) hγ
  have h_log_hyp_118 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.nu_2 m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.nu_2 m (x0 m).2 j‖ := norm_pos_iff.mpr (tendsto_norm_ne_zero_lem ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have witt_subspace_eq_zero_lem_174 : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → IsTendstoEqPred18 u 0 β := fun β hβ => tensor_liouville_prop_of_tendsto_log_lem hT h_log_hyp_118 hβ
  have matrix_linear_le_lem_250 : ∀ a b c : Fin ρ.p →₀ ℕ, IsTendstoEqPred18 u a b → IsTendstoEqPred18 u (a + c) (b + c) :=
    fun a b c h => tensor_liouville_prop_lem_22 c h
  obtain ⟨r', β, β', h_lt_hyp_1854, hrep⟩ :=
    h_step_hyp_46740 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (IsTendstoEqPred18 u) hlt matrix_linear_le_lem_250 witt_subspace_eq_zero_lem_174 ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.nu_2 m (x0 m).2) (β i) / mono (ρ.nu_2 m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.nu_2 m (x0 m).2) γ‖ = Real.exp (-polynomial_rings_eq_lem_1898 u m γ) := by
    intro m γ
    rw [norm_prod_eq_lem_4, polynomial_rings_eq_lem_1898, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.nu_2 m (x0 m).2 j‖ := norm_pos_iff.mpr (tendsto_norm_ne_zero_lem ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.nu_2 m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have combinatorics_graph_ne_zero_lem_98 : Tendsto lp PolynomialRingsNs2228 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(polynomial_rings_eq_lem_1898 u m (β i) - polynomial_rings_eq_lem_1898 u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_lt_hyp_1854 i).1
  have hrel : ∀ m E i, mono (ρ.nu_2 m E) (β i) = lp m i * mono (ρ.nu_2 m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [sum_eq_lem_1894]
    rw [(h_lt_hyp_1854 i).2]
    have h1 := tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) (β' i)
    have h2 := tensor_liouville_ne_zero_lem_10 (∑ l, ((ackermannBound ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => h_mem_hyp_1050 (z.1, z.2.2, A.symm (IsWittSubspaceLtPred2 s z.2.1))
  have hp0 : IsWittSubspaceLtPred2 s (0 : Fin (N - s) → ℂ) = 0 := (polynomialRingsDef_1154 s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (linear_recurrence_prop_lem_114 (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ polynomialRingsDef_1154 s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (IsWittSubspaceLtPred2 s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hrep Ψ hΨ
  let h_eq_hyp_3556 := tendstoDef_10 ρ r' lp combinatorics_graph_ne_zero_lem_98
  have hA2 : ConvexMeasureNs1540 T h_eq_hyp_3556 S := hA
  let ArtinGaloisNs2428 := h_eq_hyp_3556.W N
  let abelianHeightsDef_72 : ArtinGaloisNs2428 → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      IsMatrixLinearExistsPred212 s (A w.2.2), w.2.1)
  have h_step_hyp_58444 : Tendsto abelianHeightsDef_72 (𝓝 0) (𝓝 0) := by
    have hcont : Continuous abelianHeightsDef_72 := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : abelianHeightsDef_72 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show IsMatrixLinearExistsPred212 s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have h_step_hyp_9322 := h_step_hyp_48258 N ℓ T hT S ρ _ h_exists_hyp_322 hA hD
  have h_le_hyp_5894 := h_step_hyp_48258 N ℓ T hT S h_eq_hyp_3556 _ h_exists_hyp_322 hA2 (h_step_hyp_58444.eventually matrix_linear_eq_of_mvpoly_poly_lem_12)
  refine ⟨r', lp, combinatorics_graph_ne_zero_lem_98, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [h_step_hyp_9322, h_le_hyp_5894] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : abelianHeightsDef_72 (h_eq_hyp_3556.arg m y) = (ρ.lam m, lp m, IsMatrixLinearExistsPred212 s (A y.1), ρ.nu_2 m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have h_eq_hyp_7082 := hy2 (hrel m y.2)
  rw [hy1]
  change h_mem_hyp_1050 (ρ.lam m, ρ.nu_2 m y.2, A.symm (IsCoreArithmeticLtPred56 s (A y.1))) = _
  rw [← tensor_liouville_le_lem_44]
  exact h_eq_hyp_7082

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem compact_tendsto_exists_of_norm_lem (f : ℕ → ℂ) (h : ∀ᶠ m in PolynomialRingsNs2228, ‖f m‖ ≤ 1) : ∃ c, Tendsto f PolynomialRingsNs2228 (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem exp_eventually_of_tendsto_lem {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) (C : ℝ) :
    ∀ᶠ m in PolynomialRingsNs2228, Real.exp (-MatrixLinearNs1324 T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, MatrixLinearNs1324]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem card_sum_mem_lem_10 {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem sum_eq_lem_82 {ℓ : ℕ} (h_mem_hyp_2270 h_le_hyp_9606 : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((h_mem_hyp_2270 - h_le_hyp_9606) l : ℚ) : ℂ) * E l = ∑ l, ((h_mem_hyp_2270 l : ℚ) : ℂ) * E l - ∑ l, ((h_le_hyp_9606 l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem sum_eq_lem_960 {ℓ : ℕ} (ρ : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β h_ne_zero_hyp_1158 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) h_ne_zero_hyp_1158) *
        complexAnalyticDef_42 (∑ l, (((ackermannBound ρ.κ β - ackermannBound ρ.κ h_ne_zero_hyp_1158) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.nu_2 m E) β / (a0 * mono (ρ.nu_2 m E) h_ne_zero_hyp_1158) := by
  rw [sum_eq_lem_82, exp_norm_eq_lem_24, sum_eq_lem_1894, sum_eq_lem_1894]
  have h1 := tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) h_ne_zero_hyp_1158
  have h2 := tensor_liouville_ne_zero_lem_10 (∑ i, ((ackermannBound ρ.κ h_ne_zero_hyp_1158 i : ℚ) : ℂ) * E i)
  field_simp

theorem tensor_liouville_prop_of_exp_norm_lem {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} (ρ : ConvexMeasureNs1122 ℓ) (α α0 : ℕ → ℂ)
    (β h_ne_zero_hyp_1158 : Fin ρ.p →₀ ℕ) (hk : ackermannBound ρ.κ β ≠ ackermannBound ρ.κ h_ne_zero_hyp_1158) (hα : ∀ᶠ m in PolynomialRingsNs2228, α m ≠ 0)
    (hα0 : ∀ᶠ m in PolynomialRingsNs2228, α0 m ≠ 0)
    (h1 : ArtinGaloisNs2186 S (fun m x => ‖α m‖ * ‖mono (ρ.nu_2 m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.nu_2 m x.2) h_ne_zero_hyp_1158‖))
    (h2 : ArtinGaloisNs2186 S (fun m x => Real.exp (-MatrixLinearNs1324 T m) * (‖α0 m‖ * ‖mono (ρ.nu_2 m x.2) h_ne_zero_hyp_1158‖) ≤
      ‖α m‖ * ‖mono (ρ.nu_2 m x.2) β‖)) : IsAbsSumEventuallyPred T S := by
  refine ⟨ackermannBound ρ.κ β - ackermannBound ρ.κ h_ne_zero_hyp_1158, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 matrix_linear_eq_zero_lem_508
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) h_ne_zero_hyp_1158‖ with hK0
  have h_lt_hyp_1914 : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) β))
  have h_lt_hyp_152 : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) h_ne_zero_hyp_1158))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.nu_2 m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((ackermannBound ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [sum_eq_lem_1894, norm_mul, exp_norm_eq_lem_42, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.nu_2 m x.2) h_ne_zero_hyp_1158‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((ackermannBound ρ.κ h_ne_zero_hyp_1158 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [sum_eq_lem_1894, norm_mul, exp_norm_eq_lem_42, hK0]; ring
  have h_eq_hyp_9102 := hm1 x hx
  have h_eq_hyp_8646 := matrix_linear_eq_zero_lem_508 x hx
  rw [e1, e0] at h_eq_hyp_9102 h_eq_hyp_8646
  set D1 := (∑ i, ((ackermannBound ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set CoreArithmeticNs646 := (∑ i, ((ackermannBound ρ.κ h_ne_zero_hyp_1158 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((ackermannBound ρ.κ β - ackermannBound ρ.κ h_ne_zero_hyp_1158) i : ℚ) : ℂ) * x.2 i).im = D1 - CoreArithmeticNs646 := by
    rw [sum_eq_lem_82, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos h_lt_hyp_1914 (Real.exp_pos _)) h_eq_hyp_9102
  have sqrtNormIntegralDef := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos h_lt_hyp_152 (Real.exp_pos _))) h_eq_hyp_8646
  rw [Real.log_mul h_lt_hyp_1914.ne' (Real.exp_pos _).ne', Real.log_mul h_lt_hyp_152.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos h_lt_hyp_152 (Real.exp_pos _)).ne',
    Real.log_mul h_lt_hyp_152.ne' (Real.exp_pos _).ne', Real.log_mul h_lt_hyp_1914.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at sqrtNormIntegralDef
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h_eq_hyp_1858 : 0 < 2 * Real.pi := by linarith
  have h_step_hyp_54720 : 0 ≤ MatrixLinearNs1324 T m := by unfold MatrixLinearNs1324; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ h_eq_hyp_1858.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - CoreArithmeticNs646 - c := by nlinarith
  have h4 : (D1 - CoreArithmeticNs646 - c) * (2 * Real.pi) ≤ MatrixLinearNs1324 T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem tensor_liouville_prop_of_tendsto_lem_20 (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_47394 : TendstoStruct4) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop)
    {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear T S) (h_exists_hyp_322 : Base T S) (h_step_hyp_20566 : IsCoreArithmeticPropPred16 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : CoreArithmeticNs818 A s Φ) (hz : ArtinGaloisNs2186 S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (artinGaloisDef_144 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ artinGaloisDef_144, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (artinGaloisDef_144 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ artinGaloisDef_144, st q ≠ 0)
    (h_step_hyp_45128 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) = ∑ q ∈ artinGaloisDef_144, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ TowerConstants T S' (s + 1) := by
  classical
  let h_ne_zero_hyp_2008 := artinGaloisDef_144.filter (fun q => st q ≠ 0)
  have hAst : h_ne_zero_hyp_2008.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := h_ne_zero_hyp_2008.inf' hAst (fun q => deg_ne_lem q.1)
  have h_le_hyp_7622 : ∀ q ∈ artinGaloisDef_144, st q ≠ 0 → d ≤ deg_ne_lem q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, h_step_hyp_38514, h_step_hyp_59838⟩ := Finset.exists_mem_eq_inf' hAst (fun q => deg_ne_lem q.1)
  have h_mem_hyp_138 : qs ∈ artinGaloisDef_144 := (Finset.mem_filter.mp h_step_hyp_38514).1
  have h_ne_zero_hyp_1066 : st qs ≠ 0 := (Finset.mem_filter.mp h_step_hyp_38514).2
  let ArtinGaloisNs220 := artinGaloisDef_144.filter (fun q => deg_ne_lem q.1 = d)
  have h_mem_hyp_1674 : qs ∈ ArtinGaloisNs220 := Finset.mem_filter.mpr ⟨h_mem_hyp_138, h_step_hyp_59838.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ ArtinGaloisNs220, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs h_mem_hyp_1674] at h1
    · rw [if_pos rfl] at h1; exact h_ne_zero_hyp_1066 h1
    · intro q hq coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro he
      exact coeff_ne_zero_of_val_lem (hinj (Finset.mem_filter.mp hq).1 h_mem_hyp_138 he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ ArtinGaloisNs220, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ artinGaloisDef_144, st q * u ^ (deg_ne_lem q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) = u ^ d * h c u := by
    intro c u
    rw [h_step_hyp_45128, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [tensor_liouville_eq_lem_358]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := h_le_hyp_7622 q hq hs0
      have : u ^ deg_ne_lem q.1 = u ^ d * u ^ (deg_ne_lem q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have infPlaceFinPlaceDiscrDef : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases polynomial_rings_eq_lem_774 : deg_ne_lem q.1 = d
    · rw [if_pos polynomial_rings_eq_lem_774, polynomial_rings_eq_lem_774, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg polynomial_rings_eq_lem_774]
      by_cases hlt : deg_ne_lem q.1 < d
      · have : st q = 0 := by
          by_contra coeff_ne_zero_of_val_lem; exact absurd (h_le_hyp_7622 q hq coeff_ne_zero_of_val_lem) (by omega)
        simp [this]
      · have : deg_ne_lem q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ artinGaloisDef_144, ContinuousAt (fun u : ℂ => st q * u ^ (deg_ne_lem q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 polynomial_rings_eq_of_mvpoly_poly_lem_560 (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum artinGaloisDef_144 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc matrix_linear_eq_of_mvpoly_poly_lem_12
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [infPlaceFinPlaceDiscrDef]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((matrix_linear_eq_of_mvpoly_poly_lem_12.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have h_step_hyp_41356 : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with core_arithmetic_exists_lem_828 | h_lt_hyp_842
  · exfalso
    obtain ⟨c, hc⟩ := h_step_hyp_41356 H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (IsWittSubspaceLtPred2 s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, infPlaceFinPlaceDiscrDef, core_arithmetic_exists_lem_828, pow_zero, one_mul]; exact hc
    exact tensor_liouville_not_of_cont_tendsto_lem h_step_hyp_48258 hT hB h_exists_hyp_322 h_step_hyp_20566.2.1 hΦ.continuousAt h0 hz
  · have polynomial_rings_eq_lem_774 : qs.1 ≠ 0 := by
      intro he
      have : deg_ne_lem qs.1 = 0 := by rw [he]; simp [deg_ne_lem]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp polynomial_rings_eq_lem_774
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have h_mvpoly_poly_ne_zero_hyp_8 : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := h_step_hyp_41356 _ h_mvpoly_poly_ne_zero_hyp_8
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have h_le_hyp_11060 : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (IsWittSubspaceLtPred2 s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [IsWittSubspaceLtPred2, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (IsWittSubspaceLtPred2 s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [IsWittSubspaceLtPred2]
      rw [dif_neg (by omega)]
    exact finish h_step_hyp_48258 h_step_hyp_47394 hT hB h_exists_hyp_322 h_step_hyp_20566 hΦ hD hz hs _ hw0 hw1 (hnz c h_le_hyp_11060)

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem artin_galois_exists_lem_20 (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_47394 : TendstoStruct4) (h_step_hyp_34502 : IsTendstoEventuallyPred10) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear T S) (h_exists_hyp_322 : Base T S)
    (h_step_hyp_20566 : IsCoreArithmeticPropPred16 T S s π A P) (hz : ArtinGaloisNs2186 S (fun m x => Φ (π.arg m x) = 0))
    {ρ : ConvexMeasureNs1122 ℓ} (h_step_hyp_40020 : CoreArithmeticLawsNs ρ π) (hA : ConvexMeasureNs1540 T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (combinatorics_graph_ne_zero_lem_98 : Tendsto lp PolynomialRingsNs2228 (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (IsMatrixLinearExistsPred212 s (A y.1)) q.1 * mono (ρ.nu_2 m y.2) q.2 *
        U q (ρ.lam m, lp m, IsMatrixLinearExistsPred212 s (A y.1), ρ.nu_2 m y.2)))
    (PolynomialRingsNs402 : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (h_subset_hyp_182 : PolynomialRingsNs402 ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (polynomial_rings_eq_lem_1442 : q0 ∈ PolynomialRingsNs402)
    (h_eq_hyp_6110 : ∀ᶠ m in PolynomialRingsNs2228, ∀ q ∈ PolynomialRingsNs402, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in PolynomialRingsNs2228, ∀ q ∈ Af, q ∉ PolynomialRingsNs402 → a q (ρ.lam m, lp m) = 0)
    (hmax : ArtinGaloisNs2186 S (fun m x => ∀ q ∈ PolynomialRingsNs402, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu_2 m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu_2 m x.2) q0.2‖))
    (h_step_hyp_47216 : ArtinGaloisNs2186 S (fun m x => ∀ q ∈ PolynomialRingsNs402, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu_2 m x.2) q.2‖ <
        Real.exp (-MatrixLinearNs1324 T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu_2 m x.2) q0.2‖))) :
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ TowerConstants T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let h_step_hyp_54868 := PolynomialRingsNs402.filter (fun q => q.2 = q0.2)
  let h_ne_hyp_22 := PolynomialRingsNs402.filter (fun q => q.2 ≠ q0.2)
  have coeff_ne_zero_of_val_lem := polynomial_rings_eventually_lem_18 hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ h_step_hyp_54868 then α q m / α q0 m else 0
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ q, ∀ᶠ m in PolynomialRingsNs2228, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ h_step_hyp_54868
    · filter_upwards [hmax, coeff_ne_zero_of_val_lem, h_eq_hyp_6110] with m hm matrix_linear_eq_zero_lem_508 prop_fld_212
      obtain ⟨x, hx⟩ := matrix_linear_eq_zero_lem_508
      have h_mem_hyp_18 := (Finset.mem_filter.mp hq).1
      have norm_le_lem_540 := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q h_mem_hyp_18
      rw [norm_le_lem_540] at h1
      have hM : 0 < ‖mono (ρ.nu_2 m x.2) q0.2‖ := norm_pos_iff.mpr (tensor_liouville_ne_zero_lem_8 (tendsto_norm_ne_zero_lem ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (compact_tendsto_exists_of_norm_lem (μ q) (supp_coeff_le_of_mvpoly_poly_lem_80 q)).choose
  have hst : ∀ q, Tendsto (μ q) PolynomialRingsNs2228 (𝓝 (st q)) := fun q => (compact_tendsto_exists_of_norm_lem (μ q) (supp_coeff_le_of_mvpoly_poly_lem_80 q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have h_step_hyp_62604 : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let matrix_linear_eq_lem_6526 : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto matrix_linear_eq_lem_6526 PolynomialRingsNs2228 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let MatrixLinearNs730 : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ h_ne_hyp_22 then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-MatrixLinearNs1324 T m) : ℝ) : ℂ)
  let MvpolyPolyStruct378 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ h_ne_hyp_22 then ackermannBound ρ.κ q.2 - ackermannBound ρ.κ q0.2 else 0
  have hCf : ∀ m q, MatrixLinearNs730 m q ≠ 0 := by
    intro m q
    simp only [MatrixLinearNs730]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) _) (tensor_liouville_ne_zero_lem_8 (ρ.coprime_ne_zero_lem_8 m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let matrix_linear_eq_zero_lem_828 := tendstoDef_10 ρ r' lp combinatorics_graph_ne_zero_lem_98
  let h_eq_hyp_936 := tendstoDef_10 matrix_linear_eq_zero_lem_828 K matrix_linear_eq_lem_6526 hll
  let matrixLinearDef_738 := tensorLiouvilleDef_156 h_eq_hyp_936 K (fun m i => MatrixLinearNs730 m (qq i)) (fun i => MvpolyPolyStruct378 (qq i)) (fun m i => hCf m (qq i))
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ C : ℝ, ArtinGaloisNs2186 S (fun m x => ∀ i : Fin K,
      ‖MatrixLinearNs730 m (qq i) * complexAnalyticDef_42 (∑ l, ((MvpolyPolyStruct378 (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [h_step_hyp_47216, h_eq_hyp_6110, exp_eventually_of_tendsto_lem hT C] with m hm matrix_linear_eq_zero_lem_508 prop_fld_212 x hx i
    by_cases hi : qq i ∈ h_ne_hyp_22
    · have h_mem_hyp_18 := (Finset.mem_filter.mp hi).1
      have norm_le_lem_540 := (Finset.mem_filter.mp hi).2
      have ha := matrix_linear_eq_zero_lem_508 _ h_mem_hyp_18
      have ha0 := matrix_linear_eq_zero_lem_508 _ polynomial_rings_eq_lem_1442
      have e : MatrixLinearNs730 m (qq i) * complexAnalyticDef_42 (∑ l, ((MvpolyPolyStruct378 (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.nu_2 m x.2) (qq i).2 / (α q0 m * mono (ρ.nu_2 m x.2) q0.2) := by
        simp only [MatrixLinearNs730, MvpolyPolyStruct378, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact sum_eq_lem_960 ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.nu_2 m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (tensor_liouville_ne_zero_lem_8 (tendsto_norm_ne_zero_lem ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ h_mem_hyp_18 norm_le_lem_540).le.trans (mul_le_mul_of_nonneg_right prop_fld_212 hden.le)
    · simp only [MatrixLinearNs730, MvpolyPolyStruct378, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖complexAnalyticDef_42 0‖ = 1 := by simp [complexAnalyticDef_42]
      rw [this, mul_one]; exact prop_fld_212
  have hAF : ConvexMeasureNs1540 T matrixLinearDef_738 S := tensor_liouville_prop_of_norm_sum_lem K _ _ _ (tensor_liouville_prop_of_tendsto_lem_10 K matrix_linear_eq_lem_6526 hll (tensor_liouville_prop_of_tendsto_lem_10 r' lp combinatorics_graph_ne_zero_lem_98 hA)) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have matrixDef_284 : ∀ m (y : X N ℓ) (k : Fin ρ.r), (matrixLinearDef_738.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (matrix_linear_eq_lem_6526 m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have artinGaloisDef_1328 : ∀ m (y : X N ℓ) (k : Fin r'), (matrixLinearDef_738.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (matrix_linear_eq_lem_6526 m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have matrixDef_390 : ∀ m (y : X N ℓ) (i : Fin K), (matrixLinearDef_738.arg m y).1 (Fin.natAdd (ρ.r + r') i) = matrix_linear_eq_lem_6526 m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (matrix_linear_eq_lem_6526 m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (matrixLinearDef_738.arg m y).2.1 (Fin.castAdd K j) = ρ.nu_2 m y.2 j := by
    intro m y j
    show (tensorLiouvilleDef_156 h_eq_hyp_936 K _ _ _).nu_2 m y.2 (Fin.castAdd K j) = _
    rw [sum_eq_lem_1690]; exact Fin.append_left (h_eq_hyp_936.nu_2 m y.2) _ j
  have IsSumEqPred54 : ∀ m (y : X N ℓ) (i : Fin K), (matrixLinearDef_738.arg m y).2.1 (Fin.natAdd ρ.p i) =
      MatrixLinearNs730 m (qq i) * complexAnalyticDef_42 (∑ l, ((MvpolyPolyStruct378 (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (tensorLiouvilleDef_156 h_eq_hyp_936 K _ _ _).nu_2 m y.2 (Fin.natAdd ρ.p i) = _
    rw [sum_eq_lem_1690]; exact Fin.append_right (h_eq_hyp_936.nu_2 m y.2) _ i
  have h_step_hyp_28766 : CoreArithmeticLawsNs matrixLinearDef_738 ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (tensor_liouville_prop_lem_198 fun k => ?_) (tensor_liouville_prop_lem_198 fun j => ?_)
      · exact linear_recurrence_prop_lem_114 (E := (Fin matrixLinearDef_738.r → ℂ) × (Fin matrixLinearDef_738.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact linear_recurrence_prop_lem_114 (E := (Fin matrixLinearDef_738.r → ℂ) × (Fin matrixLinearDef_738.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (matrixDef_284 m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', h_step_hyp_50718, -⟩ := h_step_hyp_34502 N ℓ T hT S s matrixLinearDef_738 π A P h_step_hyp_20566 (complex_analytic_eq_lem_714 ℓ matrixLinearDef_738 ρ π h_step_hyp_28766 h_step_hyp_40020) hAF
  let h_step_hyp_4308 : Fin K → matrixLinearDef_738.W N → ℂ := fun i w =>
    if qq i ∈ h_step_hyp_54868 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ h_ne_hyp_22 then w.2.1 (Fin.natAdd ρ.p i) else 0
  let MatrixLinearNs1944 : matrixLinearDef_738.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), IsMatrixLinearExistsPred212 s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : matrixLinearDef_738.W N → ℂ := fun w =>
    ∑ i : Fin K, h_step_hyp_4308 i w * mono (IsMatrixLinearExistsPred212 s (A w.2.2)) (qq i).1 * U (qq i) (MatrixLinearNs1944 w)
  have h_step_hyp_50310 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => card_sum_mem_lem_10 Af f
  have matrixLinearDef_1242 : AnalyticAt ℂ MatrixLinearNs1944 0 := by
    refine AnalyticAt.prod (tensor_liouville_prop_lem_198 fun k => ?_) (AnalyticAt.prod (tensor_liouville_prop_lem_198 fun k => ?_)
      (AnalyticAt.prod ?_ (tensor_liouville_prop_lem_198 fun j => ?_)))
    · exact linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
        (tensorLiouvilleDef_102 s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have h_step_hyp_45890 : MatrixLinearNs1944 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show IsMatrixLinearExistsPred212 s (A 0) = 0
    rw [map_zero]; rfl
  have h_step_hyp_40784 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (MatrixLinearNs1944 w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (h_step_hyp_62604 i)).1 matrixLinearDef_1242 h_step_hyp_45890
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : matrixLinearDef_738.W N => mono (IsMatrixLinearExistsPred212 s (A w.2.2)) α') 0 := fun α' =>
    tensor_liouville_eq_lem_566 (fun k => linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N) (LinearMap.proj k ∘ₗ tensorLiouvilleDef_102 s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have h_step_hyp_40776 : ∀ i, AnalyticAt ℂ (h_step_hyp_4308 i) 0 := by
    intro i
    by_cases h1 : qq i ∈ h_step_hyp_54868
    · have : h_step_hyp_4308 i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [h_step_hyp_4308, if_pos h1]
      rw [this]
      exact analyticAt_const.add (linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ h_ne_hyp_22
      · have : h_step_hyp_4308 i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [h_step_hyp_4308, if_neg h1, if_pos h2]
        rw [this]
        exact linear_recurrence_prop_lem_114 (E := matrixLinearDef_738.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : h_step_hyp_4308 i = fun _ => 0 := by
          funext w; simp only [h_step_hyp_4308, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have h_step_hyp_60236 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((h_step_hyp_40776 i).mul (hmono _)).mul (h_step_hyp_40784 i)
  have h_step_hyp_57298 : CoreArithmeticNs818 A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 s (A w.2.2)))
    simp only [Φ', MatrixLinearNs1944, h_step_hyp_4308, LinearEquiv.apply_symm_apply, tensor_liouville_eq_lem_502]
  have h_step_hyp_19966 : ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.nu_2 m y.2) q0.2 * Φ' (matrixLinearDef_738.arg m y)) := by
    filter_upwards [hID, h_eq_hyp_6110, hAn] with m hm hm1 matrix_linear_eq_zero_lem_508 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have h_step_hyp_53278 : MatrixLinearNs1944 (matrixLinearDef_738.arg m y) = (ρ.lam m, lp m, IsMatrixLinearExistsPred212 s (A y.1), ρ.nu_2 m y.2) :=
      Prod.ext (funext fun k => matrixDef_284 m y k) (Prod.ext (funext fun k => artinGaloisDef_1328 m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have h_step_hyp_43344 : ∀ i, h_step_hyp_4308 i (matrixLinearDef_738.arg m y) = (if qq i ∈ h_step_hyp_54868 then μ (qq i) m else
        if qq i ∈ h_ne_hyp_22 then MatrixLinearNs730 m (qq i) * complexAnalyticDef_42 (∑ l, ((MvpolyPolyStruct378 (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [h_step_hyp_4308, matrixDef_390, IsSumEqPred54, matrix_linear_eq_lem_6526]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, h_step_hyp_4308 i (matrixLinearDef_738.arg m y) * mono (IsMatrixLinearExistsPred212 s (A y.1)) (qq i).1 *
      U (qq i) (MatrixLinearNs1944 (matrixLinearDef_738.arg m y))
    simp only [h_step_hyp_43344, h_step_hyp_53278]
    rw [← h_step_hyp_50310, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 polynomial_rings_eq_lem_1442
    have prop_fld_1538 : mono (ρ.nu_2 m y.2) q0.2 ≠ 0 := tensor_liouville_ne_zero_lem_8 (tendsto_norm_ne_zero_lem ρ m _) _
    by_cases h1 : qq i ∈ h_step_hyp_54868
    · have norm_le_lem_540 := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [norm_le_lem_540]
      field_simp
    · by_cases h2 : qq i ∈ h_ne_hyp_22
      · have h_mem_hyp_18 := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ h_mem_hyp_18
        simp only [if_neg h1, if_pos h2]
        have e : MatrixLinearNs730 m (qq i) * complexAnalyticDef_42 (∑ l, ((MvpolyPolyStruct378 (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.nu_2 m y.2) (qq i).2 / (α q0 m * mono (ρ.nu_2 m y.2) q0.2) := by
          simp only [MatrixLinearNs730, MvpolyPolyStruct378, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact sum_eq_lem_960 ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ PolynomialRingsNs402 := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := matrix_linear_eq_zero_lem_508 _ (h_step_hyp_62604 i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : ArtinGaloisNs2186 S (fun m x => Φ' (matrixLinearDef_738.arg m x) = 0) := by
    filter_upwards [h_step_hyp_19966, hz, h_eq_hyp_6110] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have h_step_hyp_11710 : α q0 m * mono (ρ.nu_2 m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 polynomial_rings_eq_lem_1442) (tensor_liouville_ne_zero_lem_8 (tendsto_norm_ne_zero_lem ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left h_step_hyp_11710
  have h_step_hyp_52234 : Af.filter (fun q => q ∈ h_step_hyp_54868) = h_step_hyp_54868 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans h_subset_hyp_182)]
  have h_step_hyp_45128 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) =
      ∑ q ∈ h_step_hyp_54868, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have core_arithmetic_prop_lem_1342 : IsMatrixLinearExistsPred212 s (A (u • A.symm (IsWittSubspaceLtPred2 s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, tensor_liouville_eq_zero_lem_44, tensor_liouville_eq_lem_948]
    have h_step_hyp_52102 : MatrixLinearNs1944 (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin matrixLinearDef_738.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin matrixLinearDef_738.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        IsMatrixLinearExistsPred212 s (A (u • A.symm (IsWittSubspaceLtPred2 s c))), fun j => (0 : Fin matrixLinearDef_738.p → ℂ) (Fin.castAdd K j))) = _
      rw [core_arithmetic_prop_lem_1342]; rfl
    have matrix_linear_eq_lem_13028 : ∀ j, ((0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) : matrixLinearDef_738.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) : matrixLinearDef_738.W N).2.1 j = 0 := fun j => rfl
    rw [← h_step_hyp_52234, Finset.sum_filter, ← h_step_hyp_50310]
    show ∑ i : Fin K, h_step_hyp_4308 i (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c)) *
      mono (IsMatrixLinearExistsPred212 s (A (u • A.symm (IsWittSubspaceLtPred2 s c)))) (qq i).1 * U (qq i) (MatrixLinearNs1944 (0, 0, u • A.symm (IsWittSubspaceLtPred2 s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [core_arithmetic_prop_lem_1342, h_step_hyp_52102]
    by_cases h1 : qq i ∈ h_step_hyp_54868
    · simp only [h_step_hyp_4308, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ h_ne_hyp_22
      · simp only [h_step_hyp_4308, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [h_step_hyp_4308, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ h_step_hyp_54868, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have h_mem_hyp_2860 : q ∈ Af := h_subset_hyp_182 (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q h_mem_hyp_2860).1.continuousAt hc.continuousAt rfl, (hU q h_mem_hyp_2860).2⟩
  have hinj : Set.InjOn Prod.fst (h_step_hyp_54868 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have h_mem_hyp_2158 : q0 ∈ h_step_hyp_54868 := Finset.mem_filter.mpr ⟨polynomial_rings_eq_lem_1442, rfl⟩
  have h_eq_hyp_506 : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[PolynomialRingsNs2228] fun _ => (1 : ℂ) := by
      filter_upwards [h_eq_hyp_6110] with m hm
      simp only [μ, if_pos h_mem_hyp_2158]
      exact div_self (hm q0 polynomial_rings_eq_lem_1442)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact tensor_liouville_prop_of_tendsto_lem_20 h_step_hyp_48258 h_step_hyp_47394 hT hB h_exists_hyp_322 h_step_hyp_50718 h_step_hyp_60236 h_step_hyp_57298 hzero' h_step_hyp_54868 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, h_mem_hyp_2158, by rw [h_eq_hyp_506]; exact one_ne_zero⟩ h_step_hyp_45128

end

end TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

namespace TensorLiouvilleNs66.F

noncomputable section

open Filter Topology TensorLiouvilleNs66.F.TensorLiouvilleDerivNs

theorem combinatorics_graph_eq_lem_2002 (val_fld_2760 : MatrixLinearNs1124) (h_step_hyp_48258 : IsTendstoEventuallyPred4) (h_step_hyp_34502 : IsTendstoEventuallyPred10) (h_step_hyp_25196 : IsTendstoNormEventuallyPred2) (h_step_hyp_47394 : TendstoStruct4) : IsMatrixLinearIffPred134 := by
  intro h_step_hyp_57950 N ℓ s T hT S π A P Φ hB h_exists_hyp_322 h_step_hyp_20566 hΦ hD h_mem_hyp_1824
  classical
  obtain ⟨-, h_step_hyp_46740, -, -⟩ := h_step_hyp_57950
  obtain ⟨ρ, h_mem_hyp_1050, x0, h_step_hyp_40020, hA, h_le_hyp_2018, hD1, h_step_hyp_10096, hx0, hγ⟩ :=
    mvpolyPolyDegDef val_fld_2760 h_step_hyp_25196 hT hB h_step_hyp_20566.2.1 hΦ hD
  obtain ⟨r', lp, combinatorics_graph_ne_zero_lem_98, Af, a, U, hinj, hU, h_step_hyp_15778⟩ := matrix_linear_prop_of_matrix_lem h_step_hyp_48258 h_step_hyp_46740 hT h_exists_hyp_322 hA h_le_hyp_2018 hD1 x0 hx0 hγ
  have hID : ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (IsMatrixLinearExistsPred212 s (A y.1)) q.1 * mono (ρ.nu_2 m y.2) q.2 *
        U q (ρ.lam m, lp m, IsMatrixLinearExistsPred212 s (A y.1), ρ.nu_2 m y.2)) := by
    filter_upwards [h_step_hyp_15778] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← h_step_hyp_10096]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let PolynomialRingsNs402 := Af.filter (fun q => ∀ᶠ m in PolynomialRingsNs2228, α q m ≠ 0)
  have h_eq_hyp_6110 : ∀ᶠ m in PolynomialRingsNs2228, ∀ q ∈ PolynomialRingsNs402, α q m ≠ 0 :=
    (Filter.eventually_all_finset PolynomialRingsNs402).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in PolynomialRingsNs2228, ∀ q ∈ Af, q ∉ PolynomialRingsNs402 → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ PolynomialRingsNs402
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in PolynomialRingsNs2228, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have h_nonempty_hyp_46 : PolynomialRingsNs402.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have core_arithmetic_eq_lem_7230 : ∀ᶠ m in PolynomialRingsNs2228, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h_mem_hyp_1824.and hID).and core_arithmetic_eq_lem_7230).and (polynomial_rings_eventually_lem_18 hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.nu_2 m x.2) q.2‖
  let PolynomialRingsNs1186 : {q // q ∈ PolynomialRingsNs402} → ArtinGaloisNs56 N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ PolynomialRingsNs402, σ m x q ≤ σ m x i.1)
  have h_eventually_hyp_222 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ i, x ∈ PolynomialRingsNs1186 i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, polynomial_rings_eq_lem_1442, hmax⟩ := Finset.exists_max_image PolynomialRingsNs402 (σ m x) h_nonempty_hyp_46
    exact ⟨⟨q0, polynomial_rings_eq_lem_1442⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, polynomial_rings_eq_lem_1442⟩, S1, hS1, hB1, h_step_hyp_3370⟩ := h_step_hyp_47394 (X N ℓ) T hT S {q // q ∈ PolynomialRingsNs402} PolynomialRingsNs1186 hB h_eventually_hyp_222
  have h_le_hyp_6090 : ArtinGaloisNs2186 S1 (fun m x => ∀ q ∈ PolynomialRingsNs402, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_hyp_3370 m hx)).2
  let h_step_hyp_36120 : Option {q // q ∈ PolynomialRingsNs402} → ArtinGaloisNs56 N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ PolynomialRingsNs402, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-MatrixLinearNs1324 T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-MatrixLinearNs1324 T m) * σ m x q0 ≤ σ m x i.1)
  have h_eventually_hyp_88 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S1 m, ∃ o, x ∈ h_step_hyp_36120 o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ PolynomialRingsNs402, q.2 ≠ q0.2 ∧ Real.exp (-MatrixLinearNs1324 T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, CoreArithmeticNs2740, hS2, val_fld_2436, h_step_hyp_44958⟩ := h_step_hyp_47394 (X N ℓ) T hT S1 (Option {q // q ∈ PolynomialRingsNs402}) h_step_hyp_36120 hB1 h_eventually_hyp_88
  have hsub : ArtinGaloisNs1778 CoreArithmeticNs2740 S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨CoreArithmeticNs2740, hsub, val_fld_2436, Or.inl ?_⟩
    have hi : ArtinGaloisNs2186 CoreArithmeticNs2740 (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-MatrixLinearNs1324 T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_hyp_44958 m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (polynomial_rings_eventually_lem_18 hT val_fld_2436).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (h_step_hyp_44958 m hx)).2.1
    have hk : ackermannBound ρ.κ i.1.2 ≠ ackermannBound ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) polynomial_rings_eq_lem_1442, rfl⟩ heq)
    exact tensor_liouville_prop_of_exp_norm_lem ρ (α i.1) (α q0) i.1.2 q0.2 hk (h_eq_hyp_6110.mono fun m hm => hm _ i.2)
      (h_eq_hyp_6110.mono fun m hm => hm _ polynomial_rings_eq_lem_1442)
      (combinatorics_graph_eq_lem_1574 (core_arithmetic_prop_lem_3008 h_le_hyp_6090 hS2) fun m x h => h _ i.2)
      (combinatorics_graph_eq_lem_1574 hi fun m x h => h.2)
  | none =>
    have h_step_hyp_47216 : ArtinGaloisNs2186 CoreArithmeticNs2740 (fun m x => ∀ q ∈ PolynomialRingsNs402, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-MatrixLinearNs1324 T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_hyp_44958 m hx)).2
    obtain ⟨η, hη, h_step_hyp_15360⟩ := h_exists_hyp_322
    have h_step_hyp_21994 : IsCoreArithmeticPropPred16 T CoreArithmeticNs2740 s π A P := ⟨h_step_hyp_20566.1, fun C => core_arithmetic_prop_lem_3008 (h_step_hyp_20566.2.1 C) hsub,
      fun j => ⟨(h_step_hyp_20566.2.2 j).1, (h_step_hyp_20566.2.2 j).2.1, (h_step_hyp_20566.2.2 j).2.2.1,
        core_arithmetic_prop_lem_3008 (h_step_hyp_20566.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨MatrixLinearNs2454, h3, val_fld_5392, val_fld_5644⟩ := artin_galois_exists_lem_20 h_step_hyp_48258 h_step_hyp_47394 h_step_hyp_34502 hT val_fld_2436 ⟨η, hη, core_arithmetic_prop_lem_3008 h_step_hyp_15360 hsub⟩ h_step_hyp_21994
      (combinatorics_graph_eq_lem_1574 (core_arithmetic_prop_lem_3008 h_mem_hyp_1824 hsub) fun m x h => h.1) h_step_hyp_40020 (fun C => core_arithmetic_prop_lem_3008 (hA C) hsub) combinatorics_graph_ne_zero_lem_98 hU
      (core_arithmetic_prop_lem_3008 hID hsub) PolynomialRingsNs402 (Finset.filter_subset _ _) q0 polynomial_rings_eq_lem_1442 h_eq_hyp_6110 hAn (core_arithmetic_prop_lem_3008 h_le_hyp_6090 hS2) h_step_hyp_47216
    exact ⟨MatrixLinearNs2454, fun m => (h3 m).trans (hsub m), val_fld_5392, Or.inr val_fld_5644⟩

end

end TensorLiouvilleNs66.F
