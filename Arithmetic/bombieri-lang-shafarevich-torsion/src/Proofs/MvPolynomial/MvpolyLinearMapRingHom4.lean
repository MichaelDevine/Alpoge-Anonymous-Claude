import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

section Deriv

variable {r p N : ℕ}

def complexDerivDef_42 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem complex_analytic_lem_99 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (complexDerivDef_42 v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem complex_analytic_lem_108 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((complexDerivDef_42 v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact complex_analytic_lem_99 ih v

def linearMapRingHomComplexDef_5 (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := aux_sym_6659 j
  map_add' := by
    intro a b; funext i; simp only [aux_sym_6659, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [aux_sym_6659, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def linearMapComplexProdDef (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ linearMapRingHomComplexDef_5 j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem eq_of_linear_map_complex_lem_12 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    linearMapComplexProdDef A j w = (w.1, w.2.1, A.symm (aux_sym_6659 j (A w.2.2))) := rfl

theorem of_linear_map_complex_lem_5 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : aux_sym_2032 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (aux_sym_6589 : linearMapComplexProdDef A j v = v) : aux_sym_2032 A j (complexDerivDef_42 v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ linearMapComplexProdDef A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (linearMapComplexProdDef (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (linearMapComplexProdDef (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (linearMapComplexProdDef A j y) := hc.eventually hh.eventually_analyticAt
  unfold aux_sym_2032
  filter_upwards [e', ha] with y hy hay
  simp only [complexDerivDef_42]
  rw [hy, fderiv_comp y hay.differentiableAt (linearMapComplexProdDef A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, aux_sym_6589]
  rfl

theorem of_linear_map_complex_lem_9 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : aux_sym_2032 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (aux_sym_6589 : linearMapComplexProdDef A j v = v) (i : ℕ) :
    aux_sym_2032 A j ((complexDerivDef_42 v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact of_linear_map_complex_lem_5 (complex_analytic_lem_108 hh v i) ih v aux_sym_6589

theorem complex_deriv_eq_lem_38 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = complexDerivDef_42 v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def aux_sym_8265 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (complexDerivDef_42 v)^[i] h (u • v)

theorem deriv_nhds_of_complex_lem {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (aux_sym_8265 v h i) =ᶠ[𝓝 0] aux_sym_8265 v h (i + 1) := by
  filter_upwards [complex_deriv_eq_lem_38 (complex_analytic_lem_108 hh v i) v] with u hu
  show deriv (fun u => (complexDerivDef_42 v)^[i] h (u • v)) u = (complexDerivDef_42 v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem deriv_nhds_of_complex_lem_3 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    aux_sym_8265 v h i =ᶠ[𝓝 0] iteratedDeriv i (aux_sym_8265 v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (deriv_nhds_of_complex_lem hh v i).symm.trans ih.deriv

theorem complex_nhds_of_analytic_lem {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : aux_sym_8265 v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    aux_sym_8265 v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (deriv_nhds_of_complex_lem hh v (i + k)).symm.trans this

theorem ne_zero_of_complex_analytic_lem {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (aux_sym_8036 : ¬ aux_sym_8265 v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, aux_sym_8265 v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply aux_sym_8036
  have hg : AnalyticAt ℂ (aux_sym_8265 v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, h_step_30107⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (aux_sym_8265 v h 0) 0 = 0 := fun n =>
    ((deriv_nhds_of_complex_lem_3 hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz h_step_30107.differentiableOn]
  simp [hd]

end Deriv

section AuxNs972

variable {N : ℕ}

theorem aux_eq_lem_3548 (j : ℕ) (i : Fin N) : aux_sym_7117 N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem aux_sym_4519 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (aux_sym_7117 N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (aux_sym_7117 N j) = A.symm (aux_sym_7117 N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (aux_sym_6659 j (A' t)) = A.symm (aux_sym_6659 j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - aux_sym_7117 N s with aux_sym_6589
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [aux_sym_6589, aux_eq_lem_3548, hc0]
  have h_step_51978 : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [aux_sym_6589, aux_eq_lem_3548, hw1 i hi, this]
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
  have h_step_27188 : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_step_27188, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_step_27188, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let h_step_39820 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have h_step_14710 : ∀ u, h_step_39820 u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, h_step_39820 (aux_sym_6659 j u) = aux_sym_6659 j (h_step_39820 u) := by
    intro j hj u; funext i
    simp only [h_step_14710, aux_sym_6659, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [h_step_51978 i (by omega)]; ring
    · rfl
  refine ⟨A.trans h_step_39820.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_step_14710]
    have : aux_sym_7117 N s ⟨s, hs⟩ = 1 := by simp [aux_eq_lem_3548]
    rw [this, one_smul, aux_sym_6589, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_step_14710]
    have : aux_sym_7117 N j ⟨s, hs⟩ = 0 := by simp [aux_eq_lem_3548]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end AuxNs972

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem finish (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_41889 : tendstoEventuallyFilterDef) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop)
    {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : aux_sym_6058 T S) (h_step_39148 : Base T S) (h_step_18195 : aux_decl_562 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : aux_sym_2032 A s Φ) (hz : aux_sym_7508 S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (aux_sym_8036 : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ AuxStruct14 T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with aux_sym_10642
  have h_step_39849 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [aux_sym_10642, Prod.smul_mk]
  have hgl : ∀ k : ℕ, aux_sym_8265 v0 Φ k = fun u => (complexDerivDef_42 v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [aux_sym_8265, h_step_39849]
  have hne' : ¬ aux_sym_8265 v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using aux_sym_8036
  have h_step_25170 : aux_sym_6659 s (A w) = A w := by
    funext i; simp only [aux_sym_6659]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have h_step_22868 : linearMapComplexProdDef (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [eq_of_linear_map_complex_lem_12]; simp [aux_sym_10642, h_step_25170]
  obtain ⟨d, hd⟩ := ne_zero_of_complex_analytic_lem hΦ v0 hne'
  have aux_sym_6653 : (complexDerivDef_42 v0)^[d] Φ 0 ≠ 0 := by simpa [aux_sym_8265] using hd
  have aux_sym_398 : ∀ᶠ y in 𝓝 (0 : π.W N), (complexDerivDef_42 v0)^[d] Φ y ≠ 0 :=
    (complex_analytic_lem_108 hΦ v0 d).continuousAt.eventually_ne aux_sym_6653
  have h_step_23016 := h_step_42688 N ℓ T hT S π _ h_step_39148 h_step_18195.2.1 aux_sym_398
  let F : Fin d → AuxNs274 N ℓ := fun i m => (S m).filter (fun x =>
    (complexDerivDef_42 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (complexDerivDef_42 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, h_step_23016] with m hm1 aux_sym_3668 x hx
    have h1 := hm1 x hx
    have h2 := (aux_sym_3668 x hx).self_of_nhds
    have hex : ∃ k, (complexDerivDef_42 v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have aux_sym_6142 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have aux_sym_5302 : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, h_step_25745, h_step_6247⟩ := h_step_41889 (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', h_step_6620, h_step_41903, h_step_42336⟩ := aux_sym_4519 A s hs w hw0 hw1
  have h_step_7525 : aux_sym_7508 S' (fun m x => (complexDerivDef_42 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (complexDerivDef_42 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_6247 m hx)).2
  have h_step_32333 : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, aux_sym_2032 A' j f ↔ aux_sym_2032 A j f := by
    intro j hj f; unfold aux_sym_2032; simp only [h_step_42336 j hj]
  refine ⟨S', hsub, h_step_25745, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (complexDerivDef_42 v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => aux_lem_25635 (h_step_18195.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := h_step_18195.2.2 ⟨j, hj⟩
    refine ⟨h1, (h_step_32333 j hj.le _).2 h2, ?_, ?_⟩
    · rw [h_step_41903 j hj]; exact h3
    · rw [h_step_41903 j hj]; exact aux_lem_25635 h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨complex_analytic_lem_108 hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, h_step_32333 s le_rfl]
      exact of_linear_map_complex_lem_9 hΦ hD v0 h_step_22868 i
    · rw [hjs, h_step_6620]
      intro h0
      have h_step_51736 : aux_sym_8265 v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (complex_nhds_of_analytic_lem hΦ v0      i h_step_51736 (d - i)).self_of_nhds
      have aux_sym_8526 : (i : ℕ) + (d - i) = d := by omega
      rw [aux_sym_8526] at this
      exact hd this
    · rw [hjs, h_step_6620]
      refine h_step_7525.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_eq_lem_4171 (a b : ℂ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  unfold aux_sym_2758; rw [← Complex.exp_add]; ring_nf

theorem aux_ne_zero_lem_412 (a : ℂ) : aux_sym_2758 a ≠ 0 := Complex.exp_ne_zero _

theorem eq_of_complex_lem_472 (a b : ℂ) : aux_sym_2758 (a - b) = aux_sym_2758 a / aux_sym_2758 b := by
  rw [eq_div_iff (aux_ne_zero_lem_412 b), ← aux_eq_lem_4171, sub_add_cancel]

theorem norm_eq_lem_101 (a : ℂ) : ‖aux_sym_2758 a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold aux_sym_2758; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem aux_eq_lem_1259 (n : ℕ) (a : ℂ) : aux_sym_2758 ((n : ℂ) * a) = aux_sym_2758 a ^ n := by
  unfold aux_sym_2758; rw [← Complex.exp_nat_mul]; ring_nf

theorem sum_eq_of_complex_lem_9 {ι : Type} (s : Finset ι) (f : ι → ℂ) : aux_sym_2758 (∑ i ∈ s, f i) = ∏ i ∈ s, aux_sym_2758 (f i) := by
  unfold aux_sym_2758; rw [Finset.mul_sum, Complex.exp_sum]

theorem aux_lem_28759 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem aux_eq_lem_11809 {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem ne_zero_of_complex_lem_27 {ι : Type} [Fintype ι] {v : ι → ℂ} (aux_sym_6589 : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [aux_lem_28759]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (aux_sym_6589 i)

theorem norm_prod_eq_of_complex_lem {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [aux_lem_28759, norm_prod]; simp [norm_pow]

theorem aux_lem_6056 {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [aux_lem_28759, aux_lem_28759, aux_lem_28759, ← Finset.prod_mul_distrib]; simp [mul_pow]

def aux_sym_377 {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem aux_lem_15331 {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : aux_sym_377 α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem eq_of_complex_lem_416 {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ aux_sym_377 α * mono v α := by
  rw [aux_lem_28759, aux_lem_28759, aux_lem_15331, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem complex_sum_eq_lem_64 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.aux_sym_344 m E) β = mono (π.c m) β * aux_sym_2758 (∑ i, ((aux_sym_10288 π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.aux_sym_344 m E = fun j => π.c m j * aux_sym_2758 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, aux_lem_6056]
  congr 1
  rw [aux_lem_28759]
  simp only [← aux_eq_lem_1259, ← sum_eq_of_complex_lem_9]
  congr 1
  unfold aux_sym_10288
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem aux_sym_2310 {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) aux_sym_10496 atTop) :
    Tendsto f aux_sym_10496 atTop ∨ Tendsto (fun m => -f m) aux_sym_10496 atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem eventually_nonempty_lem_2 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {S : finsetDef_114 α}
    (hB : aux_sym_6058 T S) : ∀ᶠ m in aux_sym_10496, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem of_complex_tendsto_lem_9 (h_step_42688 : tendstoEventuallyNhdsDef) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ}
    {π : aux_sym_5591 ℓ} (hB : aux_sym_6058 T S) (h_step_39148 : Base T S) (hA : aux_sym_7570 T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : aux_sym_7508 S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have aux_sym_398 : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have h_step_23016 := h_step_42688 N ℓ T hT S π _ h_step_39148 hA aux_sym_398
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((h_step_23016.and hz).and (eventually_nonempty_lem_2 hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendsto_nhds_of_complex_lem_3 {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f aux_sym_10496 (𝓝 0)) (hg : Tendsto g aux_sym_10496 (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) aux_sym_10496 (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def complexTendstoNhdsDef_3 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ aux_sym_10496 (𝓝 0)) : aux_sym_5591 ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  aux_sym_5045 := π.aux_sym_5045
  aux_sym_4491 := tendsto_nhds_of_complex_lem_3 _ _ π.aux_sym_4491 hμ

theorem eq_of_complex_tendsto_lem_3 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ aux_sym_10496 (𝓝 0)) :
    (complexTendstoNhdsDef_3 π k μ hμ).aux_sym_344 = π.aux_sym_344 := rfl

theorem of_complex_tendsto_lem_7 {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ aux_sym_10496 (𝓝 0)) (h : aux_sym_7570 T π S) : aux_sym_7570 T (complexTendstoNhdsDef_3 π k μ hμ) S := h

def complexDef_501 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : aux_sym_5591 ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  aux_sym_5045 := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.aux_sym_5045 m i
    · simp only [Fin.append_right]; exact hc m i
  aux_sym_4491 := π.aux_sym_4491

theorem complex_sum_lem_27 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (complexDef_501 π k c' κ' hc).aux_sym_344 m E =
      Fin.append (π.aux_sym_344 m E) (fun i => c' m i * aux_sym_2758 (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [aux_sym_5591.aux_sym_344, complexDef_501, Fin.append_left]
  · simp [aux_sym_5591.aux_sym_344, complexDef_501, Fin.append_right]

theorem of_complex_norm_lem_29 {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : aux_sym_7570 T π S)
    (hn : ∀ C : ℝ, aux_sym_7508 S (fun m x => ∀ i,
      ‖c' m i * aux_sym_2758 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    aux_sym_7570 T (complexDef_501 π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [complex_sum_lem_27]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def aux_sym_4070 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def aux_sym_287 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem eq_of_complex_lem_1098 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : aux_sym_4070 s (aux_sym_287 s c) = c := by
  funext k; simp [aux_sym_4070, aux_sym_287]

theorem eq_of_complex_lem_112 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : aux_sym_287 s (aux_sym_4070 s u) = aux_sym_6659 s u := by
  funext i; simp only [aux_sym_287, aux_sym_4070, aux_sym_6659]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem eq_of_complex_lem_559 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : aux_sym_4070 s (aux_sym_6659 s u) = aux_sym_4070 s u := by
  funext k; simp [aux_sym_4070, aux_sym_6659]

theorem eq_of_complex_lem_574 (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : aux_sym_4070 s (a • u) = a • aux_sym_4070 s u := rfl

theorem complex_eq_zero_lem_29 (s : ℕ) {N : ℕ} : aux_sym_4070 s (0 : Fin N → ℂ) = 0 := rfl

def linearMapComplexDef_20 (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := aux_sym_4070 s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def linearMapRingHomComplexDef_4 (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := aux_sym_287 s
  map_add' := by intro a b; funext i; simp only [aux_sym_287, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [aux_sym_287, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem analytic_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem complex_analytic_of_norm_lem_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [aux_lem_28759]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem complex_analytic_of_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def aux_decl_595 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def tendstoFilterDef_3 {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => aux_decl_595 u m β' - aux_decl_595 u m β) aux_sym_10496 atTop

theorem aux_eq_lem_5786 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    aux_decl_595 u m (a + b) = aux_decl_595 u m a + aux_decl_595 u m b := by
  simp [aux_decl_595, add_mul, Finset.sum_add_distrib]

theorem aux_eq_zero_lem_1137 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : aux_decl_595 u m 0 = 0 := by simp [aux_decl_595]

theorem of_tendsto_filter_lem_9 {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) aux_sym_10496 atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (tendstoFilterDef_3 u) where
  trichotomous a b hab hba := by
    by_contra aux_sym_8036
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply aux_sym_8036; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => aux_decl_595 u m b - aux_decl_595 u m a := by
      funext m; simp [γ, aux_decl_595, sub_mul, Finset.sum_sub_distrib]
    rcases aux_sym_2310 (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold tendstoFilterDef_3
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold tendstoFilterDef_3 at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) aux_sym_10496 h
  trans a b c h1 h2 := by
    unfold tendstoFilterDef_3 at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 aux_sym_3668
    linarith

theorem aux_lem_2766 {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : tendstoFilterDef_3 u a b) : tendstoFilterDef_3 u (a + c) (b + c) := by
  unfold tendstoFilterDef_3 at *
  refine h.congr fun m => ?_
  rw [aux_eq_lem_5786, aux_eq_lem_5786]; ring

theorem of_tendsto_eventually_lem_4 {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop)
    (aux_sym_5417 : ∀ᶠ m in aux_sym_10496, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    tendstoFilterDef_3 u 0 b := by
  unfold tendstoFilterDef_3
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' aux_sym_10496 ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [aux_sym_5417, hT.eventually_ge_atTop 1] with m hm aux_sym_9572
  have h_step_17229 : 0 ≤ Real.log (T m) := Real.log_nonneg aux_sym_9572
  rw [aux_eq_zero_lem_1137, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (h_step_17229.trans (hm j))
  have h1 : (b aux_sym_3336 : ℝ) * u m aux_sym_3336 ≤ aux_decl_595 u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ aux_sym_3336)
  have h2 : (1 : ℝ) ≤ b aux_sym_3336 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m aux_sym_3336 ≤ (b aux_sym_3336 : ℝ) * u m aux_sym_3336 := by nlinarith [hm aux_sym_3336]
  linarith [hm aux_sym_3336]

theorem ne_zero_of_complex_lem_60 {ℓ : ℕ} (ρ : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.aux_sym_344 m E j ≠ 0 :=
  mul_ne_zero (ρ.aux_sym_5045 m j) (aux_ne_zero_lem_412 _)

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem norm_eq_of_complex_tendsto_lem {ℓ : ℕ} (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m E j‖ = ‖π.aux_sym_344 m E j‖ / ‖b m j‖ := by
  simp only [aux_sym_5591.aux_sym_344, aux_sym_5591.complexTendstoNhdsDef_6, norm_mul, norm_div]; ring

theorem eq_of_complex_tendsto_lem {ℓ : ℕ} (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).lam m (Fin.natAdd π.r j) * (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m E j = π.aux_sym_344 m E j := by
  simp only [aux_sym_5591.aux_sym_344, aux_sym_5591.complexTendstoNhdsDef_6, Fin.append_right]
  field_simp [hb m j]

theorem eq_of_complex_tendsto_lem_2 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [aux_sym_5591.complexTendstoNhdsDef_6, Fin.append_left]

theorem aux_decl_337 (aux_sym_4641 : aux_sym_4354) (h_step_22299 : complexTendstoEventuallyDef_3) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : aux_sym_6058 T S) (hA : aux_sym_7570 T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : aux_sym_2032 A s Φ) :
    ∃ (ρ : aux_sym_5591 ℓ) (h_step_13061 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), AuxNs62 ρ π ∧ aux_sym_7570 T ρ S ∧
      AnalyticAt ℂ h_step_13061 0 ∧ aux_sym_2032 A s h_step_13061 ∧ (∀ m y, h_step_13061 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in aux_sym_10496, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.aux_sym_344 m (x0 m).2 j‖|) aux_sym_10496 atTop := by
  classical
  have aux_sym_8036 := eventually_nonempty_lem_2 hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in aux_sym_10496, x0 m ∈ S m := aux_sym_8036.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.aux_sym_344 m (x0 m).2 j‖
  obtain ⟨sh, h_step_24277, h_step_22294, h_step_21656⟩ := aux_sym_4641 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b aux_sym_10496 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_step_24277 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have h_step_45370 : ∀ᶠ m in aux_sym_10496, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [h_step_22294, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨aux_sym_6910, h_step_8285, h_step_46567⟩ := h_step_22299 N ℓ T hT S π b hb hbt h_step_45370
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [norm_eq_of_complex_tendsto_lem, hnb, Real.log_div (norm_ne_zero_iff.mpr (ne_zero_of_complex_lem_60 π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h_step_44196 : ((fun i => (0 : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N).2.1 j, (0 : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.complexTendstoNhdsDef_6 b hb aux_sym_6910, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, h_step_8285, h_step_46567 hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (complex_analytic_of_norm_lem_11 fun i => ?_) (AnalyticAt.prod (complex_analytic_of_norm_lem_11 fun j => ?_) ?_)
      · exact analytic_lem_2 (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (analytic_lem_2 (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (analytic_lem_2 (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact analytic_lem_2 (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h_step_44196
  ·
    have hc : Tendsto (fun w : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h_step_44196] at this
    have := hc.eventually hD
    unfold aux_sym_2032
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [aux_sym_5591.arg]
    congr 1
    refine Prod.ext (funext fun i => eq_of_complex_tendsto_lem_2 π b hb aux_sym_6910 m i) (Prod.ext (funext fun j => ?_) rfl)
    exact eq_of_complex_tendsto_lem π b hb aux_sym_6910 m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m (x0 m).2 j‖|) aux_sym_10496 atTop
    simp only [hu]
    exact h_step_21656 γ hγ

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_sym_216 (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_41303 : complexAnalyticEventuallyDef_6) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop)
    {S : AuxNs274 N ℓ} {ρ : aux_sym_5591 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {h_step_13061 : ρ.W N → ℂ}
    (h_step_39148 : Base T S) (hA : aux_sym_7570 T ρ S) (hΦ : AnalyticAt ℂ h_step_13061 0) (hD : aux_sym_2032 A s h_step_13061)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in aux_sym_10496, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.aux_sym_344 m (x0 m).2 j‖|) aux_sym_10496 atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp aux_sym_10496 (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (aux_sym_10288 ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x, h_step_13061 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (aux_sym_4070 s (A y.1)) q.1 * mono (ρ.aux_sym_344 m y.2) q.2 *
            U q (ρ.lam m, lp m, aux_sym_4070 s (A y.1), ρ.aux_sym_344 m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.aux_sym_344 m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (tendstoFilterDef_3 u) := of_tendsto_filter_lem_9 (u := u) hγ
  have h_step_12595 : ∀ᶠ m in aux_sym_10496, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.aux_sym_344 m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.aux_sym_344 m (x0 m).2 j‖ := norm_pos_iff.mpr (ne_zero_of_complex_lem_60 ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have aux_sym_6647 : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → tendstoFilterDef_3 u 0 β := fun β hβ => of_tendsto_eventually_lem_4 hT h_step_12595 hβ
  have aux_sym_1264 : ∀ a b c : Fin ρ.p →₀ ℕ, tendstoFilterDef_3 u a b → tendstoFilterDef_3 u (a + c) (b + c) :=
    fun a b c h => aux_lem_2766 c h
  obtain ⟨r', β, β', h_step_44770, hrep⟩ :=
    h_step_41303 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (tendstoFilterDef_3 u) hlt aux_sym_1264 aux_sym_6647 ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.aux_sym_344 m (x0 m).2) (β i) / mono (ρ.aux_sym_344 m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.aux_sym_344 m (x0 m).2) γ‖ = Real.exp (-aux_decl_595 u m γ) := by
    intro m γ
    rw [norm_prod_eq_of_complex_lem, aux_decl_595, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.aux_sym_344 m (x0 m).2 j‖ := norm_pos_iff.mpr (ne_zero_of_complex_lem_60 ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.aux_sym_344 m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have aux_sym_2101 : Tendsto lp aux_sym_10496 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(aux_decl_595 u m (β i) - aux_decl_595 u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_step_44770 i).1
  have hrel : ∀ m E i, mono (ρ.aux_sym_344 m E) (β i) = lp m i * mono (ρ.aux_sym_344 m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [complex_sum_eq_lem_64]
    rw [(h_step_44770 i).2]
    have h1 := ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) (β' i)
    have h2 := aux_ne_zero_lem_412 (∑ l, ((aux_sym_10288 ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => h_step_13061 (z.1, z.2.2, A.symm (aux_sym_287 s z.2.1))
  have hp0 : aux_sym_287 s (0 : Fin (N - s) → ℂ) = 0 := (linearMapRingHomComplexDef_4 s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (analytic_lem_2 (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ linearMapRingHomComplexDef_4 s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (aux_sym_287 s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, aux_sym_398⟩ := hrep Ψ hΨ
  let h_step_20213 := complexTendstoNhdsDef_3 ρ r' lp aux_sym_2101
  have hA2 : aux_sym_7570 T h_step_20213 S := hA
  let aux_sym_8426 := h_step_20213.W N
  let aux_sym_1056 : aux_sym_8426 → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      aux_sym_4070 s (A w.2.2), w.2.1)
  have h_step_51729 : Tendsto aux_sym_1056 (𝓝 0) (𝓝 0) := by
    have hcont : Continuous aux_sym_1056 := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : aux_sym_1056 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show aux_sym_4070 s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have h_step_8187 := h_step_42688 N ℓ T hT S ρ _ h_step_39148 hA hD
  have h_step_21208 := h_step_42688 N ℓ T hT S h_step_20213 _ h_step_39148 hA2 (h_step_51729.eventually aux_sym_398)
  refine ⟨r', lp, aux_sym_2101, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [h_step_8187, h_step_21208] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : aux_sym_1056 (h_step_20213.arg m y) = (ρ.lam m, lp m, aux_sym_4070 s (A y.1), ρ.aux_sym_344 m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have h_step_40754 := hy2 (hrel m y.2)
  rw [hy1]
  change h_step_13061 (ρ.lam m, ρ.aux_sym_344 m y.2, A.symm (aux_sym_6659 s (A y.1))) = _
  rw [← eq_of_complex_lem_112]
  exact h_step_40754

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem tendsto_nhds_exists_of_complex_lem_2 (f : ℕ → ℂ) (h : ∀ᶠ m in aux_sym_10496, ‖f m‖ ≤ 1) : ∃ c, Tendsto f aux_sym_10496 (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem exp_le_lem_313 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) (C : ℝ) :
    ∀ᶠ m in aux_sym_10496, Real.exp (-aux_sym_5128 T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, aux_sym_5128]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem card_sum_eq_of_finset_lem {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem complex_sum_eq_lem {ℓ : ℕ} (h_step_29649 h_step_34223 : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((h_step_29649 - h_step_34223) l : ℚ) : ℂ) * E l = ∑ l, ((h_step_29649 l : ℚ) : ℂ) * E l - ∑ l, ((h_step_34223 l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem complex_sum_lem_16 {ℓ : ℕ} (ρ : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β h_step_31829 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) h_step_31829) *
        aux_sym_2758 (∑ l, (((aux_sym_10288 ρ.κ β - aux_sym_10288 ρ.κ h_step_31829) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.aux_sym_344 m E) β / (a0 * mono (ρ.aux_sym_344 m E) h_step_31829) := by
  rw [complex_sum_eq_lem, eq_of_complex_lem_472, complex_sum_eq_lem_64, complex_sum_eq_lem_64]
  have h1 := ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) h_step_31829
  have h2 := aux_ne_zero_lem_412 (∑ i, ((aux_sym_10288 ρ.κ h_step_31829 i : ℚ) : ℂ) * E i)
  field_simp

theorem of_complex_eventually_lem_8 {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} (ρ : aux_sym_5591 ℓ) (α α0 : ℕ → ℂ)
    (β h_step_31829 : Fin ρ.p →₀ ℕ) (hk : aux_sym_10288 ρ.κ β ≠ aux_sym_10288 ρ.κ h_step_31829) (hα : ∀ᶠ m in aux_sym_10496, α m ≠ 0)
    (hα0 : ∀ᶠ m in aux_sym_10496, α0 m ≠ 0)
    (h1 : aux_sym_7508 S (fun m x => ‖α m‖ * ‖mono (ρ.aux_sym_344 m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.aux_sym_344 m x.2) h_step_31829‖))
    (h2 : aux_sym_7508 S (fun m x => Real.exp (-aux_sym_5128 T m) * (‖α0 m‖ * ‖mono (ρ.aux_sym_344 m x.2) h_step_31829‖) ≤
      ‖α m‖ * ‖mono (ρ.aux_sym_344 m x.2) β‖)) : auxDef_2642 T S := by
  refine ⟨aux_sym_10288 ρ.κ β - aux_sym_10288 ρ.κ h_step_31829, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 aux_sym_3668
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) h_step_31829‖ with hK0
  have h_step_46352 : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) β))
  have h_step_4095 : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) h_step_31829))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.aux_sym_344 m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((aux_sym_10288 ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [complex_sum_eq_lem_64, norm_mul, norm_eq_lem_101, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.aux_sym_344 m x.2) h_step_31829‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((aux_sym_10288 ρ.κ h_step_31829 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [complex_sum_eq_lem_64, norm_mul, norm_eq_lem_101, hK0]; ring
  have h_step_52037 := hm1 x hx
  have h_step_49363 := aux_sym_3668 x hx
  rw [e1, e0] at h_step_52037 h_step_49363
  set D1 := (∑ i, ((aux_sym_10288 ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set aux_sym_1531 := (∑ i, ((aux_sym_10288 ρ.κ h_step_31829 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((aux_sym_10288 ρ.κ β - aux_sym_10288 ρ.κ h_step_31829) i : ℚ) : ℂ) * x.2 i).im = D1 - aux_sym_1531 := by
    rw [complex_sum_eq_lem, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos h_step_46352 (Real.exp_pos _)) h_step_52037
  have aux_sym_1247 := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos h_step_4095 (Real.exp_pos _))) h_step_49363
  rw [Real.log_mul h_step_46352.ne' (Real.exp_pos _).ne', Real.log_mul h_step_4095.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos h_step_4095 (Real.exp_pos _)).ne',
    Real.log_mul h_step_4095.ne' (Real.exp_pos _).ne', Real.log_mul h_step_46352.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at aux_sym_1247
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h_step_10620 : 0 < 2 * Real.pi := by linarith
  have h_step_48459 : 0 ≤ aux_sym_5128 T m := by unfold aux_sym_5128; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ h_step_10620.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - aux_sym_1531 - c := by nlinarith
  have h4 : (D1 - aux_sym_1531 - c) * (2 * Real.pi) ≤ aux_sym_5128 T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_lem_29431 (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_41889 : tendstoEventuallyFilterDef) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop)
    {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : aux_sym_6058 T S) (h_step_39148 : Base T S) (h_step_18195 : aux_decl_562 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : aux_sym_2032 A s Φ) (hz : aux_sym_7508 S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (aux_sym_849 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ aux_sym_849, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (aux_sym_849 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ aux_sym_849, st q ≠ 0)
    (h_step_39849 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (aux_sym_287 s c)) = ∑ q ∈ aux_sym_849, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ AuxStruct14 T S' (s + 1) := by
  classical
  let h_step_53898 := aux_sym_849.filter (fun q => st q ≠ 0)
  have hAst : h_step_53898.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := h_step_53898.inf' hAst (fun q => aux_sym_377 q.1)
  have h_step_27260 : ∀ q ∈ aux_sym_849, st q ≠ 0 → d ≤ aux_sym_377 q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, h_step_34004, h_step_52936⟩ := Finset.exists_mem_eq_inf' hAst (fun q => aux_sym_377 q.1)
  have h_step_1513 : qs ∈ aux_sym_849 := (Finset.mem_filter.mp h_step_34004).1
  have h_step_29278 : st qs ≠ 0 := (Finset.mem_filter.mp h_step_34004).2
  let aux_sym_789 := aux_sym_849.filter (fun q => aux_sym_377 q.1 = d)
  have h_step_20830 : qs ∈ aux_sym_789 := Finset.mem_filter.mpr ⟨h_step_1513, h_step_52936.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ aux_sym_789, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs h_step_20830] at h1
    · rw [if_pos rfl] at h1; exact h_step_29278 h1
    · intro q hq aux_sym_8036
      rw [if_neg]
      intro he
      exact aux_sym_8036 (hinj (Finset.mem_filter.mp hq).1 h_step_1513 he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ aux_sym_789, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ aux_sym_849, st q * u ^ (aux_sym_377 q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (aux_sym_287 s c)) = u ^ d * h c u := by
    intro c u
    rw [h_step_39849, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [eq_of_complex_lem_416]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := h_step_27260 q hq hs0
      have : u ^ aux_sym_377 q.1 = u ^ d * u ^ (aux_sym_377 q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have aux_sym_8602 : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases aux_sym_1386 : aux_sym_377 q.1 = d
    · rw [if_pos aux_sym_1386, aux_sym_1386, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg aux_sym_1386]
      by_cases hlt : aux_sym_377 q.1 < d
      · have : st q = 0 := by
          by_contra aux_sym_8036; exact absurd (h_step_27260 q hq aux_sym_8036) (by omega)
        simp [this]
      · have : aux_sym_377 q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ aux_sym_849, ContinuousAt (fun u : ℂ => st q * u ^ (aux_sym_377 q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have aux_sym_4595 : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 aux_sym_4595 (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum aux_sym_849 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (aux_sym_287 s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc aux_sym_398
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [aux_sym_8602]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (aux_sym_287 s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((aux_sym_398.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have h_step_36500 : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with aux_sym_6653 | h_step_21006
  · exfalso
    obtain ⟨c, hc⟩ := h_step_36500 H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (aux_sym_287 s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, aux_sym_8602, aux_sym_6653, pow_zero, one_mul]; exact hc
    exact of_complex_tendsto_lem_9 h_step_42688 hT hB h_step_39148 h_step_18195.2.1 hΦ.continuousAt h0 hz
  · have aux_sym_1386 : qs.1 ≠ 0 := by
      intro he
      have : aux_sym_377 qs.1 = 0 := by rw [he]; simp [aux_sym_377]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp aux_sym_1386
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have h_step_17395 : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := h_step_36500 _ h_step_17395
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have h_step_39626 : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (aux_sym_287 s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [aux_sym_287, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (aux_sym_287 s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [aux_sym_287]
      rw [dif_neg (by omega)]
    exact finish h_step_42688 h_step_41889 hT hB h_step_39148 h_step_18195 hΦ hD hz hs _ hw0 hw1 (hnz c h_step_39626)

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F.AuxNs2840

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_decl_447 (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_41889 : tendstoEventuallyFilterDef) (h_step_30421 : linearMapComplexTendstoDef_2) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : aux_sym_6058 T S) (h_step_39148 : Base T S)
    (h_step_18195 : aux_decl_562 T S s π A P) (hz : aux_sym_7508 S (fun m x => Φ (π.arg m x) = 0))
    {ρ : aux_sym_5591 ℓ} (h_step_35311 : AuxNs62 ρ π) (hA : aux_sym_7570 T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (aux_sym_2101 : Tendsto lp aux_sym_10496 (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (aux_sym_4070 s (A y.1)) q.1 * mono (ρ.aux_sym_344 m y.2) q.2 *
        U q (ρ.lam m, lp m, aux_sym_4070 s (A y.1), ρ.aux_sym_344 m y.2)))
    (aux_sym_1633 : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (h_step_38184 : aux_sym_1633 ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (aux_sym_2439 : q0 ∈ aux_sym_1633)
    (h_step_35244 : ∀ᶠ m in aux_sym_10496, ∀ q ∈ aux_sym_1633, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in aux_sym_10496, ∀ q ∈ Af, q ∉ aux_sym_1633 → a q (ρ.lam m, lp m) = 0)
    (hmax : aux_sym_7508 S (fun m x => ∀ q ∈ aux_sym_1633, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.aux_sym_344 m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.aux_sym_344 m x.2) q0.2‖))
    (h_step_41736 : aux_sym_7508 S (fun m x => ∀ q ∈ aux_sym_1633, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.aux_sym_344 m x.2) q.2‖ <
        Real.exp (-aux_sym_5128 T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.aux_sym_344 m x.2) q0.2‖))) :
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ AuxStruct14 T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let h_step_48577 := aux_sym_1633.filter (fun q => q.2 = q0.2)
  let h_step_2803 := aux_sym_1633.filter (fun q => q.2 ≠ q0.2)
  have aux_sym_8036 := eventually_nonempty_lem_2 hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ h_step_48577 then α q m / α q0 m else 0
  have aux_sym_7917 : ∀ q, ∀ᶠ m in aux_sym_10496, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ h_step_48577
    · filter_upwards [hmax, aux_sym_8036, h_step_35244] with m hm aux_sym_3668 aux_sym_1236
      obtain ⟨x, hx⟩ := aux_sym_3668
      have h_step_290 := (Finset.mem_filter.mp hq).1
      have aux_sym_5010 := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q h_step_290
      rw [aux_sym_5010] at h1
      have hM : 0 < ‖mono (ρ.aux_sym_344 m x.2) q0.2‖ := norm_pos_iff.mpr (ne_zero_of_complex_lem_27 (ne_zero_of_complex_lem_60 ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (tendsto_nhds_exists_of_complex_lem_2 (μ q) (aux_sym_7917 q)).choose
  have hst : ∀ q, Tendsto (μ q) aux_sym_10496 (𝓝 (st q)) := fun q => (tendsto_nhds_exists_of_complex_lem_2 (μ q) (aux_sym_7917 q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have h_step_55426 : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let aux_sym_5243 : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto aux_sym_5243 aux_sym_10496 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let aux_sym_2554 : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ h_step_2803 then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-aux_sym_5128 T m) : ℝ) : ℂ)
  let aux_sym_9700 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ h_step_2803 then aux_sym_10288 ρ.κ q.2 - aux_sym_10288 ρ.κ q0.2 else 0
  have hCf : ∀ m q, aux_sym_2554 m q ≠ 0 := by
    intro m q
    simp only [aux_sym_2554]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) _) (ne_zero_of_complex_lem_27 (ρ.aux_sym_5045 m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let aux_sym_5470 := complexTendstoNhdsDef_3 ρ r' lp aux_sym_2101
  let h_step_5528 := complexTendstoNhdsDef_3 aux_sym_5470 K aux_sym_5243 hll
  let aux_sym_5333 := complexDef_501 h_step_5528 K (fun m i => aux_sym_2554 m (qq i)) (fun i => aux_sym_9700 (qq i)) (fun m i => hCf m (qq i))
  have aux_sym_4595 : ∀ C : ℝ, aux_sym_7508 S (fun m x => ∀ i : Fin K,
      ‖aux_sym_2554 m (qq i) * aux_sym_2758 (∑ l, ((aux_sym_9700 (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [h_step_41736, h_step_35244, exp_le_lem_313 hT C] with m hm aux_sym_3668 aux_sym_1236 x hx i
    by_cases hi : qq i ∈ h_step_2803
    · have h_step_290 := (Finset.mem_filter.mp hi).1
      have aux_sym_5010 := (Finset.mem_filter.mp hi).2
      have ha := aux_sym_3668 _ h_step_290
      have ha0 := aux_sym_3668 _ aux_sym_2439
      have e : aux_sym_2554 m (qq i) * aux_sym_2758 (∑ l, ((aux_sym_9700 (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.aux_sym_344 m x.2) (qq i).2 / (α q0 m * mono (ρ.aux_sym_344 m x.2) q0.2) := by
        simp only [aux_sym_2554, aux_sym_9700, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact complex_sum_lem_16 ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.aux_sym_344 m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (ne_zero_of_complex_lem_27 (ne_zero_of_complex_lem_60 ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ h_step_290 aux_sym_5010).le.trans (mul_le_mul_of_nonneg_right aux_sym_1236 hden.le)
    · simp only [aux_sym_2554, aux_sym_9700, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖aux_sym_2758 0‖ = 1 := by simp [aux_sym_2758]
      rw [this, mul_one]; exact aux_sym_1236
  have hAF : aux_sym_7570 T aux_sym_5333 S := of_complex_norm_lem_29 K _ _ _ (of_complex_tendsto_lem_7 K aux_sym_5243 hll (of_complex_tendsto_lem_7 r' lp aux_sym_2101 hA)) aux_sym_4595
  have aux_sym_2847 : ∀ m (y : X N ℓ) (k : Fin ρ.r), (aux_sym_5333.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (aux_sym_5243 m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have aux_sym_9065 : ∀ m (y : X N ℓ) (k : Fin r'), (aux_sym_5333.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (aux_sym_5243 m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have aux_sym_3979 : ∀ m (y : X N ℓ) (i : Fin K), (aux_sym_5333.arg m y).1 (Fin.natAdd (ρ.r + r') i) = aux_sym_5243 m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (aux_sym_5243 m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (aux_sym_5333.arg m y).2.1 (Fin.castAdd K j) = ρ.aux_sym_344 m y.2 j := by
    intro m y j
    show (complexDef_501 h_step_5528 K _ _ _).aux_sym_344 m y.2 (Fin.castAdd K j) = _
    rw [complex_sum_lem_27]; exact Fin.append_left (h_step_5528.aux_sym_344 m y.2) _ j
  have aux_sym_9789 : ∀ m (y : X N ℓ) (i : Fin K), (aux_sym_5333.arg m y).2.1 (Fin.natAdd ρ.p i) =
      aux_sym_2554 m (qq i) * aux_sym_2758 (∑ l, ((aux_sym_9700 (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (complexDef_501 h_step_5528 K _ _ _).aux_sym_344 m y.2 (Fin.natAdd ρ.p i) = _
    rw [complex_sum_lem_27]; exact Fin.append_right (h_step_5528.aux_sym_344 m y.2) _ i
  have h_step_25415 : AuxNs62 aux_sym_5333 ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (complex_analytic_of_norm_lem_11 fun k => ?_) (complex_analytic_of_norm_lem_11 fun j => ?_)
      · exact analytic_lem_2 (E := (Fin aux_sym_5333.r → ℂ) × (Fin aux_sym_5333.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact analytic_lem_2 (E := (Fin aux_sym_5333.r → ℂ) × (Fin aux_sym_5333.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (aux_sym_2847 m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', h_step_44902, -⟩ := h_step_30421 N ℓ T hT S s aux_sym_5333 π A P h_step_18195 (aux_lem_23191 ℓ aux_sym_5333 ρ π h_step_25415 h_step_35311) hAF
  let h_step_3789 : Fin K → aux_sym_5333.W N → ℂ := fun i w =>
    if qq i ∈ h_step_48577 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ h_step_2803 then w.2.1 (Fin.natAdd ρ.p i) else 0
  let aux_sym_7638 : aux_sym_5333.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), aux_sym_4070 s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : aux_sym_5333.W N → ℂ := fun w =>
    ∑ i : Fin K, h_step_3789 i w * mono (aux_sym_4070 s (A w.2.2)) (qq i).1 * U (qq i) (aux_sym_7638 w)
  have h_step_44536 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => card_sum_eq_of_finset_lem Af f
  have aux_sym_8385 : AnalyticAt ℂ aux_sym_7638 0 := by
    refine AnalyticAt.prod (complex_analytic_of_norm_lem_11 fun k => ?_) (AnalyticAt.prod (complex_analytic_of_norm_lem_11 fun k => ?_)
      (AnalyticAt.prod ?_ (complex_analytic_of_norm_lem_11 fun j => ?_)))
    · exact analytic_lem_2 (E := aux_sym_5333.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analytic_lem_2 (E := aux_sym_5333.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analytic_lem_2 (E := aux_sym_5333.W N)
        (linearMapComplexDef_20 s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact analytic_lem_2 (E := aux_sym_5333.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have h_step_40527 : aux_sym_7638 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show aux_sym_4070 s (A 0) = 0
    rw [map_zero]; rfl
  have h_step_36029 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (aux_sym_7638 w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (h_step_55426 i)).1 aux_sym_8385 h_step_40527
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : aux_sym_5333.W N => mono (aux_sym_4070 s (A w.2.2)) α') 0 := fun α' =>
    complex_analytic_of_norm_lem_5 (fun k => analytic_lem_2 (E := aux_sym_5333.W N) (LinearMap.proj k ∘ₗ linearMapComplexDef_20 s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have h_step_36023 : ∀ i, AnalyticAt ℂ (h_step_3789 i) 0 := by
    intro i
    by_cases h1 : qq i ∈ h_step_48577
    · have : h_step_3789 i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [h_step_3789, if_pos h1]
      rw [this]
      exact analyticAt_const.add (analytic_lem_2 (E := aux_sym_5333.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ h_step_2803
      · have : h_step_3789 i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [h_step_3789, if_neg h1, if_pos h2]
        rw [this]
        exact analytic_lem_2 (E := aux_sym_5333.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : h_step_3789 i = fun _ => 0 := by
          funext w; simp only [h_step_3789, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have h_step_53316 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((h_step_36023 i).mul (hmono _)).mul (h_step_36029 i)
  have h_step_50709 : aux_sym_2032 A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (aux_sym_6659 s (A w.2.2)))
    simp only [Φ', aux_sym_7638, h_step_3789, LinearEquiv.apply_symm_apply, eq_of_complex_lem_559]
  have h_step_17661 : aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.aux_sym_344 m y.2) q0.2 * Φ' (aux_sym_5333.arg m y)) := by
    filter_upwards [hID, h_step_35244, hAn] with m hm hm1 aux_sym_3668 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have h_step_47175 : aux_sym_7638 (aux_sym_5333.arg m y) = (ρ.lam m, lp m, aux_sym_4070 s (A y.1), ρ.aux_sym_344 m y.2) :=
      Prod.ext (funext fun k => aux_sym_2847 m y k) (Prod.ext (funext fun k => aux_sym_9065 m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have h_step_38277 : ∀ i, h_step_3789 i (aux_sym_5333.arg m y) = (if qq i ∈ h_step_48577 then μ (qq i) m else
        if qq i ∈ h_step_2803 then aux_sym_2554 m (qq i) * aux_sym_2758 (∑ l, ((aux_sym_9700 (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [h_step_3789, aux_sym_3979, aux_sym_9789, aux_sym_5243]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, h_step_3789 i (aux_sym_5333.arg m y) * mono (aux_sym_4070 s (A y.1)) (qq i).1 *
      U (qq i) (aux_sym_7638 (aux_sym_5333.arg m y))
    simp only [h_step_38277, h_step_47175]
    rw [← h_step_44536, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 aux_sym_2439
    have aux_sym_7333 : mono (ρ.aux_sym_344 m y.2) q0.2 ≠ 0 := ne_zero_of_complex_lem_27 (ne_zero_of_complex_lem_60 ρ m _) _
    by_cases h1 : qq i ∈ h_step_48577
    · have aux_sym_5010 := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [aux_sym_5010]
      field_simp
    · by_cases h2 : qq i ∈ h_step_2803
      · have h_step_290 := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ h_step_290
        simp only [if_neg h1, if_pos h2]
        have e : aux_sym_2554 m (qq i) * aux_sym_2758 (∑ l, ((aux_sym_9700 (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.aux_sym_344 m y.2) (qq i).2 / (α q0 m * mono (ρ.aux_sym_344 m y.2) q0.2) := by
          simp only [aux_sym_2554, aux_sym_9700, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact complex_sum_lem_16 ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ aux_sym_1633 := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := aux_sym_3668 _ (h_step_55426 i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : aux_sym_7508 S (fun m x => Φ' (aux_sym_5333.arg m x) = 0) := by
    filter_upwards [h_step_17661, hz, h_step_35244] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have h_step_10306 : α q0 m * mono (ρ.aux_sym_344 m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 aux_sym_2439) (ne_zero_of_complex_lem_27 (ne_zero_of_complex_lem_60 ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left h_step_10306
  have h_step_46236 : Af.filter (fun q => q ∈ h_step_48577) = h_step_48577 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans h_step_38184)]
  have h_step_39849 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (aux_sym_287 s c)) =
      ∑ q ∈ h_step_48577, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have aux_sym_3877 : aux_sym_4070 s (A (u • A.symm (aux_sym_287 s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, eq_of_complex_lem_574, eq_of_complex_lem_1098]
    have h_step_46137 : aux_sym_7638 (0, 0, u • A.symm (aux_sym_287 s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin aux_sym_5333.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin aux_sym_5333.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        aux_sym_4070 s (A (u • A.symm (aux_sym_287 s c))), fun j => (0 : Fin aux_sym_5333.p → ℂ) (Fin.castAdd K j))) = _
      rw [aux_sym_3877]; rfl
    have aux_sym_10234 : ∀ j, ((0, 0, u • A.symm (aux_sym_287 s c)) : aux_sym_5333.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (aux_sym_287 s c)) : aux_sym_5333.W N).2.1 j = 0 := fun j => rfl
    rw [← h_step_46236, Finset.sum_filter, ← h_step_44536]
    show ∑ i : Fin K, h_step_3789 i (0, 0, u • A.symm (aux_sym_287 s c)) *
      mono (aux_sym_4070 s (A (u • A.symm (aux_sym_287 s c)))) (qq i).1 * U (qq i) (aux_sym_7638 (0, 0, u • A.symm (aux_sym_287 s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_sym_3877, h_step_46137]
    by_cases h1 : qq i ∈ h_step_48577
    · simp only [h_step_3789, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ h_step_2803
      · simp only [h_step_3789, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [h_step_3789, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ h_step_48577, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have h_step_37150 : q ∈ Af := h_step_38184 (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q h_step_37150).1.continuousAt hc.continuousAt rfl, (hU q h_step_37150).2⟩
  have hinj : Set.InjOn Prod.fst (h_step_48577 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have h_step_27981 : q0 ∈ h_step_48577 := Finset.mem_filter.mpr ⟨aux_sym_2439, rfl⟩
  have h_step_3109 : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[aux_sym_10496] fun _ => (1 : ℂ) := by
      filter_upwards [h_step_35244] with m hm
      simp only [μ, if_pos h_step_27981]
      exact div_self (hm q0 aux_sym_2439)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact aux_lem_29431 h_step_42688 h_step_41889 hT hB h_step_39148 h_step_44902 h_step_53316 h_step_50709 hzero' h_step_48577 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, h_step_27981, by rw [h_step_3109]; exact one_ne_zero⟩ h_step_39849

end

end aux_sym_2662.F.AuxNs2840

namespace aux_sym_2662.F

noncomputable section

open Filter Topology aux_sym_2662.F.AuxNs2840

theorem aux_lem_11063 (aux_sym_4641 : aux_sym_4354) (h_step_42688 : tendstoEventuallyNhdsDef) (h_step_30421 : linearMapComplexTendstoDef_2) (h_step_22299 : complexTendstoEventuallyDef_3) (h_step_41889 : tendstoEventuallyFilterDef) : auxDef_12942 := by
  intro h_step_51266 N ℓ s T hT S π A P Φ hB h_step_39148 h_step_18195 hΦ hD h_step_23016
  classical
  obtain ⟨-, h_step_41303, -, -⟩ := h_step_51266
  obtain ⟨ρ, h_step_13061, x0, h_step_35311, hA, h_step_7447, hD1, h_step_8888, hx0, hγ⟩ :=
    aux_decl_337 aux_sym_4641 h_step_22299 hT hB h_step_18195.2.1 hΦ hD
  obtain ⟨r', lp, aux_sym_2101, Af, a, U, hinj, hU, h_step_13924⟩ := aux_sym_216 h_step_42688 h_step_41303 hT h_step_39148 hA h_step_7447 hD1 x0 hx0 hγ
  have hID : aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (aux_sym_4070 s (A y.1)) q.1 * mono (ρ.aux_sym_344 m y.2) q.2 *
        U q (ρ.lam m, lp m, aux_sym_4070 s (A y.1), ρ.aux_sym_344 m y.2)) := by
    filter_upwards [h_step_13924] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← h_step_8888]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let aux_sym_1633 := Af.filter (fun q => ∀ᶠ m in aux_sym_10496, α q m ≠ 0)
  have h_step_35244 : ∀ᶠ m in aux_sym_10496, ∀ q ∈ aux_sym_1633, α q m ≠ 0 :=
    (Filter.eventually_all_finset aux_sym_1633).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in aux_sym_10496, ∀ q ∈ Af, q ∉ aux_sym_1633 → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ aux_sym_1633
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in aux_sym_10496, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have h_step_50926 : aux_sym_1633.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have aux_sym_3246 : ∀ᶠ m in aux_sym_10496, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h_step_23016.and hID).and aux_sym_3246).and (eventually_nonempty_lem_2 hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.aux_sym_344 m x.2) q.2‖
  let aux_sym_5369 : {q // q ∈ aux_sym_1633} → AuxNs274 N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ aux_sym_1633, σ m x q ≤ σ m x i.1)
  have h_step_53702 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ i, x ∈ aux_sym_5369 i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, aux_sym_2439, hmax⟩ := Finset.exists_max_image aux_sym_1633 (σ m x) h_step_50926
    exact ⟨⟨q0, aux_sym_2439⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, aux_sym_2439⟩, S1, hS1, hB1, h_step_2932⟩ := h_step_41889 (X N ℓ) T hT S {q // q ∈ aux_sym_1633} aux_sym_5369 hB h_step_53702
  have h_step_21920 : aux_sym_7508 S1 (fun m x => ∀ q ∈ aux_sym_1633, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_2932 m hx)).2
  let h_step_31862 : Option {q // q ∈ aux_sym_1633} → AuxNs274 N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ aux_sym_1633, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-aux_sym_5128 T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-aux_sym_5128 T m) * σ m x q0 ≤ σ m x i.1)
  have h_step_18925 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S1 m, ∃ o, x ∈ h_step_31862 o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ aux_sym_1633, q.2 ≠ q0.2 ∧ Real.exp (-aux_sym_5128 T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, aux_sym_7370, hS2, aux_sym_4104, h_step_39687⟩ := h_step_41889 (X N ℓ) T hT S1 (Option {q // q ∈ aux_sym_1633}) h_step_31862 hB1 h_step_18925
  have hsub : AuxNs3941 aux_sym_7370 S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨aux_sym_7370, hsub, aux_sym_4104, Or.inl ?_⟩
    have hi : aux_sym_7508 aux_sym_7370 (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-aux_sym_5128 T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_39687 m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (eventually_nonempty_lem_2 hT aux_sym_4104).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (h_step_39687 m hx)).2.1
    have hk : aux_sym_10288 ρ.κ i.1.2 ≠ aux_sym_10288 ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) aux_sym_2439, rfl⟩ heq)
    exact of_complex_eventually_lem_8 ρ (α i.1) (α q0) i.1.2 q0.2 hk (h_step_35244.mono fun m hm => hm _ i.2)
      (h_step_35244.mono fun m hm => hm _ aux_sym_2439)
      (aux_lem_8854 (aux_lem_25635 h_step_21920 hS2) fun m x h => h _ i.2)
      (aux_lem_8854 hi fun m x h => h.2)
  | none =>
    have h_step_41736 : aux_sym_7508 aux_sym_7370 (fun m x => ∀ q ∈ aux_sym_1633, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-aux_sym_5128 T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_step_39687 m hx)).2
    obtain ⟨η, hη, h_step_13568⟩ := h_step_39148
    have h_step_19444 : aux_decl_562 T aux_sym_7370 s π A P := ⟨h_step_18195.1, fun C => aux_lem_25635 (h_step_18195.2.1 C) hsub,
      fun j => ⟨(h_step_18195.2.2 j).1, (h_step_18195.2.2 j).2.1, (h_step_18195.2.2 j).2.2.1,
        aux_lem_25635 (h_step_18195.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨aux_sym_9301, h3, aux_sym_8842, aux_sym_9278⟩ := aux_decl_447 h_step_42688 h_step_41889 h_step_30421 hT aux_sym_4104 ⟨η, hη, aux_lem_25635 h_step_13568 hsub⟩ h_step_19444
      (aux_lem_8854 (aux_lem_25635 h_step_23016 hsub) fun m x h => h.1) h_step_35311 (fun C => aux_lem_25635 (hA C) hsub) aux_sym_2101 hU
      (aux_lem_25635 hID hsub) aux_sym_1633 (Finset.filter_subset _ _) q0 aux_sym_2439 h_step_35244 hAn (aux_lem_25635 h_step_21920 hS2) h_step_41736
    exact ⟨aux_sym_9301, fun m => (h3 m).trans (hsub m), aux_sym_8842, Or.inr aux_sym_9278⟩

end

end aux_sym_2662.F
