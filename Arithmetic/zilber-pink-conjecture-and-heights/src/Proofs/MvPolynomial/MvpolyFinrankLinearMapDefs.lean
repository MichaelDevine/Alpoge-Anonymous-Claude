import Proofs.MvPolynomial.MvpolyFinrankLinearMapEqZero

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs394
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure AuxStruct302 (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  aux_sym_8220 : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  aux_sym_2030 : ∀ (w : E) (a b : ι), ∃ Q, AuxNs2025 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def AuxNs235 {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, AuxNs2025 k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def aux_decl_194 (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem AuxStruct302.aux_lem_345 {φ : E → ι → ℂ} (h : AuxStruct302 φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.aux_sym_8220 z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem AuxStruct302.aux_lem_28 {φ : E → ι → ℂ} (h : AuxStruct302 φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem AuxStruct302.complex_exists_lem_4 {φ : E → ι → ℂ} (h : AuxStruct302 φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (aux_decl_194 φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v aux_sym_6589 => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using aux_sym_6589
  obtain ⟨e1, e2⟩ := h.aux_sym_8220 _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem eq_of_complex_lem_926 {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem aux_sym_4632 {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : AuxStruct302 φ) (h' : AuxStruct302 φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : AuxNs235 φ p K) (hd' : AuxNs235 φ' p' K)
    (aux_sym_5649 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), aux_decl_194 φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, h_step_41229, hi₁⟩ := h.complex_exists_lem_4 (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := aux_eq_lem_11534 hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have h_step_2295 : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := aux_lem_244 (t.hasStrictFDerivAt.comp (1, 0) h_step_41229)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have aux_sym_2099 : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, h_step_33782⟩ := hrel (W i)
    refine mvpoly_complex_ne_zero_lem_20 (fun z => W i (φ z)) (fun l P hP h0 aux_sym_6589 => ?_) k F hF0 hF h_step_33782
    refine aux_eq_zero_lem_2106 h0 (hr₁.mono fun u hu => ⟨W i (aux_decl_194 φ (r₁ u)), hu, ?_⟩)
    rw [aux_decl_194, map_smul, eq_of_mvpoly_lem_166 hP, aux_sym_6589, mul_zero]
  choose l Q hl hQ h_step_40344 h_step_22423 using aux_sym_2099
  have aux_sym_4336 : AuxNs2025 (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    AuxNs2025.aux_decl_100 Finset.univ fun i => eval_of_mvpoly_linear_map_lem (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := prod_ne_zero_of_complex_deriv_lem Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (complex_deriv_of_mvpoly_lem_6 (pderiv none (Q i))).comp ((W i).differentiable.comp h.aux_lem_28)
      exact this) h_step_22423
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ aux_sym_4336 hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have h_step_14988 : ∀ i (q : ℂ × E), eval (W i (aux_decl_194 φ' q)) (Q i) = 0 := by
    intro i q
    have hf := eval_of_mvpoly_linear_map_lem (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, aux_sym_4847⟩ := aux_sym_5649 c
      have h1 := h_step_40344 i (p c)
      rw [aux_sym_4847, map_smul, eq_of_mvpoly_lem_166 (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [aux_decl_194, map_smul, eq_of_mvpoly_lem_166 (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, aux_sym_4847⟩ := aux_sym_5649 a
  have hx : aux_decl_194 φ' (s, p' a) = φ (p a) := aux_sym_4847.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((mvpolyComplexEvalDef_20 (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (eval_of_mvpoly_complex_lem_2 (Q i) _).comp _ (W i).hasStrictFDerivAt
  have aux_sym_5181 : ∀ v, t v = 0 → (∀ i, mvpolyComplexEvalDef_20 (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v aux_sym_6589 hq
    ext i
    have := hq i
    rw [mvpoly_eval_eq_of_complex_lem_12, Fintype.sum_option] at this
    simp only [hWs, aux_sym_6589, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h_step_2295] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := nhds_mem_of_complex_lem_3 hΨ ((injective_iff_map_eq_zero _).2 fun v aux_sym_6589 =>
    aux_sym_5181 v (congrArg Prod.fst aux_sym_6589) fun i => congrFun (congrArg Prod.snd aux_sym_6589) i)
  obtain ⟨D', hD', hi'⟩ := h'.complex_exists_lem_4 (s, p' a) hs
  have h_step_21209 : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v aux_sym_6589 => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (aux_sym_5181 _ aux_sym_6589 fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((mvpolyComplexEvalDef_20 (Q i) (W i (φ (p a)))).comp (W i))
        (aux_decl_194 φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ aux_decl_194 φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact h_step_14988 i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := aux_lem_244 (t.hasStrictFDerivAt.comp (s, p' a) hD') h_step_21209 hdim
  simp only [hx] at hr hr0 hrd
  have h_step_20473 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.aux_lem_28 _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) h_step_20473
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.aux_lem_28 _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), aux_decl_194 φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (aux_decl_194 φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, h_step_20473.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (h_step_14988 i _).trans (h_step_40344 i z).symm

theorem aux_lem_12180 {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : AuxStruct302 φ) (h' : AuxStruct302 φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (h_step_17156 : 16 ≤ K) (hd : AuxNs235 φ p K) (hd' : AuxNs235 φ' p' K)
    (aux_sym_5649 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, h_step_43690, h_step_32322, hψ⟩ := aux_sym_4632 h h' hdim hrel hk hK hd hd' aux_sym_5649
  obtain ⟨b₀, hb₀⟩ := h.aux_lem_345 ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.aux_lem_345 ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.aux_lem_345 (p' a)
  choose Q hQ aux_sym_1855 using fun i => h.aux_sym_2030 (p a) i b₀
  choose Q' hQ' h_step_13649 using fun i => h'.aux_sym_2030 (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 h_step_17156 _ (((hQ' i).mul (hQ j)).aux_sym_60 ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, aux_sym_538⟩ := aux_sym_5649 c
    obtain ⟨r, -, aux_sym_5656⟩ := aux_sym_5649 (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at aux_sym_5656
    have hi := aux_sym_1855 i (p c)
    have hj := aux_sym_1855 j (p c)
    rw [aux_sym_538, (hQ i).eq_of_complex_lem_794, aux_sym_5656] at hi
    rw [aux_sym_538, (hQ j).eq_of_complex_lem_794, aux_sym_5656] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← h_step_13649 i, ← h_step_13649 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.aux_lem_28.continuous
  have hc' := h'.aux_lem_28.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [h_step_43690] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := h_step_43690 ▸ h_step_32322.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have aux_sym_3228 : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [aux_sym_3228] using this.tendsto (p a)
  have aux_sym_9222 : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [aux_sym_3228] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have aux_sym_8421 : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp aux_sym_9222
  have aux_sym_9739 : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div aux_sym_8421 ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.complex_exists_lem_4 (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := nhds_mem_of_complex_lem_3 hD' hi'
  have h_step_3655 : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, aux_sym_8421.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (aux_sym_9739.prodMk_nhds aux_sym_9222).eventually hU] with z e1 e2 m0 m1 aux_sym_1112 u1 aux_sym_8753
    refine congrArg Prod.snd (hinj u1 aux_sym_8753 (e2.trans (eq_of_complex_lem_926 aux_sym_1112 fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← h_step_13649 a₁, ← h_step_13649 j] at g
    have hi := aux_sym_1855 a₁ z
    have hj := aux_sym_1855 j z
    rw [← e1, aux_decl_194, (hQ _).eq_of_complex_lem_794] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have aux_sym_6653 : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have aux_sym_8385 := eventually_nhds_eq_of_complex_lem_6 aux_sym_6653.hasFDerivAt (by simp [h_step_43690]) ((tr.eventually h_step_3655).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have aux_sym_2099 : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.aux_lem_28
    have d2 := h'.aux_lem_28
    refine eq_zero_of_complex_deriv_lem_4 (a := 0) (by fun_prop) ?_
    filter_upwards [aux_sym_8385, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, aux_decl_194]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.aux_lem_345 z
  obtain ⟨j, hj⟩ := h'.aux_lem_345 (R z + (p' a - R (p a)))
  have aux_sym_6094 : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine eq_of_complex_lem_926 hi fun c => ?_
    have := aux_sym_2099 i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, aux_sym_6094⟩
  rw [aux_sym_6094, h0, zero_smul, Pi.zero_apply]

end aux_sym_9078.AuxNs394
