import Proofs.MvPolynomial.MvpolyMatrixDet28

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_5247
variable {n : ℕ}

def aux_decl_368 (A : E n →L[ℝ] E n) : ℂ := (aux_sym_211 (A - aux_sym_19 A)).det

theorem aux_sym_378 (X : E n →L[ℝ] E n) : auxDef_5531 (X - aux_sym_19 X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [aux_sym_19, aux_sym_5531, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem aux_eq_lem_13004 : aux_sym_211 (.id ℝ (E n)) = 1 := by
  ext i j
  simp [aux_sym_211, Pi.single_apply, Matrix.one_apply]

theorem aux_decl_22 : Continuous (aux_decl_368 : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((aux_sym_5531 n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : detComplexNormDef)
include g
theorem det_eq_lem_68 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) (X : E n →L[ℝ] E n) : aux_decl_368 (A ∘L X) = (aux_sym_211 A).det * aux_decl_368 X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [aux_decl_368, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, aux_decl_368]
theorem det_eq_lem_46 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) (X : E n →L[ℝ] E n) : aux_decl_368 (X ∘L A) = aux_decl_368 X * (aux_sym_211 A).det := by
  rw [aux_decl_368, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (aux_sym_378 X)).2.2.1, Matrix.det_mul, aux_decl_368]
theorem aux_eq_lem_14397 : aux_decl_368 (.id ℝ (E n)) = 1 := by
  rw [aux_decl_368, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, aux_eq_lem_13004, Matrix.det_one]
end

variable {Z₀ Z : AuxNs6851 n}
def aux_decl_190 (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  aux_decl_368 (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem continuous_eq_lem_8 (g : detComplexNormDef) (d : auxDef_5440) (x : Z.M) : aux_decl_190 (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg aux_decl_368 this).trans (aux_eq_lem_14397 g)

theorem aux_decl_367 (g : detComplexNormDef) (d : auxDef_5440) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : AuxStruct121 n Z₀.M} {c : AuxStruct121 n Z.M} (h₀ : complexDerivDef_28 c₀) (h : complexDerivDef_28 c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    aux_decl_190 Φ x * (aux_sym_211 (toP c₀ (c₀ x))).det = (aux_sym_211 (toP c (c (Φ x)))).det * aux_decl_368 A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (auxDef_3953 c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [auxDef_3953, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have aux_sym_5663 := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [aux_decl_190, q.fderiv_eq, aux_sym_5663.fderiv, det_eq_lem_68 g (((d n Z).1 c h).2 _ (c.map_source m)).1, det_eq_lem_46 g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, aux_eq_lem_13004, Matrix.det_one, mul_one]

def aux_sym_8606 (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M) (l r : Z₀.M → ℂ), complexDerivDef_28 c₀ ∧ complexDerivDef_28 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, aux_decl_190 Φ x' * (aux_sym_211 (toP c₀ (c₀ x'))).det =
      (aux_sym_211 (toP c (c (Φ x')))).det * l x' ∧ (aux_sym_211 (toP c₀ (c₀ x'))).det ≠ 0 ∧ aux_decl_190 Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem aux_sym_196 {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : auxDef_2363 a Z₀ Γ₀) (h : ∀ x, aux_sym_8606 a Γ₀ Γ Φ x) :
    detComplexContinuousDef_2 a Γ₀ Γ Φ := by
  have d0 : ∀ x, aux_decl_190 Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, aux_sym_6612, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at aux_sym_6612
    exact lt_irrefl _ aux_sym_6612
  refine ⟨fun x => (aux_decl_190 Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / aux_decl_190 Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, aux_sym_6612, e⟩ := h x
  have aux_sym_7933 : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl aux_sym_6612)).div cl aux_sym_7933.self_of_nhds).congr ?_⟩
  filter_upwards [e, aux_sym_7933] with x' q z
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q
  have := d0 x'
  rw [aux_sym_4257, Pi.div_apply, mul_div_assoc', div_div, aux_sym_1323, mul_div_mul_left _ _ (left_ne_zero_of_mul (aux_sym_1323 ▸ mul_ne_zero this aux_sym_1492))]

end aux_sym_5247
open aux_sym_5247

theorem aux_lem_32831 : AuxStruct12 → detComplexEventuallyDef_2 → auxDef_1927 := by
  intro K aux_sym_6643 n a B _ _ _ O Z s Φ Γ hs hp H
  have aux_sym_6886 := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, aux_sym_8606 a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => aux_sym_196 aux_sym_6886 fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, h_step_36445, h_step_31792, h₀, hc, h_step_47868, cF, m, aux_sym_4757, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => aux_decl_368 (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / aux_sym_4476 a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have h_step_29667 : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (aux_decl_22.comp_continuousOn
    ((h_step_47868.continuousOn_fderiv_of_isOpen h_step_36445 (by simp)).clm_comp continuousOn_const)).continuousAt (h_step_36445.mem_nhds h)
  have aux_sym_2847 : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (aux_sym_6643 n a _ _ aux_sym_6886).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (h_step_36445.mem_nhds h)).mul ((h_step_29667 _ h).pow a)).div
      (ContinuousAt.comp (g := aux_sym_4476 a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → aux_decl_190 (Φ t) x' * (aux_sym_211 (toP c₀ (c₀ x'))).det =
      (aux_sym_211 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (aux_sym_211 (toP c₀ (c₀ x'))).det ≠ 0 ∧
        aux_decl_190 (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := aux_decl_367 K.aux_sym_4746 K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((h_step_47868.contDiffAt (h_step_36445.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (h_step_36445.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : aux_decl_190 (Φ t) x' * (aux_sym_211 (toP c₀ (c₀ x'))).det = (aux_sym_211 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (aux_sym_211 (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((aux_sym_6643 n a _ _ aux_sym_6886).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, aux_sym_7858⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow aux_sym_6886.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← aux_sym_7858, ← e2, aux_sym_4476, aux_sym_4476, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (aux_decl_190 _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m aux_sym_4757).2.2, hs, continuous_eq_lem_8 K.aux_sym_4746 K.D1, one_pow, one_mul]
    exact div_self (aux_sym_6886.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (aux_sym_2847 x m _ aux_sym_4757)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (h_step_36445.mem_nhds aux_sym_4757), T.eventually pos]
    with z m' h aux_sym_6612 ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (h_step_29667 _ h).tendsto.comp T', (aux_sym_2847 _ m' _ h).tendsto.comp T', aux_sym_6612, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (h_step_36445.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end aux_sym_7646.aux_sym_8701
