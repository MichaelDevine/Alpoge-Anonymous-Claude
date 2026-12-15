import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
import Proofs.CoreArithmetic.CoreArithmeticNs3748CoreArithmeticExists
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs3748
variable {n N d k : ℕ} {J : Type}
section
variable {Z : MatrixLinearNs2890 n} {G ξ : J → MatrixLinearNs2040 N} {ε : Z.M → CoreArithmeticNs1920 N} {κ : Z.M → ℝ → CoreArithmeticNs1920 N} {c c' : ComplexAnalyticNs64 n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def PolynomialRingsNs280 (G ξ : J → MatrixLinearNs2040 N) (ε : Z.M → CoreArithmeticNs1920 N) (κ : Z.M → ℝ → CoreArithmeticNs1920 N) (c : ComplexAnalyticNs64 n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), matrix_linear_iff_of_submodule_lem_24 (γ τ) = κ (c.symm y) τ

theorem val_lt_lem_294 (pt : IsTensorLiouvilleEventuallyPred8) (h : PolynomialRingsNs280 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), PolynomialRingsNs280 G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 polynomial_rings_le_lem_1128 e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, polynomial_rings_le_lem_1128]

theorem core_arithmetic_eventually_lem_132 (pt : IsTensorLiouvilleEventuallyPred8) (h : PolynomialRingsNs280 G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, PolynomialRingsNs280 G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (val_lt_lem_294 pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem matrix_linear_le_lem_2338 (fl : IsDerivSumIffPred2) (h : PolynomialRingsNs280 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (tensorLiouvilleDef_46 p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem absMeasurableDef (fl : IsDerivSumIffPred2) {y : E n} (i : IsDerivEqZeroPred8 p y) (w : E n) : tensorLiouvilleDef_46 p (fun _ => Y y + fderiv ℂ p y w) y = w + tensorLiouvilleDef_46 p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + tensorLiouvilleDef_46 p Y y) = Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (tensorLiouvilleDef_162 (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem artin_galois_eq_lem_3092 (fl : IsDerivSumIffPred2) (pt : IsTensorLiouvilleEventuallyPred8) (h : PolynomialRingsNs280 G ξ ε κ c W p Y x) (h' : PolynomialRingsNs280 G ξ ε κ c' W' p' Y' x) :
    (W' + tensorLiouvilleDef_46 p' Y') (c' x) = mvpoly_poly_eq_lem_4 c c' (c x) ((W + tensorLiouvilleDef_46 p Y) (c x)) := by
  obtain ⟨-, a, s, polynomialRingsDef_692, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, matrixLinearDef_936, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', h_step_hyp_38706, matrix_linear_exists_lem_712, h_eq_hyp_9582⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at h_eq_hyp_9582
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_86 (s := s (c x)) g1 matrix_linear_exists_lem_712 (h_step_hyp_38706.trans_ne i'.2.1.1) (by rw [matrixLinearDef_936, h_step_hyp_38706, z])
    ((g2.and h_eq_hyp_9582).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a polynomialRingsDef_692 (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [matrixLinearDef_936]))
  rw [e, absMeasurableDef fl i.1, absMeasurableDef fl i'.1] at this
  exact this

theorem core_arithmetic_eq_lem_22556 {μ ν : Z.M → E n →L[ℝ] E n} (h : ConvexMeasureNs16 μ c W x) (h' : ConvexMeasureNs16 ν c W' x) : ConvexMeasureNs16 (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : convexMeasureDef_224 (μ + ν) c y = convexMeasureDef_224 μ c y + convexMeasureDef_224 ν c y := by
    simp only [convexMeasureDef_224, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, norm_sum_le_lem (X + Y) = norm_sum_le_lem X + norm_sum_le_lem Y := fun X Y => core_arithmetic_eq_lem_13466 _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem core_arithmetic_exists_of_log_surj_lem (fl : IsDerivSumIffPred2) (pt : IsTensorLiouvilleEventuallyPred8) (co : IsTensorLiouvilleEventuallyPred) (κ : Z.M → ℝ → CoreArithmeticNs1920 N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : IsTensorLiouvilleExistsPred34 (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, PolynomialRingsNs280 G ξ ε κ c W p Y x → ConvexMeasureNs16 μ' c W x) ∧
      ((∀ x, ∃ c W p Y, PolynomialRingsNs280 G ξ ε κ c W p Y x) → ∀ μ, IsTensorLiouvilleExistsPred34 (n := n) d G ξ ε μ → IsConvexMeasureExistsPred22 (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, PolynomialRingsNs280 G ξ ε κ c W p Y x ∧ U = W + tensorLiouvilleDef_46 p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, matrix_linear_le_lem_2338 fl h, val_lt_lem_294 pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + tensorLiouvilleDef_46 p' Y') (c' (c.symm y)) - mvpoly_poly_eq_lem_4 c c' y ((W + tensorLiouvilleDef_46 p Y) y) = 0 := by
      filter_upwards [val_lt_lem_294 pt h, (c.tendsto_symm h.1.2.1.1).eventually (core_arithmetic_eventually_lem_132 pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := artin_galois_eq_lem_3092 fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, PolynomialRingsNs280 G ξ ε κ c W p Y x → ConvexMeasureNs16 (μ₀ + ν) c W x := fun c W p Y x h => by
    have := core_arithmetic_eq_lem_22556 (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -tensorLiouvilleDef_46 p Y + (W + tensorLiouvilleDef_46 p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact artin_galois_eq_lem_3092 fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → MatrixLinearNs2040 N} {O : Set (E k)} {Z : E k → MatrixLinearNs2890 n} {ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : ComplexAnalyticNs64 n (Z s).M} {c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def IsNormLePred22 (ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : CoreArithmeticNs1920 N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem matrix_linear_eq_lem_14106 (m : TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → MatrixLinearNs2040 N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      PolynomialRingsNs280 (G t) ξ (ε t) (IsNormLePred22 ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := core_arithmetic_eq_lem_90 m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, core_arithmetic_le_lem_2850⟩
  rw [(m.eq t y hy).1]
  refine core_arithmetic_le_lem_4728.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨deriv_eq_lem_828 m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (cont_eventually_lem_4 m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact matrix_linear_eq_lem_10438 m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [IsNormLePred22, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end CoreArithmeticNs3748

open CoreArithmeticNs3748 in
theorem core_arithmetic_eq_lem_20782 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleEventuallyPred → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred18 → IsTensorLiouvilleEventuallyPred6 → IsTensorLiouvilleExistsPred60 := by
  intro fl pt co polynomial_rings_eq_lem_1228 polynomial_rings_mem_lem_312 cl n N k d a b J _ U G Z ε lin_indep_exists_lem pj s hs
  obtain ⟨O, h_step_hyp_61580, schemesCurvesDef_228, h_mem_hyp_836, Φ, mv⟩ := polynomial_rings_mem_lem_312 n N k d a b J U G Z ε lin_indep_exists_lem pj s hs
  have vr := polynomial_rings_eq_lem_1228.2 n N k d a b J U G Z ε lin_indep_exists_lem pj
  have artin_galois_eq_lem_276 := fun D c₀ c φ P (m : TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => matrix_linear_eq_lem_14106 m t v hy ((vr t (h_mem_hyp_836 t.2) v).2 (c t) P _ (m.artin_galois_prop_lem_1672 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, PolynomialRingsNs280 (G t) (derivCoeffSumDef d G t v) (ε t) (IsNormLePred22 ε Φ ⟨t, h⟩ v) c W p Y x → ConvexMeasureNs16 μ' c W x) ∧
      ∀ μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (h_mem_hyp_836 h) v).1
      obtain ⟨μ', u, w⟩ := core_arithmetic_exists_of_log_surj_lem fl pt co (IsNormLePred22 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t h
      obtain ⟨W, e, -⟩ := artin_galois_eq_lem_276 D c₀ c φ P m ⟨t, h⟩ v _ wittDef_66
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨O, schemesCurvesDef_228, h_mem_hyp_836, Φ, μ', ⟨h_step_hyp_61580, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_mem_hyp_836 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.val_fld_474, m.artin_galois_prop_lem_1672, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => tensorLiouvilleDef_162 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, wittDef_66⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => cont_deriv_eq_lem_4 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) tensorLiouvilleDef_162 (fun _ _ _ => rfl) _ _
    · have := ((pj t (h_mem_hyp_836 t.2)).metric _ _ _ (m.artin_galois_prop_lem_1672 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [norm_ne_zero_of_deriv_inj_lem, derivDef, matrix_linear_eq_of_matrix_lem_4 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := artin_galois_eq_lem_276 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t t.2
    have q := m.eq t _ wittDef_66
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.val_fld_474, m.artin_galois_prop_lem_1672 t, q.2.2.1, q.2.1, ?_, (poly_eq_of_mvpoly_lem_20 m.isOpen wittDef_66).mono fun y a => has_deriv_deriv_eq_lem_10 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties.CoreArithmeticNs3214
