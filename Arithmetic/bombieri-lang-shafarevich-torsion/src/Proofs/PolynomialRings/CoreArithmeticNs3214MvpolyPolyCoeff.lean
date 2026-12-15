import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs1272
variable {n N k d : ℕ} {J : Type}
theorem mvpoly_poly_coeff_ne_zero_lem_2 {γ : ℂ → E N} {γ' : E N} (h : HasDerivAt γ γ' 0) (P : MatrixLinearNs2040 N) : HasDerivAt (fun τ => eval (γ τ) P) (∑ i, eval (γ 0) (pderiv i P) * γ' i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, eval_X]
    refine (a.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (eval (γ 0)), map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
theorem matrix_linear_le_lem_2338 {P : MatrixLinearNs2040 N} (h : P.IsHomogeneous d) : P = ∑ α ∈ mvpolyPolyMatrixDef_40 N d, C (P.coeff α) * monomial α 1 := by
  simp only [C_mul_monomial, mul_one]
  refine P.as_sum.trans (Finset.sum_subset (fun α m => ?_) fun α _ m => by rw [notMem_support_iff.1 m, map_zero])
  have : Finsupp.weight (fun _ => 1) α = d := h (mem_support_iff.1 m)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  simpa [mvpolyPolyMatrixDef_40] using this
theorem poly_eq_lem_2 (t v : E k) : HasDerivAt (fun τ : ℂ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
theorem matrixDef_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E k → F} {t : E k} (h : DifferentiableAt ℂ f t) (v : E k) : HasDerivAt (fun τ : ℂ => f (t + τ • v)) (fderiv ℂ f t v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (poly_eq_lem_2 t v) (by simp)
theorem sum_ne_zero_of_abs_lem {O : Set (E k)} (o : IsOpen O) {t : E k} (m : t ∈ O) (v : E k) : ∀ᶠ τ : ℂ in 𝓝 0, t + τ • v ∈ O := (poly_eq_lem_2 t v).continuousAt.eventually_mem (o.mem_nhds (by simpa using m))
theorem polynomial_rings_eq_zero_of_has_deriv_lem [Fintype J] {a b : ℕ} {U : Set (E k)} {G : E k → J → MatrixLinearNs2040 N} (f : ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G) {t : E k} (m : t ∈ U) {v : E k} {γ : E k → E N} {γ' : E N}
    (h : HasDerivAt (fun τ : ℂ => γ (t + τ • v)) γ' 0) (c : ∀ᶠ τ : ℂ in 𝓝 0, γ (t + τ • v) ∈ cone_2 (G (t + τ • v))) (j : J) : derivSumDef_2 (G t) (γ t) γ' j + eval (γ t) (derivCoeffSumDef d G t v j) = 0 := by
  have e := (HasDerivAt.fun_sum fun α (_ : α ∈ mvpolyPolyMatrixDef_40 N d) => (matrixDef_2 (f.holo j α t m).differentiableAt v).fun_mul (mvpoly_poly_coeff_ne_zero_lem_2 h (monomial α 1))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ((c.and (sum_ne_zero_of_abs_lem f.isOpen m v)).mono fun τ w => by
      have := w.1.2 j
      rw [matrix_linear_le_lem_2338 (f.form _ w.2 j)] at this
      simpa only [map_sum, map_mul, eval_C] using this))
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at e
  rw [add_comm, ← e, derivSumDef_2, derivCoeffSumDef, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  conv_lhs => rw [matrix_linear_le_lem_2338 (f.form t m j)]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {P : MatrixLinearNs2040 N} (h : P.IsHomogeneous d) (s : ℂ) (x : E N) : eval (s • x) P = s ^ d * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m w => ?_
  simp only [eval_monomial, Pi.smul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring
theorem deriv_sum_eq_zero_lem {G ξ : J → MatrixLinearNs2040 N} (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {s : ℂ} (s0 : s ≠ 0) {x Y Y' : E N} (e : ∀ j, derivSumDef_2 G x Y j + eval x (ξ j) = 0)
    (e' : ∀ j, derivSumDef_2 G (s • x) Y' j + eval (s • x) (ξ j) = 0) : derivSumDef_2 G x (s⁻¹ • Y' - Y) = 0 := _root_.funext fun j => by
  rcases d with _ | d
  · rw [derivSumDef_2, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (h j))]
    simp
  replace e := e j
  replace e' := e' j
  simp only [derivSumDef_2, matrix_linear_eq_of_mvpoly_poly_lem_4 (h j).pderiv, matrix_linear_eq_of_mvpoly_poly_lem_4 (h' j), Nat.add_sub_cancel, mul_assoc, ← Finset.mul_sum, pow_succ, ← mul_add, mul_eq_zero, pow_ne_zero d s0, false_or] at e e'
  simp only [derivSumDef_2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ s⁻¹, ← Finset.mul_sum, Pi.zero_apply]
  rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e', mul_neg, inv_mul_cancel_left₀ s0, sub_self]
theorem deriv_eq_lem_6 (L : E N →L[ℂ] E N) {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) (w : E n) : fderiv ℂ (fun y => L (p y)) y w = L (fderiv ℂ p y w) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv w
theorem core_arithmetic_eq_lem_19028 {L : E N →L[ℂ] E N} (i : Function.Injective L) {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) : IsDerivEqZeroPred8 (fun y => L (p y)) y :=
  ⟨(L.analyticAt _).comp h.1, fun a w e => h.2 a w (i (by rw [map_add, map_smul, ← deriv_eq_lem_6 L h, map_zero]; exact e))⟩
theorem poly_eq_of_mvpoly_lem_166 (fs : IsDerivSumIffPred2) {p p' Y Y' : E n → E N} {y u : E n} {τ : E n → E n} {s : E n → ℂ} {a : ℂ} (h : IsDerivEqZeroPred8 p y) (h' : IsDerivEqZeroPred8 p' (τ y)) (h_step_hyp_44574 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (e' : Y' (τ y) = s y • (Y y + fderiv ℂ p y u) + a • p y) : tensorLiouvilleDef_46 p' Y' (τ y) = fderiv ℝ τ y (tensorLiouvilleDef_46 p Y y + u) := by
  obtain ⟨-, -, -, -, b, -, -, c⟩ := fs n N p (fun _ => Y y + fderiv ℂ p y u) y h
  rw [(c p' Y' τ s a h' h_step_hyp_44574 as e).2 e', (b _).2 fun w => ?_]
  rw [map_add, add_sub_add_right_eq_sub]
  exact ((fs n N p Y y h).2.2.2.2.1 _).1 rfl w
section
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {c : ComplexAnalyticNs64 n M} {x : M}
theorem polynomial_rings_eq_lem_5330 {μ ν : M → E n →L[ℝ] E n} {V W : E n → E n} (a : ConvexMeasureNs16 ν c V x) (b : ConvexMeasureNs16 μ c W x) : ConvexMeasureNs16 (ν + μ) c (V + W) x := ⟨a.1, a.2.1, (a.2.2.and b.2.2).mono fun y h => by
  have e : ∀ A B : E n →L[ℝ] E n, norm_sum_le_lem (A + B) = norm_sum_le_lem A + norm_sum_le_lem B := fun A B => by
    simp only [norm_sum_le_lem, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add]
    abel
  refine ⟨h.1.1.add h.2.1, ?_⟩
  rw [fderiv_add (h.1.1.differentiableAt (by simp)) (h.2.1.differentiableAt (by simp)), e, ← h.1.2, ← h.2.2, ← e]
  simp only [convexMeasureDef_224, Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]⟩
theorem val_lt_lem_294 {G ξ : J → MatrixLinearNs2040 N} {ε : M → CoreArithmeticNs1920 N} {p Y : E n → E N} (h : Loc G ξ ε c p Y x) : ∀ᶠ x' in 𝓝 x, Loc G ξ ε c p Y x' := by
  filter_upwards [c.open_source.mem_nhds h.2.1.1, (c.continuousAt h.2.1.1).eventually (h.2.1.2.eventually_nhds.and (h.2.2.1.eventually_analyticAt.and h.2.2.2.eventually_nhds))] with x' m w
  exact ⟨h.1, ⟨m, w.1⟩, w.2⟩
end
theorem tac_step_26 (fs : IsDerivSumIffPred2) (pt : IsTensorLiouvilleEventuallyPred8) (co : IsTensorLiouvilleEventuallyPred) {G ξ : J → MatrixLinearNs2040 N} (hG : ∀ j, (G j).IsHomogeneous d) {Z : MatrixLinearNs2890 n} {ε : Z.M → CoreArithmeticNs1920 N} {μ} (v : IsTensorLiouvilleExistsPred34 (n := n) d G ξ ε μ)
    (ex : ∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M) (p Y : E n → E N), Loc G ξ ε c p Y x) {L : E N →L[ℂ] E N} (i : Function.Injective L) (L' : E N →L[ℂ] E N) : ∃ μ₀, IsConvexMeasureExistsPred22 (μ₀ - μ) ∧
      ∀ (c : ComplexAnalyticNs64 n Z.M) p Y x, Loc G ξ ε c p Y x → ConvexMeasureNs16 μ₀ c (-tensorLiouvilleDef_46 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := by
  have complex_analytic_eq_lem_432 : ∀ (c c' : ComplexAnalyticNs64 n Z.M) p Y p' Y' x, Loc G ξ ε c p Y x → Loc G ξ ε c' p' Y' x → (-tensorLiouvilleDef_46 (fun y => L (p' y)) (fun y => L' (p' y) + L (Y' y)) - -tensorLiouvilleDef_46 p' Y') (c' x) =
      mvpoly_poly_eq_lem_4 c c' (c x) ((-tensorLiouvilleDef_46 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -tensorLiouvilleDef_46 p Y) (c x)) := fun c c' p Y p' Y' x h h' => by
    obtain ⟨-, h_step_hyp_44574, s, as, e⟩ := (pt n N d J _ G ε c c' p p' x).2 ((pt n N d J _ G ε c c p p x).1 h.2.1).1 ((pt n N d J _ G ε c' c p' p x).1 h'.2.1).1
    have q : c' x = (c' ∘ c.symm) (c x) := congrArg c' (c.left_inv h.2.1.1).symm
    have m := h.2.1.2.self_of_nhds
    have m' := h'.2.1.2.self_of_nhds.1
    have z := h'.2.2.2.self_of_nhds
    have e0 : s (c x) ≠ 0 ∧ p' ((c' ∘ c.symm) (c x)) = s (c x) • p (c x) := e.self_of_nhds
    rw [q] at m' z ⊢
    rw [e0.2] at z
    obtain ⟨a, u, w⟩ := (m.2.2.2 _).1 (deriv_sum_eq_zero_lem hG v.1 e0.1 h.2.2.2.self_of_nhds z)
    rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ e0.1] at w
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [poly_eq_of_mvpoly_lem_166 fs (Y := Y) (u := u) (a := s (c x) * a) m.1 m' h_step_hyp_44574 as (e.mono fun _ h => h.2) (by rw [w]; module),
      poly_eq_of_mvpoly_lem_166 fs (Y := fun y => L' (p y) + L (Y y)) (u := u) (a := s (c x) * a) (core_arithmetic_eq_lem_19028 i m.1) (core_arithmetic_eq_lem_19028 i m') h_step_hyp_44574 as (e.mono fun _ h => (congrArg L h.2).trans (map_smul _ _ _)) (by
        simp only [w, e0.2, deriv_eq_lem_6 L m.1, map_smul, map_add]
        module)]
    simp only [mvpoly_poly_eq_lem_4, map_add, map_sub, map_neg]
    abel
  obtain ⟨a, b⟩ := co n Z (fun c V x => ∃ p Y, Loc G ξ ε c p Y x ∧ V = -tensorLiouvilleDef_46 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -tensorLiouvilleDef_46 p Y) (by
    rintro c _ x ⟨p, Y, h, rfl⟩
    refine ⟨h.1, h.2.1.1, ?_⟩
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually (val_lt_lem_294 h), h.2.1.2, h.2.2.1.eventually_analyticAt] with y w m a
    exact ⟨((fs n N _ _ y (core_arithmetic_eq_lem_19028 i m.1)).2.2.2.2.2.1 ((((L'.analyticAt _).comp m.1.1).add ((L.analyticAt _).comp a)).contDiffAt.restrict_scalars ℝ)).neg.sub
      ((fs n N p Y y m.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, p, Y, w, rfl⟩)
  obtain ⟨ν, hν⟩ := a (by
    rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    refine (Eventually.eventually_nhds ?_).mono fun y w => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq w
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually ((val_lt_lem_294 h).and (val_lt_lem_294 h')), c.eventually_right_inverse' h.2.1.1] with y w e
    rw [complex_analytic_eq_lem_432 c c' p Y p' Y' _ w.1 w.2, e, sub_self])
  have l : ∀ (c : ComplexAnalyticNs64 n Z.M) p Y x, Loc G ξ ε c p Y x → ConvexMeasureNs16 (ν + μ) c (-tensorLiouvilleDef_46 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := fun c p Y x h => by
    simpa only [sub_add_cancel] using polynomial_rings_eq_lem_5330 (hν c _ x ⟨p, Y, h, rfl⟩) (v.2.2 c p Y x h)
  refine ⟨ν + μ, b ?_ _ _ fun x => ?_, l⟩
  · rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    exact complex_analytic_eq_lem_432 c c' p Y p' Y' x h h'
  obtain ⟨c, p, Y, h⟩ := ex x
  exact ⟨c, _, _, l c p Y x h, v.2.2 c p Y x h, p, Y, h, rfl⟩
end PolynomialRingsNs1272
open PolynomialRingsNs1272 in
theorem polynomial_rings_eq_lem_5710 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsTensorLiouvilleEventuallyPred → IsTensorLiouvilleExistsPred46 → IsDetIffPred → IsAnalyticDetIffPred2 := by
  intro fs pt ge gc co _ li n N k d a b J _ U G Z ε lin_indep_exists_lem pr G' g t v Z' ε' μ μ' prop_fld_1548 complex_analytic_eq_lem_432 hg h_mem_hyp_1832 val_fld_4360 core_arithmetic_eq_lem_15176 hv'
  obtain ⟨Φ, discrDef_16, sc, hΦ⟩ := li n N d J _ _ Z' (Z t) ε' (ε t) (g t) val_fld_4360 (pr t h_mem_hyp_1832) (hg t h_mem_hyp_1832).1 (hg t h_mem_hyp_1832).2
  let L : CoreArithmeticNs1920 N → E N →L[ℂ] E N := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
  let g' : CoreArithmeticNs1920 N := Matrix.of fun i j => fderiv ℂ (fun y => g y i j) t v
  have ex : ∀ x, ∃ (c : ComplexAnalyticNs64 n (Z t).M) (p Y : E n → E N), Loc (G' t) (derivCoeffSumDef d G' t v) ε' (abs_le_of_sum_lem Φ c) p Y x ∧
      Loc (G t) (derivCoeffSumDef d G t v) (ε t) c (fun y => L (g t) (p y)) (fun y => L g' (p y) + L (g t) (Y y)) (Φ x) := fun x => by
    obtain ⟨z, m, e⟩ := val_fld_4360.lines.2.le ⟨x, rfl⟩
    obtain ⟨Ω, D, O, l, Λ, P, matrixLinearDef_1292, h_eq_hyp_9182, h_mem_hyp_1224, h_mem_hyp_836, l1⟩ := ge n N k d a b J U G' prop_fld_1548 t h_mem_hyp_1832 z m
    obtain ⟨deriv_norm_eq_zero_of_supp_lem, CoreArithmeticNs2170⟩ := matrixLinearDef_1292.combinatorics_graph_eq_lem_462 t h_mem_hyp_1224 z ⟨m, h_eq_hyp_9182⟩ l1
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G' Ω D O l Λ P matrixLinearDef_1292 ⟨_, deriv_norm_eq_zero_of_supp_lem⟩
    obtain ⟨c, rfl, -, h⟩ := h t h_mem_hyp_1224 val_fld_4360.form _ ε' val_fld_4360.lines
    have xs : x ∈ c.source := by
      have := (h _ (c.map_target deriv_norm_eq_zero_of_supp_lem)).2.1
      rw [c.right_inv deriv_norm_eq_zero_of_supp_lem, CoreArithmeticNs2170, e] at this
      exact val_fld_4360.lines.1.injective this ▸ c.map_target deriv_norm_eq_zero_of_supp_lem
    obtain ⟨c, rfl⟩ : ∃ c', abs_le_of_sum_lem Φ c' = c := ⟨abs_le_of_sum_lem Φ.symm c, OpenPartialHomeomorph.ext _ _ (fun x => by simp [abs_le_of_sum_lem]) (fun x => by simp [abs_le_of_sum_lem]) (by ext; simp [abs_le_of_sum_lem])⟩
    have hc := (val_fld_4360.artin_galois_prop_lem_1672 _).2 fun x m => ⟨_, (h x m).2.2⟩
    have nb := matrixLinearDef_1292.val_fld_1310.2.1.mem_nhds ((abs_le_of_sum_lem Φ c).map_source xs)
    have absAbsDef_14 := matrixLinearDef_1292.matrix_linear_eq_lem_6810 (_, t) ⟨(abs_le_of_sum_lem Φ c).map_source xs, h_mem_hyp_1224⟩
    have IsAbsLePred194 : AnalyticAt ℂ (fun y => fderiv ℂ P (y, t) (0, v)) (abs_le_of_sum_lem Φ c x) :=
      ((ContinuousLinearMap.apply ℂ (E N) ((0 : E n), v)).analyticAt _).comp (absAbsDef_14.fderiv.comp₂ analyticAt_id analyticAt_const)
    have coeffDef_30 : ∀ y ∈ (abs_le_of_sum_lem Φ c).target, HasDerivAt (fun τ : ℂ => P (y, t + τ • v)) (fderiv ℂ P (y, t) (0, v)) 0 := fun y w =>
      (matrixLinearDef_1292.matrix_linear_eq_lem_6810 (y, t) ⟨w, h_mem_hyp_1224⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ y).prodMk (poly_eq_lem_2 t v)) (by simp)
    refine ⟨c, fun y => P (y, t), _, ⟨hc, (h x xs).2.2, IsAbsLePred194, mem_of_superset nb fun y w => polynomial_rings_eq_zero_of_has_deriv_lem prop_fld_1548 h_mem_hyp_1832 (γ := fun t => P (y, t)) (coeffDef_30 y w)
      ((sum_ne_zero_of_abs_lem matrixLinearDef_1292.val_fld_1310.2.2 h_mem_hyp_1224 v).mono fun τ o => (matrixLinearDef_1292.mem y w _ o).1.1)⟩, (hΦ c).1.2 hc, ((hΦ c).2 _ x).1 (h x xs).2.2,
      (((L g').analyticAt _).comp (absAbsDef_14.comp₂ analyticAt_id analyticAt_const)).add (((L (g t)).analyticAt _).comp IsAbsLePred194), mem_of_superset nb fun y w =>
        polynomial_rings_eq_zero_of_has_deriv_lem lin_indep_exists_lem h_mem_hyp_1832 (γ := fun t => g t *ᵥ P (y, t)) (hasDerivAt_pi.2 fun i => ?_) ((sum_ne_zero_of_abs_lem matrixLinearDef_1292.val_fld_1310.2.2 h_mem_hyp_1224 v).mono fun τ o => ((hg _ (h_mem_hyp_836 o)).2 _).1 (matrixLinearDef_1292.mem y w _ o).1.1)⟩
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (matrixDef_2 (complex_analytic_eq_lem_432 i j t h_mem_hyp_1832).differentiableAt v).fun_mul (hasDerivAt_pi.1 (coeffDef_30 y w) j)).congr_deriv ?_
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
    rfl
  obtain ⟨μ₀, IsCoreArithmeticLtPred24, l⟩ := tac_step_26 fs pt co val_fld_4360.form hv' (fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨_, p, Y, h.1⟩) (L := L (g t))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hg t h_mem_hyp_1832).1))) (L g')
  exact ⟨Φ, μ₀, discrDef_16, sc, fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨c, _, core_arithmetic_eq_lem_15176.2.2 c _ _ _ h.2, l _ p Y x h.1⟩, IsCoreArithmeticLtPred24⟩
end ProjectiveVarieties.CoreArithmeticNs3214
