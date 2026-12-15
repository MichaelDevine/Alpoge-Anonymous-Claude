import Proofs.CoreArithmetic.CoreArithmeticNs1408DetEq342

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
open Matrix Complex Filter Topology ComplexAnalyticNs114
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 artin_galois_eq_lem_7100 E CombinatoricsGraphNs820 core_arithmetic_mem_lem_278 matrix_linear_eq_lem_7698)
variable {D : PolynomialRingsNs280} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {f f' f'' g g' : IsMatrixDetPrimeExistsPred2 D} {k l : ℕ} (K : CoreArithmeticNs812 D) (c : CoreArithmeticNs3204 D)

theorem finrank_submodule_matrix_exists_lem {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem witt_subspace_eq_lem_6 {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem submodule_matrix_le_lem {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem deriv_eq_lem_856 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem matrix_linear_eq_lem_9312 (σ : ℂ ≃+* ℂ) (G : CoreArithmeticNs1920 D.n ℂ) (v : IsPolynomialRingsEqPred490 D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (linear_recurrence_eq_lem_50 (σ : ℂ →+* ℂ) G v).symm

def combinatoricsGraphDef_306 (w : List (ℂ × IsPolynomialRingsEqPred490 D.n ℂ)) (k : ℕ) (f : IsMatrixDetPrimeExistsPred2 D) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := idealSubmoduleDef K.V w (K.hat k f) (1, K.cd y)
theorem deriv_abs_eq_lem_6 {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : idealSubmoduleDef K.V w (a • F) =ᶠ[𝓝 p] a • idealSubmoduleDef K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (deriv_eq_lem_52 ih).trans ((abs_mem_lem_162 (core_arithmetic_eq_lem_13344 K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem matrix_linear_mem_lem_2460 (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem matrix_linear_eq_lem_3562 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) (a : ℂ) (w) : combinatoricsGraphDef_306 K w k (a • f) y = a * combinatoricsGraphDef_306 K w k f y := by
  rw [combinatoricsGraphDef_306, matrix_linear_mem_lem_2460]; exact (deriv_abs_eq_lem_6 K (polynomial_rings_eq_lem_1150 K hy h 1) a w).eq_of_nhds
theorem matrix_linear_prop_lem_1250 (h : IsMatrixLinearEventuallyPred26 D f y) (a : ℂ) : IsMatrixLinearEventuallyPred26 D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem tensorLiouvilleDef_6 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) (s : ℂ) (w) : idealSubmoduleDef K.V w (K.hat k f) (s, K.cd y) = s ^ k * combinatoricsGraphDef_306 K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (core_arithmetic_eq_lem_13344 K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (polynomial_rings_eq_lem_1150 K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (matrix_linear_eq_lem_3562 K hy h _ w)
theorem matrix_linear_iff_lem_984 : K.J c k f f' ↔ IsMatrixLinearEventuallyPred26 D f c.y ∧ IsMatrixLinearEventuallyPred26 D f' c.y' ∧
    ∀ w, c.σ (combinatoricsGraphDef_306 K w k f c.y) = c.s ^ k * combinatoricsGraphDef_306 K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := core_arithmetic_mem_lem_896 K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨core_arithmetic_mem_lem_896 K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (tensorLiouvilleDef_6 K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨polynomial_rings_eq_lem_1150 K c.ok.1 a _, polynomial_rings_eq_lem_1150 K c.ok.2.1 b _, fun w => (h w).trans (tensorLiouvilleDef_6 K c.ok.2.1 b _ _).symm⟩⟩
theorem matrix_linear_eq_lem_8764 (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((tendsto_mem_lem_4 K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (core_arithmetic_eq_lem_13344 K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (core_arithmetic_eq_lem_13344 K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem matrix_linear_iff_of_surj_lem (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => ComplexAnalyticNs134.congr h .rfl (matrix_linear_eq_lem_8764 K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := ComplexAnalyticNs134.mvpoly_poly_eq_lem_20 (core_arithmetic_eq_lem_13344 K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((diff_deriv_eq_zero_lem_2 K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.matrix_linear_eq_lem_6810.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem mvpoly_poly_eq_lem_2290 {κ : Type} {j : ℕ} {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.CombinatoricsGraphNs80 c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [CoreArithmeticNs812.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (ch : PolynomialRingsMapsNs)
include artinGaloisDef_260 ch
omit K in
theorem matrix_linear_prop_lem_1664 : CombinatoricsGraphNs820 ((D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ) (D.mvpoly_poly_coeff_ne_zero_lem c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ * (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ = (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ := by rw [← witt_subspace_eq_lem_6, matrix_linear_eq_lem_7698 hy]
  have q := matrix_linear_eq_lem_7698 hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.mvpoly_poly_coeff_ne_zero_lem y).trace = (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).trace := fun y h => by
    have := core_arithmetic_exists_of_matrix_lem_16 (M := 1) (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 h) (by rw [one_mul, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62])
    rwa [mul_one, mul_nonsing_inv _ (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 h).u, mul_one, mul_one] at this
  have t' : ((D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ).trace = (D.mvpoly_poly_coeff_ne_zero_lem c.y').trace := by
    obtain ⟨m, hm, -⟩ := finrank_submodule_matrix_exists_lem (matrix_linear_eq_lem_7698 hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ = P at *
  generalize D.mvpoly_poly_coeff_ne_zero_lem c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := finrank_submodule_matrix_exists_lem (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, CombinatoricsGraphNs1064.P.matrix_eq_lem_1374 p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem matrix_norm_sum_eq_lem (hy : y ∈ D.X) : D.mvpoly_poly_coeff_ne_zero_lem y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.mvpoly_poly_coeff_ne_zero_lem y) = D.mvpoly_poly_coeff_ne_zero_lem y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := matrix_eq_lem_2784 K
  have b : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, CombinatoricsGraphNs1064.P.polynomialRingsDef_1072 ch artinGaloisDef_260 hy,
      mul_nonsing_inv_cancel_left _ _ (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem _), (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.2, b, q]
theorem matrixDef_10 : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (matrix_norm_sum_eq_lem K artinGaloisDef_260 ch c.ok.1).1, witt_subspace_eq_lem_6 _ (D.mvpoly_poly_coeff_ne_zero_lem _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (matrix_linear_prop_lem_1664 c artinGaloisDef_260 ch).a,
    Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (matrix_norm_sum_eq_lem K artinGaloisDef_260 ch c.ok.2.1).2.1]
theorem core_arithmetic_eq_lem_84 : ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : CoreArithmeticNs3204 D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    matrix_exists_lem_160 (c.σ.symm : ℂ →+* ℂ) (matrix_linear_eq_lem_110 a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (matrix_linear_prop_lem_1664 c artinGaloisDef_260 ch).b
      simp only [witt_subspace_eq_lem_6] at this
      rwa [show ((D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ).map c.σ.symm = D.mvpoly_poly_coeff_ne_zero_lem c.y from deriv_eq_lem_856 c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((matrix_linear_eq_lem_9312 _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [matrix_linear_eq_lem_9312, deriv_eq_lem_856, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, deriv_eq_lem_856, deriv_eq_lem_856, Matrix.mul_assoc, ← matrixDef_10 K c artinGaloisDef_260 ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← witt_subspace_eq_lem_6, (matrix_norm_sum_eq_lem K artinGaloisDef_260 ch hy).2.2, submodule_matrix_le_lem, det_one]
  rw [matrix_linear_iff_lem_984, matrix_linear_iff_lem_984]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * combinatoricsGraphDef_306 K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (combinatoricsGraphDef_306 K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * combinatoricsGraphDef_306 K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem matrix_linear_eq_lem_9268 (d : CoreArithmeticNs3204 D) (e : d.y = c.y') : ∃ e : CoreArithmeticNs3204 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    matrix_linear_eq_lem_2506 d.ok.2.2.1 (matrix_exists_lem_160 (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ).map d.σ = _ * ((D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← witt_subspace_eq_lem_6, ← (matrix_linear_prop_lem_1664 c artinGaloisDef_260 ch).a, witt_subspace_eq_lem_6 _ (D.mvpoly_poly_coeff_ne_zero_lem _), ← e, ← mul_assoc d.h, ← mul_assoc, (matrix_linear_prop_lem_1664 d artinGaloisDef_260 ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← witt_subspace_eq_lem_6, e, ← matrixDef_10 K c artinGaloisDef_260 ch, witt_subspace_eq_lem_6 _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [matrix_linear_iff_lem_984, matrix_linear_iff_lem_984, matrix_linear_iff_lem_984]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (combinatoricsGraphDef_306 K w k f c.y)) = (d.σ c.s * d.s) ^ k * combinatoricsGraphDef_306 K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (matrix_linear_eq_lem_9312 _ _ _)).trans (mulVec_mulVec _ _ _))
theorem matrix_linear_prop_lem_1652 (IsNormAbsLtPred : N.IsAbsExistsPred366) (e : c.σ = .refl ℂ) : IsTensorLiouvilleMemPred2 D c.h c.y c.y' ∧
    ∀ k f', IsMatrixLinearEventuallyPred26 D f' c.y' → K.J c k (K.lam c ^ k • diff_on_diff_eq_lem_22 D c.h k f') f' := by
  have m := matrix_linear_prop_lem_1664 c artinGaloisDef_260 ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := core_arithmetic_eq_lem_14346 (RingHom.id ℂ) a m
  have q : N.CoreArithmeticNs322.injDef_100 (ad D.L ℂ (G *ᵥ mvpoly_poly_eq_lem_10 y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.CoreArithmeticNs322.matrix_eq_lem_2502 (a.2 _).symm))
  have t : IsTensorLiouvilleMemPred2 D G y y' := ⟨hy', N.CoreArithmeticNs322.core_arithmetic_eq_lem_25422 (N.CoreArithmeticNs322.convexMeasureDef_370 (N.CoreArithmeticNs322.convexMeasureDef_696 hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := artinGaloisDef_132 artinGaloisDef_260 ch IsNormAbsLtPred D K G a
  rw [matrix_linear_iff_lem_984]
  refine ⟨matrix_linear_prop_lem_1250 ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (matrix_linear_eq_lem_3562 K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := has_deriv_ne_zero_lem ch artinGaloisDef_260 hy a t
  have := (complex_analytic_mem_lem_78 (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.detDef_26 G y)⁻¹, K.cd y'))
    {b | ∃ u, IsMatrixLinearEventuallyPred26 D u y' ∧ b = (K.hat k (diff_on_diff_eq_lem_22 D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := core_arithmetic_eq_lem_13920 K (k := k) hy' hu (D.detDef_26 G y)⁻¹
      refine ⟨polynomial_rings_eq_lem_1150 K hy h1 _, polynomial_rings_eq_lem_1150 K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, core_arithmetic_mem_lem_896 K hy' (inv_ne_zero n)
        ((cont_deriv_eq_lem_8 (core_arithmetic_eq_lem_13344 K) (polynomial_rings_eq_lem_1150 K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (core_arithmetic_eq_lem_13920 K hy h1 _ x).trans (matrix_linear_eq_lem_8764 K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * diff_on_diff_eq_lem_22 D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, diff_on_diff_eq_lem_22, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (CoreArithmeticNs42.sum_ne_zero_of_abs_lem ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [diff_on_diff_eq_lem_22, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (matrix_det_eq_lem_140 K G y).symm))
    (this.trans (tensorLiouvilleDef_6 K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem matrix_linear_eq_lem_9972 (IsNormAbsLtPred : N.IsAbsExistsPred366) : IsBijIffPred := fun D K c => by
  obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, t1, t2⟩ := core_arithmetic_eq_lem_84 K c artinGaloisDef_260 ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one combinatorics_graph_eq_lem_3330, ⟨Function.LeftInverse.injective t1, sc⟩,
    matrix_linear_prop_of_matrix_lem (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (matrix_linear_prop_lem_1664 c artinGaloisDef_260 ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => mvpoly_poly_eq_lem_2290 K c, fun t n => ?_,
    ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩, matrix_linear_eq_lem_9268 K c artinGaloisDef_260 ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((matrix_linear_iff_lem_984 K c).1 h).1, ((matrix_linear_iff_lem_984 K c).1 h).2.1, ?_, fun _ => matrix_linear_iff_of_surj_lem K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : IsMatrixDetPrimeExistsPred2 D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [CoreArithmeticNs812.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : IsMatrixDetPrimeExistsPred2 D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [CoreArithmeticNs812.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : IsMatrixLinearEventuallyPred26 D f' c.y') w, (c.s * t) ^ k * combinatoricsGraphDef_306 K w k f' c.y' = c.s ^ k * combinatoricsGraphDef_306 K w k (t ^ k • f') c.y' :=
      fun h w => by rw [matrix_linear_eq_lem_3562 K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [matrix_linear_iff_lem_984, matrix_linear_iff_lem_984]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, matrix_linear_prop_lem_1250 q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := matrix_linear_prop_lem_1250 q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := matrix_linear_prop_lem_1652 K c artinGaloisDef_260 ch IsNormAbsLtPred e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => ComplexAnalyticNs134.congr (h k f' p) (matrix_linear_eq_lem_8764 K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((matrix_linear_iff_lem_984 K c).1 j).2.1
    exact ⟨p, d3 ▸ (matrix_linear_iff_of_surj_lem K d (fun x => ⟨_, t1 x⟩) ((matrix_eq_zero_lem_198 _ _ _).1 j)).1 ((matrix_eq_zero_lem_198 _ _ _).1 (h k f' p))⟩
  · have n := has_deriv_ne_zero_lem ch artinGaloisDef_260 hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.detDef_26 G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_120 hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (matrix_det_eq_lem_140 K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
