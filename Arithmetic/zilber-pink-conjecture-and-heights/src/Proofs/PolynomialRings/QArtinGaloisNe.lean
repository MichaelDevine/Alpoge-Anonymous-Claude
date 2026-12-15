import Proofs.ArtinGalois.QMatrixMem52
import Proofs.CoreArithmetic.QMatrixLinear1388
import Proofs.PolynomialRings.CoreArithmeticNs3500CoreArithmeticExists
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open PolynomialRingsNs1684 (CoreArithmeticNs28)
open W (CombinatoricsGraphNs12 Le)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (idealIdealDef IsAbsPropPred2 IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 polynomial_rings_mem_lem_578 schemesCurvesDef_654 matrix_eq_lem_372 polynomial_rings_iff_lem_422 cont_deriv_eq_lem_2 det_norm_ne_zero_lem)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90 diff_eq_of_matrix_lem_34 core_arithmetic_ne_zero_lem_298)
open ArtinGaloisNs2080.P (mvpoly_poly_eq_lem_2286)
variable {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem artin_galois_ne_zero_lem_4 (a : CoreArithmeticNs28 D f x m) (b : CoreArithmeticNs28 D g x m') : CoreArithmeticNs28 D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem artin_galois_eq_zero_lem_4 (a : ContinuousWithinAt f D.X x) : CoreArithmeticNs28 D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem sum_prod_mem_lem_162 (t : Finset ι) {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i ∈ t, CoreArithmeticNs28 D (F i) x m) :
    CoreArithmeticNs28 D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem artin_galois_eq_lem_18 (a : CoreArithmeticNs28 D f x m) (r : ℕ) : CoreArithmeticNs28 D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem artin_galois_eq_zero_lem_10 (t : Finset ι) {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : CoreArithmeticNs28 D (F i) x m) : CoreArithmeticNs28 D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (artin_galois_ne_zero_lem_4 a (sum_prod_mem_lem_162 (t.erase i) fun j e => artin_galois_eq_zero_lem_4 (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem polynomial_rings_eq_of_matrix_lem_98 {D₀ : PolynomialRingsNs280} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : IsPolynomialRingsEqPred490 D₀.n ℝ}
    (a : CoreArithmeticNs28 D f (A *ᵥ x) m) : CoreArithmeticNs28 D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem diff_eventually_lem_8 (c : ComplexAnalyticNs30 D) {a b : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (ha : ∀ i, D.ComplexAnalyticNs154 (a i)) (hb : ∀ i, D.ComplexAnalyticNs154 (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.ComplexAnalyticNs154 f := (polynomial_rings_iff_lem_422 c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((polynomial_rings_iff_lem_422 c).1 (ha i) v h).mul (((polynomial_rings_iff_lem_422 c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((polynomial_rings_iff_lem_422 c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem polynomial_rings_mem_lem_304 (t : ∀ i, (fun y => θ y i) ∈ D.IsNormAbsExistsPred8) (h : D.ComplexAnalyticNs154 f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨A, e, -, b⟩ := diff_eq_of_matrix_lem_34 t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem InjMvpolyPolyStruct (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (t : ∀ i, (fun y => θ y i) ∈ D.IsNormAbsExistsPred8) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.IsNormAbsExistsPred8, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (CoreArithmeticNs3660 D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (ArtinGaloisNs2080.P.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem det_exists_lem_50 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : IsMvpolyPolyExistsPred230 := by
  intro D κ _ θ N k w n B ψ t h r abelianHeightsDef_526
  classical
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have m := fun i => polynomial_rings_mem_lem_304 (fun i => (t i).1) (h i).1 fun _ => polynomial_rings_prop_lem_1936 (h i).2
  have ms := fun γ (q : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) i => ((polynomialRingsDef_692 D).2.2 γ (k * w) _ (polynomial_rings_eq_lem_90 q)).1 (m i)
  have e0 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ x ∈ D.X, (D.detDef_26 (IsAbsPropPred2 D γ) x ^ k)⁻¹ • θ (arithmeticAction γ x) = θ x ∧
      ∀ i, (D.detDef_26 (IsAbsPropPred2 D γ) x ^ k)⁻¹ ^ w * ψ i (arithmeticAction γ x) = idealIdealDef D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [core_arithmetic_ne_zero_lem_298 t q hx, inv_smul_smul₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 q) hx).1)],
      fun i => by rw [idealIdealDef, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : matrixLinearDef_768 D.n → Fin n → D.X → ℂ := fun γ i x => idealIdealDef D γ (k * w) (ψ i) x
  have fin : (F '' D.core_arithmetic_eq_of_matrix_lem_476 N).Finite := by
    choose P p1 p2 core_arithmetic_ne_zero_lem_70 _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => InjMvpolyPolyStruct core_arithmetic_le_lem_6338 (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.PolynomialRingsNs2178.nat_deg_eq_of_mvpoly_poly_lem_12 (RingHom.id ℂ) (fun n => (p2 i n).1) (D.detDef_26 (IsAbsPropPred2 D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (core_arithmetic_ne_zero_lem_70 i _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ i, ∀ x ∈ D.X, idealIdealDef D γ (k * w) (ψ i) (arithmeticAction δ x) =
      D.detDef_26 (IsAbsPropPred2 D δ) x ^ (k * w) * idealIdealDef D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [idealIdealDef, idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have matrix_linear_eq_lem_12938 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, idealIdealDef D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => artin_galois_eq_lem_18 (sum_prod_mem_lem_162 _ fun φ a => ?_) r⟩⟩
  · exact CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CoreArithmeticNs3660 D).pow_mem ((CoreArithmeticNs3660 D).prod_mem fun φ a => (CoreArithmeticNs3660 D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => matrix_linear_eq_lem_12938 φ a δ q)
      (fun φ a => by simpa only [inv_inv] using matrix_linear_eq_lem_12938 φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := core_arithmetic_le_lem_46 (prod_le_lem_2 fin.toFinset fun φ a => prod_le_lem_2 Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (convex_measure_eq_lem_1682 (polynomial_rings_prop_lem_1936 (h i).2 (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact artin_galois_eq_zero_lem_10 _ (fun i _ => cont_deriv_eq_lem_2 c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((artin_galois_ne_zero_lem_4 (polynomial_rings_eq_of_matrix_lem_98 _
      (fun y => polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (g1 φ a))) o) (artin_galois_eq_zero_lem_4 (((cont_deriv_eq_lem_2 c (det_norm_ne_zero_lem cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem combinatorics_graph_eq_lem_462 (C : D.LinearRecurrenceNs6) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.SchemesCurvesNs244 σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.IsMatrixLinearExistsPred124 σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [MatrixLinearNs806.ComplexAnalyticNs158.witt_subspace_eq_lem_746, ← Z.ConvexMeasureSitesNs.polynomial_rings_eq_of_mvpoly_poly_lem_856 (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem det_eq_of_cont_lem (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsCoreArithmeticExistsPred452 := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨r, abelianHeightsDef_526, full⟩ := (C.base N p d).1.full
  have CoreArithmeticNs626 := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, abelianHeightsDef_526, fun σ y y' u κ B f matrix_linear_mem_lem_616 mk polynomial_rings_iff_lem_218 le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ i, D.ArtinGaloisNs1316 N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.ConvexMeasureSitesNs.mvpoly_poly_weighted_homog_eq_lem_16 ⟨CoreArithmeticNs626.artin_galois_prop_lem_1672 i, fun γ g => (mvpoly_poly_eq_lem_2286 wt i).2 γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 d g)⟩ _
  have T : ∀ f, D.ArtinGaloisNs1316 N (k * (r * κ)) f → ∃ f', D.ArtinGaloisNs1316 N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, IsArtinGaloisLtPred82⟩ := T f polynomial_rings_iff_lem_218
  choose G hG h_le_hyp_10430 using fun i => T _ (matrix_linear_eq_zero_of_norm_lem_2 i)
  have key : ∀ x x', C.IsMatrixLinearExistsPred124 σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (CoreArithmeticNs626.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (h_le_hyp_10430 i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [h_le_hyp_10430 i x hx x' t e', IsArtinGaloisLtPred82 x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using combinatorics_graph_eq_lem_462 C p d mk
  choose! s s0 s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨polynomial_rings_mem_lem_304 CoreArithmeticNs626.artin_galois_prop_lem_1672 (diff_eventually_lem_8 c (fun i => (Z.ConvexMeasureSitesNs.witt_subspace_eq_lem_688 hF (matrix_linear_eq_zero_of_norm_lem_2 i)).1.1)
    (fun i => (hG i).1.1) s2 witt_subspace_eq_lem_3180) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (convex_measure_eq_lem_1682 (artin_galois_eq_lem_3018 (le _ (witt_subspace_eq_lem_2272 x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := witt_subspace_eq_lem_3180 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (arithmeticAction γ x) i ^ (r * κ) = _ from (matrix_linear_eq_zero_of_norm_lem_2 i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← witt_subspace_eq_lem_3180 x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, matrix_linear_lt_lem_352⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((witt_subspace_eq_lem_3180 x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (matrix_linear_lt_lem_352 i).symm)⟩

end PureShimura.MatrixLinearNs1772.Q
