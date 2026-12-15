import Proofs.MatrixLinear.BSpec
import Proofs.CombinatoricsGraph.ConvexMeasureNs1604MatrixEq592
import Proofs.PolynomialRings.PolynomialRingsNs860ArtinGaloisEq
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14.B
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.ConvexMeasureNs1604
open PureShimura.PolynomialRingsNs2190 (sum_exists_of_lin_indep_lem matrix_linear_eq_of_mvpoly_poly_lem_112 prodDef_104)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 matrixMatrixDef_106 coeff_deg_sum_mem_lem)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {x x' : T.X} {g : T.G}
  {γ : matrixLinearDef_768 D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def MatrixLinearNs2262 (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem MatrixLinearNs2262.matrix_linear_ne_zero_of_matrix_lem_2 {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : MatrixLinearNs2262 ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem MatrixLinearNs2262.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : MatrixLinearNs2262 ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem matrix_linear_eq_of_prod_lem {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    MatrixLinearNs2262 (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.prod_ne_zero_lem_6 x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem matrix_linear_mem_lem_2062 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem prod_exists_lem_38 (h : α * o.mat g = matrixMatrixDef_106 γ.1 * α) (x : T.X) : IsConvexMeasureExistsPred2 o α (g • x) = arithmeticAction γ (IsConvexMeasureExistsPred2 o α x) := (combinatorics_graph_mem_lem_208 h x).trans (core_arithmetic_eq_lem_4192 _ _)
theorem matrix_linear_exists_of_prod_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {ι : Type} (s : Finset ι) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (h : ∀ i, f i ∈ CoreArithmeticNs3660 D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  | insert i s n ih =>
    exact ((MatrixLinearNs806.PolynomialRingsNs860.polynomial_rings_ne_zero_lem_52 D.y₀ ▸ (core_arithmetic_le_lem_6338 D ⊤ _ (MatrixLinearNs806.PolynomialRingsNs860.matrix_linear_eq_lem_426 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem matrix_linear_eq_zero_lem_1222 (abs_subset_lem : F.IsAbsMemPred16) (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) {f} (h : f ∈ CoreArithmeticNs3660 D) (z : ∀ y, D.CombinatoricsGraphNs366 y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((abs_subset_lem D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩))
variable (h : ArtinGaloisNs3002 D D' d α)
include h
theorem artin_galois_mem_lem_414 (x : T.X) : IsConvexMeasureExistsPred2 o α x ∈ D'.X := h.2.1.2 _ (matrix_linear_mem_lem_2062 x)
theorem matrix_linear_exists_lem_1266 (o : ArtinGaloisNs300 T D) {y} (k : y ∈ D'.X) : ∃ x, IsConvexMeasureExistsPred2 o α x = y := by
  obtain ⟨β, hb, -, b⟩ := core_arithmetic_exists_lem_1094 h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (mvpoly_poly_eq_lem_4 α) q).trans ((core_arithmetic_eq_lem_9512 α β y).symm.trans (by rw [b, matrix_linear_ne_zero_lem_240]))
theorem abelian_heights_eq_lem_3002 (q : IsConvexMeasureExistsPred2 o α x = IsConvexMeasureExistsPred2 o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := core_arithmetic_exists_lem_1094 h
  exact (o.im.2 _ _).1 (by simpa only [IsConvexMeasureExistsPred2, ← core_arithmetic_eq_lem_9512, b, matrix_linear_ne_zero_lem_240] using congrArg (mvpoly_poly_eq_lem_4 β) q)
theorem lift (o : ArtinGaloisNs300 T D) (k : γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ g, α * o.mat g = matrixMatrixDef_106 γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := core_arithmetic_exists_lem_1094 h
  exact ((o.inj.2 _).2 (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h (core_arithmetic_exists_lem_732 k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem matrix_linear_eq_lem_1364 {γ' : matrixLinearDef_768 D'.n} (e : matrixMatrixDef_106 γ.1 * α = matrixMatrixDef_106 γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := core_arithmetic_exists_lem_1094 h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem matrix_linear_mem_lem_308 (p : 0 < N) (l : ConvexMeasureCellNs8 o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_mem_lem_14 D D' α (core_arithmetic_eq_lem_7758 h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem matrix_linear_exists_lem_1236 (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ AlgebraicNumbers) :
    ∃ x, IsConvexMeasureExistsPred2 o α x = y ∧ m.WittSubspaceNs42 AlgebraicNumbers x := by
  obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1266 h o k
  obtain ⟨a, e, v, -⟩ := is.prodDef_104
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((matrix_linear_eq_of_prod_lem (v x)).matrix_linear_ne_zero_of_matrix_lem_2 j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, convex_measure_eq_lem_1706 _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [schemes_curves_eq_lem_1672, (matrix_linear_eq_of_prod_lem (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem matrix_linear_exists_lem_984 (artin_galois_eq_lem_6736 : PolynomialRingsStruct412) (m : T.MatrixLinearNs1644) (p : 0 < M) (l : ConvexMeasureCellNs8 o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.polynomial_rings_exists_lem A, T.PolynomialRingsNs64 n f → ∃ G, D'.ArtinGaloisNs1316 M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (IsConvexMeasureExistsPred2 o α x)) ∧ ∀ G, D'.ArtinGaloisNs1316 M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers, ∃ f ∈ T.polynomial_rings_exists_lem A, T.PolynomialRingsNs64 n f ∧ ∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → T.ev x f = Λ (μ x ^ n * G (IsConvexMeasureExistsPred2 o α x)) := by
  obtain ⟨β, hb, mvpoly_poly_eq_lem_1986, -⟩ := core_arithmetic_exists_lem_1094 h
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -, prop_fld_1064, h_eq_hyp_8928, -⟩ := artin_galois_eq_lem_6736 D D' d α h
  obtain ⟨-, -, -, -, -, h_eq_hyp_8372, -⟩ := artin_galois_eq_lem_6736 D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (matrix_linear_mem_lem_308 h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (matrix_linear_mem_lem_2062 x)).1
  have ev : ∀ {n f}, T.PolynomialRingsNs64 n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : matrixLinearDef_768 n), coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace h_eq_hyp_8928 := fun g γ (k : γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M) => h_eq_hyp_8928 (o.mat g) (matrixMatrixDef_106 γ.1) (core_arithmetic_eq_lem_7758 ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (core_arithmetic_eq_lem_7758 (core_arithmetic_exists_lem_732 k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, α * o.mat g = matrixMatrixDef_106 γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.detDef_26 (γ.1.map Int.cast) (IsConvexMeasureExistsPred2 o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (matrix_linear_mem_lem_2062 x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := artin_galois_le_lem_368 (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.polynomialRingsDef_124, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, IsConvexMeasureExistsPred2, eq_div_of_mul_eq (prop_fld_68 _ (matrix_linear_mem_lem_2062 x)) (h_eq_hyp_8928 g γ k r _ (matrix_linear_mem_lem_2062 x)), ← o.eqv]
    have := prop_fld_68 _ (matrix_linear_mem_lem_2062 (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (prop_fld_68 _ (matrix_linear_mem_lem_2062 x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (mvpoly_poly_eq_lem_4 β (IsConvexMeasureExistsPred2 o α x))) f * j (mvpoly_poly_eq_lem_4 β (IsConvexMeasureExistsPred2 o α x)) ^ (T.k * n)) := fun x => by
      have := prop_fld_68 _ (matrix_linear_mem_lem_2062 (o := o) x)
      rw [IsConvexMeasureExistsPred2, ← core_arithmetic_eq_lem_9512, mvpoly_poly_eq_lem_1986, matrix_linear_ne_zero_lem_240, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨h_eq_hyp_8372 _ ((CoreArithmeticNs3660 D).mul_mem ((o.polynomial_rings_iff_lem_218 N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((CoreArithmeticNs3660 D).pow_mem mvpolyPolyDef_950 (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1266 h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← prod_exists_lem_38 r, ← mul_assoc _ (_ ^ _), pow_mul (D'.detDef_26 _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((sum_eq_lem_2526 k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (o.polynomial_rings_iff_lem_218 N n _ p').1 ⟨(CoreArithmeticNs3660 D).mul_mem (prop_fld_1064 G k.1) ((CoreArithmeticNs3660 D).pow_mem core_arithmetic_eq_lem_9840 (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (core_arithmetic_exists_lem_732 s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := h_eq_hyp_8928 g γ' s' r' _ t
      have b := k.2 γ' s' _ (artin_galois_mem_lem_414 (o := o) h x)
      have c := prop_fld_68 _ (matrix_linear_mem_lem_2062 (o := o) (g • x))
      rw [← prod_exists_lem_38 r', ← zc, IsConvexMeasureExistsPred2, IsConvexMeasureExistsPred2, eq_div_of_mul_eq (prop_fld_68 _ t) a] at b
      rw [← zc, ← core_arithmetic_eq_lem_4192, show matrixMatrixDef_106 γ.1 = o.mat g from r.symm, show MatrixLinearNs806.matrixMatrixDef_106 γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (IsConvexMeasureExistsPred2 o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (core_arithmetic_le_lem_4728 i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← core_arithmetic_le_lem_2850 _ (matrix_linear_mem_lem_2062 x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, IsConvexMeasureExistsPred2, pow_mul]; ring
    refine ⟨_, sum_mem_lem_240 e (fun a s x => ?_) Λ, sum_prod_mem_lem_134 _ fun i => (core_arithmetic_le_lem_4728 i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [prod_exists_lem_38 r, k.2 γ s _ (artin_galois_mem_lem_414 h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (artin_galois_eq_lem_9266 t (g i))⟩ (c i))).symm
omit h
theorem matrix_linear_eq_lem_40 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (artin_galois_eq_lem_6736 : PolynomialRingsStruct412) : IsComplexAnalyticExistsPred80 := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, mu⟩ := matrix_linear_exists_lem_984 h artin_galois_eq_lem_6736 m p l
  let v : IsPolynomialRingsEqPred490 D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have polynomial_rings_iff_lem_218 : ∀ I, D'.ArtinGaloisNs1316 M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, combinatorics_graph_prop_lem_2 ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.CombinatoricsGraphNs366 y → ∀ I, v y I / v y J ∈ AlgebraicNumbers) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p t c _ _⟩
  have IsMvpolyPolyCoeffNeZeroPred := fun y (c : D'.CombinatoricsGraphNs366 y) => matrix_linear_exists_lem_1236 h p₀ t₀ is c.1 (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.CombinatoricsGraphNs366 y := by_contra fun n =>
    one_ne_zero (matrix_linear_eq_zero_lem_1222 abs_subset_lem hx (one_mem (CoreArithmeticNs3660 D')) (fun y c => (n ⟨y, c⟩).elim) _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨x₀, rfl, r₀⟩ := IsMvpolyPolyCoeffNeZeroPred y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero AlgebraicNumbers (mul_ne_zero (pow_ne_zero w (core_arithmetic_ne_zero_lem_264 x₀)) n₀)
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun I => (mu w).2 _ (polynomial_rings_iff_lem_218 I) Λ
  choose G CoreArithmeticNs3954 G2 using fun I => (mu w).1 _ (mvpoly_poly_eq_lem_1986 I) (polynomial_rings_eq_lem_4406 I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => matrix_linear_eq_zero_lem_1222 abs_subset_lem hx
    (sub_mem ((CoreArithmeticNs3660 D').mul_mem (CoreArithmeticNs3954 I).1 (polynomial_rings_iff_lem_218 J).1) ((CoreArithmeticNs3660 D').mul_mem (CoreArithmeticNs3954 J).1 (polynomial_rings_iff_lem_218 I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := IsMvpolyPolyCoeffNeZeroPred y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (IsConvexMeasureExistsPred2 o α x) = v (IsConvexMeasureExistsPred2 o α x) I / v (IsConvexMeasureExistsPred2 o α x) K * Λ (μ x ^ w * v (IsConvexMeasureExistsPred2 o α x) K) := fun I => by
        rw [← G2, polynomial_rings_eq_lem_3516 I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (core_arithmetic_ne_zero_lem_264 x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ CoreArithmeticNs3954 I)
    obtain ⟨ι, _, c, J, rfl⟩ := sum_exists_of_lin_indep_lem k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := matrix_linear_exists_of_prod_lem core_arithmetic_le_lem_6338 (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (CoreArithmeticNs3954 (I s)).1 ((CoreArithmeticNs3660 D').smul_mem (polynomial_rings_iff_lem_218 (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (IsConvexMeasureExistsPred2 o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (artin_galois_mem_lem_414 h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((polynomial_rings_eq_lem_3516 I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨polynomial_rings_eq_lem_4406 I, mvpoly_poly_eq_lem_1986 I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (core_arithmetic_ne_zero_lem_264 x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := prodDef_104 k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, artin_galois_eq_of_mvpoly_poly_lem_90, e, matrix_linear_eq_of_mvpoly_poly_lem_112 k', g2, q _ (artin_galois_mem_lem_414 h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := sum_exists_of_lin_indep_lem k'
  obtain ⟨P, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (Submodule.span_eq ((homogeneousSubmodule _ AlgebraicNumbers j).map (aeval b).toLinearMap)).le (submodule_mem_lem_54 (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, combinatorics_graph_prop_lem_2 AlgebraicNumbers (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850.symm⟩

end PureShimura.MatrixLinearNs14.B
