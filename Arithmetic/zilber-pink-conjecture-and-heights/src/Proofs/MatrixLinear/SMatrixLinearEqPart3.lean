import Proofs.MatrixLinear.SPolynomialRingsNs8
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set Filter Topology
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574)
variable {n m g r : ℕ} {D : SchemesCurvesNs262 n} {y y₀ v v₀ : IsPolynomialRingsEqPred490 n ℝ} {s s₀ μ : IsPolynomialRingsEqPred490 n ℂ}

theorem matrix_linear_eq_zero_lem_1098 (h : ConvexMeasureNs26 D y) : absDef_436 D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((matrix_linear_eq_lem_6646 (normSumDef_16 h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (matrix_linear_eq_zero_lem_640 q (matrix_linear_eq_zero_lem_640 (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := matrix_eq_lem_776 fun u => by rw [← matrix_linear_exists_lem_22 (D := D) u, a _ (log_sum_prod_exists_lem u), b _ (prod_eq_lem_6 u), add_zero, add_zero, submodule_iff_lem_66.1 (matrix_abs_lt_lem_2 u)]; simp
  exact c (by rw [inj_card_abs_le_lem, matrix_linear_eq_lem_12614 y, ← W, e]; simp)
theorem matrix_linear_eq_zero_lem_1714 (h : ConvexMeasureNs26 D y) : absDef_436 D ℂ (mvpoly_poly_eq_lem_10 y) = 0 := (matrix_linear_eq_lem_4172 ofRealHom y).symm.trans (by rw [matrix_linear_eq_zero_lem_1098 h, map_zero])
theorem PolynomialRingsNs96 {k : ℕ} (h : v ∈ G D ℝ k) : mvpoly_poly_eq_lem_10 v ∈ G D ℂ k := matrix_linear_mem_lem_1398 ofRealHom h
theorem matrix_linear_eventually_lem_74 (h : MatrixLinearNs2040 D y v) : ∀ᶠ χ in 𝓝 v, MatrixLinearNs2040 D y χ := by
  have := ((isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def CoreArithmeticNs82 (D : SchemesCurvesNs262 n) (χ : Fin r → IsPolynomialRingsEqPred490 n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ absDef_436 D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : IsPolynomialRingsEqPred490 n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 (h : ConvexMeasureNs26 D y) : ∃ (r : ℕ) (χ : Fin r → IsPolynomialRingsEqPred490 n ℚ), (∀ j, MatrixLinearNs2040 D y (matrix_det_eq_lem_2 ℝ (χ j))) ∧ CoreArithmeticNs82 D χ := by
  obtain w | w := normSumDef_16 h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (matrix_linear_eventually_lem_74 (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => matrix_det_eq_lem_2 ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (matrix_det_eq_lem_2 ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : IsPolynomialRingsEqPred490 n ℝ)).const_add (matrix_det_eq_lem_2 ℝ χ)).eventually
      (matrix_linear_eventually_lem_74 p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [matrix_det_eq_lem_2, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def mvpolyPolyMvpolyDef_246 (D : SchemesCurvesNs262 n) (y v : IsPolynomialRingsEqPred490 n ℝ) (s : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem matrix_linear_eq_lem_2600 (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    CoreArithmeticNs20 D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s = -I • mvpoly_poly_eq_lem_10 y - (2 : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ D.w ∧
    PolynomialRingsNs244 D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s = I • ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v + (2 : ℂ)⁻¹ • mvpoly_poly_eq_lem_10 v ∧
    BinaryPolynomial D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s = (I / 2) • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v + s := by
  have a := PolynomialRingsNs96 (k := 0) h.1
  have b := PolynomialRingsNs96 core_arithmetic_eq_lem_15176
  have c : _ ∈ G D ℂ 1 := matrix_linear_eq_zero_lem_640 (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := matrix_linear_eq_zero_lem_640 (j := 1) (k := 1) b c
  have := matrix_linear_eq_of_mvpoly_poly_lem_8 (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ polynomial_rings_lt_lem_158)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => CoreArithmeticNs20 D ℂ *ᵥ z = _ ∧ PolynomialRingsNs244 D ℂ *ᵥ z = _ ∧ BinaryPolynomial D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 v) + (2 : ℂ)⁻¹ • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, matrix_eq_lem_2142, map_pow, matrix_eq_lem_400]; rfl
  rw [mvpolyPolyMvpolyDef_246, e, show (fun i => -I * y i - D.w i / 2) = -I • mvpoly_poly_eq_lem_10 y - (2 : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ D.w from
    funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, matrix_linear_mem_lem_626 b,
    matrix_linear_mem_lem_626 hs, matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 v) (mvpoly_poly_eq_lem_10 y), matrix_eq_lem_1910 s (mvpoly_poly_eq_lem_10 y), matrix_linear_eq_zero_lem_986, matrix_linear_eq_zero_lem_260 hs b, matrix_linear_eq_zero_lem_260 hs c, matrix_linear_eq_zero_lem_1064 hs d,
    matrix_linear_eq_lem_6646 (normSumDef_16 h) _ hs, matrix_linear_eq_zero_lem_1714 h, mulVec_zero]
  module
theorem matrix_linear_iff_lem_266 (h : ConvexMeasureNs26 D y₀) (core_arithmetic_eq_lem_15176 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) ↔ ∃ y ∈ LinearRecurrenceNatNs8 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = mvpolyPolyMvpolyDef_246 D y v s := by
  have p : ∀ {y v s}, ConvexMeasureNs26 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((CoreArithmeticNs20 D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s) i).im) = y := fun a b c => by
    rw [(matrix_linear_eq_lem_2600 a b c).1]; funext i; simp [mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((CoreArithmeticNs20 D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := matrix_linear_nonempty_lem_12 D) ⟨_, _, _, h, core_arithmetic_eq_lem_15176, hs, rfl⟩, p h core_arithmetic_eq_lem_15176 hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (ConvexMeasureNs26 D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => mvpolyPolyMvpolyDef_246 D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, core_arithmetic_eq_lem_15176, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold mvpolyPolyMvpolyDef_246 ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, LinearRecurrenceNatNs8.convex_measure_le_lem_18 q.1, q.2.1, q.2.2, rfl⟩
theorem matrix_linear_exists_lem_896 {X : AbelianHeightsNs14 g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have matrix_linear_eq_lem_9940 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : MatrixLinearNs2372.ArtinGaloisNs1088 g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at matrix_linear_eq_lem_9940; exact congrFun (congrFun matrix_linear_eq_lem_9940 k) l
  rw [artinGaloisDef_132, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem matrix_linear_eq_lem_4674 (l : coefficientNorm) {τ τ' : MatrixLinearNs2372.ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) (c : artinGaloisDef_132 τ * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * artinGaloisDef_132 τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [MatrixLinearNs2372.matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem matrix_lt_lem_48 {a b : Type} : Function.Injective (matrixMatrixDef_14 : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem matrix_eq_lem_692 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_linear_eq_lem_5806 (l : coefficientNorm) (M : IsMatrixLinearIffPred110) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) : InjOn OptimalSubvarieties.matrixLinearDef_1292 (absDef_574 g r) := fun T h T' h' e => by
  rw [(MatrixLinearNs2616 g r T h).2.2.1, (MatrixLinearNs2616 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : tau_2 T = tau_2 T' := (l g).2.1 h.2 h'.2 (matrix_lt_lem_48 e.2.1)
  have b : polynomial_rings_eq_lem_2610 T = polynomial_rings_eq_lem_2610 T' := Matrix.ext fun i j => by simpa [matrixMatrixDef_14] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((LinearRecurrenceNs110 g r).1 T h).1, ← ((LinearRecurrenceNs110 g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace PolynomialRingsNs2078
variable (k : PolynomialRingsNs2078 D g r)
theorem matrix_linear_exists_lem_1066 (h : ConvexMeasureNs26 D y) (p : ∀ j, MatrixLinearNs2040 D y (matrix_det_eq_lem_2 ℝ (k.χ j))) : ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ mvpolyPolyMvpolyDef_106 ℝ (k.E j) *ᵥ u = mvpolyPolyMvpolyDef_106 ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.abs_le_lem_1766 _ q, matrix_linear_eq_zero_lem_1098 h, (matrix_linear_eq_zero_lem_1528 h.1).1, zero_smul, sub_zero]
  refine matrix_linear_exists_lem_896 (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (mvpolyPolyMvpolyDef_106 ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (matrix_linear_eq_zero_lem_640 (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.matrix_linear_eq_lem_12732 (normSumDef_16 h) y
    simp only [PolynomialRingsNs660, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, mvpolyPolyMvpolyDef_106 ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.submodule_abs_le_of_matrix_lem u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.submodule_abs_le_of_matrix_lem u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.polynomial_rings_eq_lem_4284 u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.matrix_linear_eq_lem_13540, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (matrix_linear_eq_zero_lem_806 (k.polynomial_rings_eq_lem_4284 u)).2.1,
      (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 (j := 0) h.1 (k.polynomial_rings_eq_lem_4284 u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.polynomial_rings_eq_lem_4284 u) c)⟩
    by_cases c : mvpolyPolyMvpolyDef_106 ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.polynomial_rings_eq_lem_4284 u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : CoreArithmeticNs82 D k.χ) (M : IsMatrixLinearIffPred110)
theorem matrix_linear_iff_lem_576 (x : IsPolynomialRingsEqPred490 n R) : k.ρ R M x = linearRecurrenceDef (-absDef_436 D R (CoreArithmeticNs20 D R *ᵥ x)) (k.a R (CoreArithmeticNs20 D R *ᵥ x)) (k.v R (PolynomialRingsNs244 D R *ᵥ x)) (k.s R (BinaryPolynomial D R *ᵥ x)) := by
  rw [complex_analytic_lt_lem_8, absDef_20, matrix_linear_ne_zero_lem_16, polynomial_rings_le_lem_6]; rfl
theorem matrix_linear_iff_lem_876 {c : R} {a v S x} : linearRecurrenceDef c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -absDef_436 D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem matrix_linear_iff_lem_402 {x y : IsPolynomialRingsEqPred490 n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -absDef_436 D R y = -absDef_436 D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.matrix_linear_iff_lem_876 M
theorem matrix_linear_eq_zero_lem_828 {x : IsPolynomialRingsEqPred490 n R} (h : x ∈ G D R 2) : k.ρ R M x = linearRecurrenceDef 0 0 0 (k.s R x) := by simp [k.matrix_linear_iff_lem_576, polynomial_rings_exists_lem_626 h, absDef_436]
include S
theorem matrix_linear_eq_zero_lem_1350 : r = 0 ∨ absDef_436 D R (matrix_det_eq_lem_2 R D.w) = 1 :=
  S.imp And.left fun q => (matrix_linear_eq_lem_4172 (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem matrix_linear_iff_lem_906 : k.a R (matrix_det_eq_lem_2 R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.abs_le_lem_1766 _ q, (k.matrix_linear_eq_zero_lem_1350 S).resolve_left j.pos.ne', (matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158).1, ← W, submodule_iff_lem_66.1 q]; simp
theorem sum_eq_lem_20 (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (t : τ ∈ absDef_314 g)
    (e : artinGaloisDef_132 τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ absDef_574 g r, tau_2 T = τ ∧ polynomial_rings_eq_lem_2610 T = k.v ℝ v ∧ OptimalSubvarieties.matrixLinearDef_1292 T = (2 * I) • k.ρ ℂ M (mvpolyPolyMvpolyDef_246 D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (LinearRecurrenceNs110 g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨linear_recurrence_eq_lem_96, f1, f2⟩ := matrix_linear_eq_lem_2600 h core_arithmetic_eq_lem_15176 hs
  have sumDef_200 := PolynomialRingsNs96 (k := 0) h.1
  have v1 := PolynomialRingsNs96 core_arithmetic_eq_lem_15176
  have e1 : matrixMatrixDef_14 (artinGaloisDef_132 τ) = (2 : ℂ) • k.a ℂ (mvpoly_poly_eq_lem_10 y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.matrix_det_eq_lem_208 ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : matrixMatrixDef_14 (k.v ℝ v) = k.v ℂ (mvpoly_poly_eq_lem_10 v) := k.matrix_eq_lem_2188 ofRealHom v
  have matrix_linear_eq_lem_9940 : k.v ℂ (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v) = k.a ℂ (mvpoly_poly_eq_lem_10 y) * k.v ℂ (mvpoly_poly_eq_lem_10 v) := by
    rw [k.matrix_linear_eq_lem_4074, ← k.matrix_linear_ne_zero_lem_16 (mvpoly_poly_eq_lem_10 y), (matrix_linear_eq_zero_lem_1528 sumDef_200).2.1, matrix_linear_eq_zero_lem_1714 h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(MatrixLinearNs2616 g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.matrix_linear_iff_lem_576, mulVec_smul, mulVec_smul, mulVec_smul, linear_recurrence_eq_lem_96, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, matrix_eq_lem_692, show matrixMatrixDef_14 (matrixLinearDef_962 _ _) = matrixLinearDef_962 (matrixMatrixDef_14 _) (matrixMatrixDef_14 _) from matrix_linear_eq_lem_6560 ofRealHom _ _, matrix_eq_lem_692, e1, e2]
  simp only [map_smul, map_sub, map_add, k.matrix_linear_iff_lem_906 S, matrix_linear_eq_lem_9940, k.matrix_linear_eq_lem_6978 (normSumDef_16 h) (mvpoly_poly_eq_lem_10 v), matrix_linear_eq_zero_lem_242, matrix_linear_eq_zero_lem_582 v1, matrixLinearDef_962, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.matrix_linear_eq_zero_lem_1350 (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [absDef_436, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← absDef_436, ← absDef_436, q, matrix_linear_eq_zero_lem_1714 h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : MatrixMatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : MatrixLinearNs42 D L' α β) (h : ConvexMeasureNs26 D y₀)
include A h
theorem inj (x : IsPolynomialRingsEqPred490 n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (matrix_det_eq_lem_2 ℝ x) = 0 := (matrix_sum_eq_lem_132 (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.submoduleDef_248 (d := matrix_det_eq_lem_2 ℝ x) h (matrix_linear_mem_lem_1398 (Rat.castHom ℝ) t.1)
      (A.matrix_iff_lem_44.2 (by rw [z, mul_zero])) (by simp [matrix_linear_eq_lem_12614, z]) (by simp [matrix_linear_eq_lem_12614, z])) i)
  obtain ⟨-, w⟩ | ⟨abelianHeightsDef_526, -, N, p⟩ := S
  · exact ⟨IsMvpolyPolyLtPred w x, matrix_eq_lem_776 fun u => ((A.matrix_linear_iff_lem_946 (IsMvpolyPolyLtPred w x)).1 q u (IsMvpolyPolyLtPred w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.matrix_linear_iff_lem_402 M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : absDef_436 D ℚ x = 0 := by simpa [absDef_436] using c.resolve_left abelianHeightsDef_526
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero abelianHeightsDef_526)
  have u : ∀ z, mvpolyPolyMvpolyDef_106 ℚ (k.E j) *ᵥ z = 0 → PolynomialRingsNs244 D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.matrix_linear_eq_lem_10732 (i := j) (j := j) z).symm
  have core_arithmetic_le_lem_5742 : BinaryPolynomial D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (BinaryPolynomial D ℚ *ᵥ x), ← matrix_eq_lem_1438 (k.χ j), ← matrix_eq_lem_1438 (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← matrix_linear_exists_lem_22 (D := D) x, core_arithmetic_le_lem_5742, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact matrix_abs_lt_lem_2 x
  refine ⟨x0, matrix_eq_lem_776 fun z => ?_⟩
  have := k.abs_le_lem_1766 (j := j) x (prod_eq_lem_6 z)
  rw [e0, c, (matrix_linear_eq_zero_lem_1528 x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← matrix_linear_exists_lem_22 (D := D) z, mulVec_add, mulVec_add, (A.matrix_linear_iff_lem_946 x0).1 q _ (matrix_abs_lt_lem_2 z), matrix_linear_eq_lem_6646 (normSumDef_16 h) _ (log_sum_prod_exists_lem z), c, ← (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 x0 (prod_eq_lem_6 z))).2.1,
    u _ this.symm]
  simp
theorem matrix_eq_lem_470 {x x' : IsPolynomialRingsEqPred490 n R} (e : k.ρ R M x = k.ρ R M x') (q : mvpolyPolyMvpolyDef_106 R α *ᵥ x = mvpolyPolyMvpolyDef_106 R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (matrix_eq_zero_lem_294 fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.sum_lt_lem_128] at e
    rw [← k.sum_lt_lem_128, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (matrix_linear_eq_of_matrix_lem_24 φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← matrix_linear_eq_zero_lem_1356, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : coefficientNorm) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) (p : ∀ j, MatrixLinearNs2040 D y₀ (matrix_det_eq_lem_2 ℝ (k.χ j))) (core_arithmetic_eq_lem_15176 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) ↔ ∃ x ∈ absDef_574 g r ×ˢ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀), mvpoly_poly_eq_lem_10 x.2 = I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ μ ∧
      OptimalSubvarieties.matrixLinearDef_1292 x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ mvpoly_poly_eq_lem_10 y := fun y => by rw [matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_1014 ofRealHom]; rfl
  have f : ∀ {y v s}, ConvexMeasureNs26 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) = I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ mvpolyPolyMvpolyDef_246 D y v s := fun a b d => by
    rw [← A.matrix_linear_eq_zero_lem_960 (R := ℂ), ← mulVec_mulVec, (matrix_linear_eq_lem_2600 a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.matrix_linear_iff_lem_906, c]; simp [smul_smul]
  rw [matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.matrix_linear_exists_lem_1066 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) fun j => (A.abs_exists_lem_148 h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.sum_eq_lem_20 S M LinearRecurrenceNs110 MatrixLinearNs2616 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) b d t e
    exact ⟨(T, _), ⟨q, A.combinatorics_graph_exists_lem_4 h a⟩, f (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.combinatorics_graph_eq_lem_462 h o
  have hy := LinearRecurrenceNatNs8.convex_measure_le_lem_18 a
  have sumDef_200 := PolynomialRingsNs96 (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.matrix_linear_exists_lem_1066 hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, prod_eq_lem_6 _, k.matrix_linear_ne_zero_lem_16 _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v + s = BinaryPolynomial D ℂ *ᵥ μ :=
    ⟨_, sub_mem (log_sum_prod_exists_lem μ) (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_640 (j := 1) (k := 1) (PolynomialRingsNs96 b) (matrix_linear_eq_zero_lem_640 (j := 0) (k := 1) sumDef_200 (PolynomialRingsNs96 b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, matrix_linear_eq_lem_9940⟩ := k.sum_eq_lem_20 S M LinearRecurrenceNs110 MatrixLinearNs2616 hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.matrix_eq_lem_470 (x := (2 * I) • μ) (x' := (2 * I) • mvpolyPolyMvpolyDef_246 D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 matrix_linear_eq_lem_9940
  obtain ⟨a0, a1, a2, -⟩ := (k.matrix_linear_iff_lem_876 M).1 ((MatrixLinearNs2616 g r T q).2.2.1.symm.trans e2)
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (k.matrix_linear_iff_lem_876 M).1 ((MatrixLinearNs2616 g r T' q').2.2.1.symm.trans matrix_linear_eq_lem_9940)
  have g1 : tau_2 T = τ := matrix_linear_eq_lem_4674 l q.2 t (matrix_lt_lem_48 (by
    have := k.matrix_linear_eq_lem_3352 (CoreArithmeticNs20 D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y)
    rw [(A.matrix_linear_iff_lem_946 (sub_mem (matrix_abs_lt_lem_2 _) (Submodule.smul_mem _ _ sumDef_200))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.matrix_linear_eq_zero_lem_960, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ sumDef_200, map_zero, map_sub, k.absDef_20,
      two_smul ℂ (mvpoly_poly_eq_lem_10 y), map_add, ← show matrixMatrixDef_14 (k.a ℝ y) = k.a ℂ (mvpoly_poly_eq_lem_10 y) from k.matrix_det_eq_lem_208 ofRealHom y] at this
    rw [matrix_eq_lem_692, matrix_eq_lem_692, a1, e, two_smul ℝ, show matrixMatrixDef_14 (k.a ℝ y + k.a ℝ y) = matrixMatrixDef_14 _ + matrixMatrixDef_14 _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : polynomial_rings_eq_lem_2610 T = polynomial_rings_eq_lem_2610 T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [matrixMatrixDef_14, PolynomialRingsNs2078.v, mvpolyPolyMvpolyDef_106, mulVec, dotProduct] using this
  refine (k.matrix_linear_iff_lem_402 M).2 ⟨a0.elim .inl fun a0 => matrix_linear_eq_lem_4104.imp_right a0.symm.trans, by rw [← a1, ← mvpoly_poly_eq_lem_1986, g1, t1],
    by rw [← a2, ← polynomial_rings_eq_lem_4406, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.polynomial_rings_le_lem_6, ← k.polynomial_rings_le_lem_6 (mvpolyPolyMvpolyDef_246 _ _ _ _), (matrix_linear_eq_lem_2600 hy b d).2.2, d']
end PolynomialRingsNs2078

theorem matrix_linear_eq_lem_7466 (l : coefficientNorm) (M : IsMatrixLinearIffPred110) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) (sp : MatrixLinearNs806.IsMatrixLinearExistsPred538) (pd : MatrixLinearNs806.ArtinGaloisNs40) : IsComplexAnalyticExistsPred32 := by
  rintro n D _ ⟨y₀, v₀, s₀, h, core_arithmetic_eq_lem_15176, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := matrix_linear_eventually_lem_2 D
  obtain ⟨r, _, p, S⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 h
  obtain ⟨g, k, rfl⟩ := matrix_linear_eq_lem_12606 h _ p
  obtain ⟨CoreArithmeticNs3580, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd CoreArithmeticNs3580 ⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩
  have c : ∀ x i j, k.ρ ℚ M x (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inl i)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = (mvpolyPolyMvpolyDef_106 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [PolynomialRingsNs2078.ρ, PolynomialRingsNs2078.ρ₀, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, PolynomialRingsNs2078.v]
  have c' : ∀ (v : Fin r → IsPolynomialRingsEqPred490 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inl i)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j)))) =
      ∑ j, mvpolyPolyMvpolyDef_106 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, CoreArithmeticNs3580, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ absDef_574 g r ×ˢ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) ∧ mvpoly_poly_eq_lem_10 x.2 = I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ μ ∧ OptimalSubvarieties.matrixLinearDef_1292 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.matrix_linear_eq_lem_1758 M (normSumDef_16 h) x⟩, ⟨A.inj_exists_of_matrix_lem, k.inj S M A h, ?_, fun x q => (A.matrix_linear_iff_lem_946 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.polynomial_rings_eq_lem_4284 u, (c' _).trans (k.submodule_abs_le_of_matrix_lem u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.matrix_linear_eq_zero_lem_828 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.matrix_linear_eq_zero_lem_828 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.matrix_linear_eq_lem_12732 (normSumDef_16 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (OptimalSubvarieties.IsConvexMeasureLtPred g r), ← matrix_eq_lem_1438 D.w, k.matrix_linear_iff_lem_576, OptimalSubvarieties.IsConvexMeasureLtPred,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.matrix_linear_iff_lem_876 M).2 ⟨(k.matrix_linear_eq_zero_lem_1350 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [complex_analytic_lt_lem_8, q]; simp [absDef_436]
    · simp [matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158, k.matrix_linear_iff_lem_906 S]
  · have := k.rel (μ := μ) S M A h l LinearRecurrenceNs110 MatrixLinearNs2616 p core_arithmetic_eq_lem_15176 hs
    rw [show ∑ i, μ i • OptimalSubvarieties.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_lt_lem_128 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (matrix_linear_eq_lem_5806 l M LinearRecurrenceNs110 MatrixLinearNs2616 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.matrix_linear_eq_lem_10732, matrix_linear_eq_zero_lem_806 (a j), matrix_linear_eq_zero_lem_806 (b j), -mulVec_mulVec] using
      congrArg (mvpolyPolyMvpolyDef_106 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (polynomial_rings_exists_lem_626 q).2.2, (matrix_linear_eq_zero_lem_1528 (IsMvpolyPolyLtPred w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.matrix_linear_eq_zero_lem_828 M q, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, PolynomialRingsNs2078.s, polynomial_rings_exists_lem_626 q, matrix_eq_lem_1438] using d (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl j))) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem matrix_linear_eq_lem_4154 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) : IsComplexAnalyticExistsPred32 := matrix_linear_eq_lem_7466 a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_1226 a.l.val_fld_5166 y.abs_prod_exists_lem_2 y.pd
end MixedShimura.S
