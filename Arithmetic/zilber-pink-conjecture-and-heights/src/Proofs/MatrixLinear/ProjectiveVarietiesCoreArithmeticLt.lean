import Proofs.MatrixLinear.ProjectiveVarietiesMatrixLinearEqPart13

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32 IsMultiplicativeSpectrumPoint ConvexMeasureNs412)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 core_arithmetic_eq_lem_17920 combinatorics_graph_eq_lem_20 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 tau_2 matrixMatrixDef_14 MatrixLinearNs1276 IsMatrixLinearMemPred2)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

theorem core_arithmetic_lt_lem_20 {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem matrix_linear_eq_lem_13412 {u u' : CoreArithmeticNs1920 n ℚ} (h : ArtinGaloisNs846 1 u) (h' : ArtinGaloisNs846 1 u') (i : u * u' = 1) : ∃ γ : matrixLinearDef_768 n, submoduleDef_162 γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := core_arithmetic_lt_lem_20 (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem matrix_linear_eq_lem_6710 {β : AbelianHeightsNs14 (g + r) ℚ} (h : ArtinGaloisNs846 1 β) (p : IsMatrixLinearMemPred2 β) : ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ ∧ combinatoricsGraphDef_32 γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (core_arithmetic_lt_lem_20 ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [OptimalSubvarieties.low, Pi.single_apply] using congrFun (p.2 k) i
theorem artin_galois_eq_lem_3544 {E : PolynomialRingsNs280} {δ : matrixLinearDef_768 E.n} (h : MatrixLinearNs2814 E.L (submoduleDef_162 δ)) {y} (m : y ∈ E.X) (m' : arithmeticAction δ y ∈ E.X) : PureShimura.IsMatrixLinearEqPred634 E.L E.y₀ δ := by
  have sub : ∀ {δ : matrixLinearDef_768 E.n}, MatrixLinearNs2814 E.L (submoduleDef_162 δ) → ∀ y ∈ E.X, arithmeticAction δ y ∈ E.X → arithmeticAction δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact MatrixLinearNs2814.matrix_linear_nonempty_lem_12 (by rw [artinGaloisDef_1108, ← matrix_eq_lem_2276]; exact matrix_linear_iff_lem_194.1 h) (matrix_linear_eq_lem_8980 δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => core_arithmetic_lt_lem_20 ?_, (sub h y m m').antisymm fun z o => ⟨arithmeticAction δ⁻¹ z, sub (h.core_arithmetic_eq_lem_90 (core_arithmetic_eq_lem_376 δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [arithmeticAction, arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).2, one_mulVec]
  · rw [arithmeticAction, arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).1, one_mulVec]
theorem tot_deg_sum_prod_mem_lem {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, matrix_eq_lem_1912 p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem mvpoly_poly_ne_zero_lem_320 {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef)
    (p' : (mvpolyPolyMvpolyDef_106 ℝ K' * θ).PosDef) : mvpolyPolyMvpolyDef_106 ℝ (K⁻¹ * K') * θ = θ * mvpolyPolyMvpolyDef_106 ℝ (K⁻¹ * K') := by
  have k : mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K = 1 := by rw [← matrix_eq_lem_2100, matrix_mem_of_det_lem p, matrix_eq_lem_1778]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef → mvpolyPolyMvpolyDef_106 ℝ K * θ = -(θᵀ * mvpolyPolyMvpolyDef_106 ℝ K) := fun s p => by
    rw [← matrix_eq_lem_1912 p, transpose_mul, ← matrix_eq_lem_2386, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [matrix_eq_lem_2100]
  linear_combination (norm := noncomm_ring) mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * t s' p' - mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * t s p * mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K' + k * θ * mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K' +
    mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * mvpolyPolyMvpolyDef_106 ℝ K'
theorem matrix_linear_le_lem_12 (j : Fin r) (x y : IsPolynomialRingsEqPred490 n ℚ) : (core_arithmetic_eq_lem_154 e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ core_arithmetic_eq_lem_154 e j *ᵥ y = 2⁻¹ * matrixLinearDef_962 (coreArithmeticDef_584 e x) (coreArithmeticDef_584 e y) j j := by
  rw [matrixLinearDef_962, Matrix.sub_apply, ← transpose_apply ((coreArithmeticDef_584 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, matrix_iff_lem_28, matrix_iff_lem_28, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure MatrixLinearNs900 (u : CoreArithmeticNs1920 n ℚ) : Prop where
  hm : MatrixLinearNs2814 D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, CoreArithmeticNs20 D ℚ *ᵥ y = 0 → CoreArithmeticNs20 D ℚ *ᵥ u *ᵥ y = 0
  w : CoreArithmeticNs20 D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : mvpolyPolyMvpolyDef_106 ℂ u *ᵥ μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀
theorem tensorPower : CoreArithmeticNs20 D ℚ *ᵥ D.w = D.w := (matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158).1
theorem matrix_linear_eq_lem_7568 (x : IsPolynomialRingsEqPred490 n ℚ) : ad D.L ℚ D.w *ᵥ x = PolynomialRingsNs244 D ℚ *ᵥ x + (2 : ℚ) • BinaryPolynomial D ℚ *ᵥ x := by
  conv_lhs => rw [← matrix_linear_exists_lem_22 (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from matrix_abs_lt_lem_2 x, show ad D.L ℚ D.w *ᵥ _ = _ from prod_eq_lem_6 x,
    show ad D.L ℚ D.w *ᵥ _ = _ from log_sum_prod_exists_lem x]
  simp
def submoduleZmodDef_2 (F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ) (u : CoreArithmeticNs1920 n ℚ) : AbelianHeightsNs14 g ℚ := ∑ j, core_arithmetic_eq_lem_154 e j * u * F j
variable {u u' : CoreArithmeticNs1920 n ℚ}
theorem MatrixLinearNs900.absDef_436 (q : MatrixLinearNs900 D μ₀ u) (i : u * u' = 1) (x : IsPolynomialRingsEqPred490 n ℚ) : absDef_436 D ℚ (u *ᵥ x) = absDef_436 D ℚ x := by
  have : matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w = matrix_linear_mem_lem_2370 D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (PolynomialRingsNs244 D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • BinaryPolynomial D ℚ *ᵥ u *ᵥ D.w)) (core_arithmetic_exists_lem_766 (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), submodule_iff_lem_66.1 (prod_eq_lem_6 _), submodule_iff_lem_66.1 (log_sum_prod_exists_lem _), smul_smul, zero_mulVec] at this
    rw [← matrix_linear_exists_lem_22 (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [inj_card_abs_le_lem, inj_card_abs_le_lem, matrix_eq_lem_1438, show (u *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.matrix_linear_mem_lem_2370 i]]
theorem MatrixLinearNs900.polynomial_rings_exists_lem_10 (q : MatrixLinearNs900 D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  matrix_eq_lem_776 fun v => by
    have := (matrix_linear_iff_lem_1118 e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, matrix_linear_iff_lem_1118, q.hm.matrix_linear_eq_lem_11628 i]
    exact matrix_eq_lem_776 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : CoreArithmeticStruct268) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include a h₀
include e in
theorem matrix_linear_prop_lem_860 {γ : matrixLinearDef_768 n} (h : IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast)) : MatrixLinearNs900 D μ₀ (submoduleDef_162 γ) := by
  rw [← matrix_eq_lem_2276] at h
  generalize submoduleDef_162 γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : mvpolyPolyMvpolyDef_106 ℂ u *ᵥ μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (matrix_eq_lem_1014 ofRealHom u)⟩
  have hm : MatrixLinearNs2814 D.L u := matrix_linear_iff_lem_194.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((matrix_linear_eq_of_matrix_lem_546 u s).symm.trans (h.2.2.1 _ (matrix_linear_mem_lem_1398 (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := matrix_eq_lem_888 e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, matrix_linear_eq_zero_lem_1356])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, CoreArithmeticNs20 D ℚ *ᵥ x = -D.w → CoreArithmeticNs20 D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(matrix_linear_exists_lem_284 x z).1, p, matrix_linear_eq_lem_11984, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from matrix_abs_lt_lem_2 z]; simp
  have hi : ∀ y, CoreArithmeticNs20 D ℚ *ᵥ y = 0 → CoreArithmeticNs20 D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := matrix_linear_exists_lem_22 (D := D) (ad D.L ℚ x *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y)
    rw [k _ _ p, (matrix_linear_exists_lem_284 x _).2.1, p, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).2.1, matrix_linear_eq_lem_11984, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from prod_eq_lem_6 y, mulVec_zero] at d
    have s := add_mem (log_sum_prod_exists_lem (D := D) (ad D.L ℚ x *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y)) (log_sum_prod_exists_lem y)
    rw [show y = BinaryPolynomial D ℚ *ᵥ ad D.L ℚ x *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y + BinaryPolynomial D ℚ *ᵥ y - ad D.L ℚ x *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - matrix_linear_exists_lem_22 (D := D) y, mulVec_sub, fix _ s, hm.matrix_linear_le_of_matrix_lem_2, mulVec_sub, k _ _ p', (polynomial_rings_exists_lem_626 s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, tensorPower, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ} (hF : MatrixLinearNs2386 e F)
include hF
omit a h₀ in
theorem MatrixLinearNs2386.ext {A A' : AbelianHeightsNs14 g ℚ} (h : ∀ y, CoreArithmeticNs20 D ℚ *ᵥ y = 0 → A * coreArithmeticDef_584 e y = A' * coreArithmeticDef_584 e y) : A = A' := matrix_eq_lem_776 fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, matrix_iff_lem_28]
  exact funext fun i => congrFun (congrFun (h _ (matrix_linear_eq_zero_lem_806 (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem MatrixLinearNs2386.poly_analytic_eq_lem (j) : submoduleZmodDef_2 e F u * core_arithmetic_eq_lem_154 e j = core_arithmetic_eq_lem_154 e j * (u * PolynomialRingsNs244 D ℚ) := by
  rw [submoduleZmodDef_2, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : MatrixLinearNs900 D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem MatrixLinearNs2386.matrixLinearDef_1624 (y) : submoduleZmodDef_2 e F u * coreArithmeticDef_584 e y = coreArithmeticDef_584 e (u *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y) ∧ (CoreArithmeticNs20 D ℚ *ᵥ y = 0 → submoduleZmodDef_2 e F u * coreArithmeticDef_584 e y = coreArithmeticDef_584 e (u *ᵥ y)) := by
  have := (linear_recurrence_iff_lem_94 e (A := submoduleZmodDef_2 e F u) (x := y) (y := u *ᵥ PolynomialRingsNs244 D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.poly_analytic_eq_lem]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) y, o, zero_add, mulVec_add, q.fix _ (log_sum_prod_exists_lem y), map_add, (core_arithmetic_eq_lem_304 e a (coreArithmeticDef_14 e a (log_sum_prod_exists_lem y))).2.1, add_zero, ← this]
theorem MatrixLinearNs2386.convexMeasureDef_680 : (submoduleZmodDef_2 e F u)ᵀ * (∑ j, (core_arithmetic_eq_lem_154 e j * F j)ᵀ * -J (Fin g) ℚ * (core_arithmetic_eq_lem_154 e j * F j)) * submoduleZmodDef_2 e F u =
    ∑ j, (core_arithmetic_eq_lem_154 e j * F j)ᵀ * -J (Fin g) ℚ * (core_arithmetic_eq_lem_154 e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mvpoly_poly_coeff_eq_lem_76 fun x y => ?_
  have o := fun x => (matrix_linear_eq_zero_lem_806 (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (submoduleZmodDef_2 e F u), ← (hF.matrix_eq_lem_1490 a).1 ⟨_, hF.poly_analytic_eq_lem⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (linear_recurrence_iff_lem_94 e).1 ((hF.matrixLinearDef_1624 a q _).2 (o _)), matrix_linear_le_lem_12]
  rw [core_arithmetic_eq_lem_9548 e a h₀ (o _) (o _), core_arithmetic_eq_lem_9548 e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.matrix_linear_le_of_matrix_lem_2, q.fix _ (matrix_linear_eq_zero_lem_640 (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem MatrixLinearNs2386.absDef_14 (x) : submoduleZmodDef_2 e F u * core_arithmetic_eq_lem_60 e x = core_arithmetic_eq_lem_60 e (u *ᵥ x) * submoduleZmodDef_2 e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, IsIntegralExistsPred e a h₀ x o, (hF.matrixLinearDef_1624 a q y).2 o, IsIntegralExistsPred e a h₀ _ (q.hi _ o), q.absDef_436 i, ← q.hm.matrix_linear_le_of_matrix_lem_2, ← mulVec_smul, ← mulVec_sub,
    (hF.matrixLinearDef_1624 a q _).2 (by rw [mulVec_sub, mulVec_smul, (matrix_linear_exists_lem_284 x y).1, o]; simp)]
theorem MatrixLinearNs2386.rel (s : submoduleZmodDef_2 e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * combinatorics_graph_eq_lem_20 (submoduleZmodDef_2 e F u) (-coreArithmeticDef_584 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • mvpolyPolyIdealDef_138 e (u *ᵥ D.w)) =
    combinatorics_graph_eq_lem_20 (submoduleZmodDef_2 e F u) (-coreArithmeticDef_584 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • mvpolyPolyIdealDef_138 e (u *ᵥ D.w)) * e.ρ x := by
  have w := (sum_eq_lem_32 e a h₀ (u *ᵥ D.w)).trans (((a.l.val_fld_388 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.absDef_436 i]; exact (((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((sum_eq_lem_32 e a h₀ _).symm.trans (core_arithmetic_prop_of_inj_lem_8 e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (core_arithmetic_eq_lem_304 e a (matrix_linear_eq_lem_11252 e a w (sum_eq_lem_32 e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.matrix_linear_le_of_matrix_lem_2, q.absDef_436 i, show core_arithmetic_eq_lem_60 e (u *ᵥ D.w) = 0 by rw [← (polynomial_rings_eq_lem_3520 e a _).1, q.w, (core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)).1], matrix_linear_eq_lem_7568, mulVec_add, mulVec_smul,
    q.fix _ (log_sum_prod_exists_lem _), map_add, map_smul, (polynomial_rings_eq_lem_3520 e a _).2.2, (core_arithmetic_eq_lem_304 e a (coreArithmeticDef_14 e a (log_sum_prod_exists_lem _))).2.1, ← (hF.matrixLinearDef_1624 a q _).1] at k
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k x
  have linear_recurrence_eq_lem_320 := (k (PolynomialRingsNs244 D ℚ *ᵥ x)).2
  rw [(matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 x)).2.1, (core_arithmetic_eq_lem_304 e a (sum_eq_lem_26 e a (prod_eq_lem_6 x))).2.2, matrix_linear_eq_zero_lem_582 (k := 0) (prod_eq_lem_6 x), ← (hF.matrixLinearDef_1624 a q _).1] at linear_recurrence_eq_lem_320
  rw [sum_eq_lem_32 e a h₀ x, val_lt_lem_128 a s _ _ _ _ _ (matrix_linear_exists_lem_734 e a x).2.1, sum_eq_lem_32 e a h₀ (u *ᵥ x), q.absDef_436 i, hF.absDef_14 a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace linear_recurrence_eq_lem_486 : coreArithmeticDef_584 e (u *ᵥ x) = submoduleZmodDef_2 e F u * coreArithmeticDef_584 e x - core_arithmetic_eq_lem_60 e (u *ᵥ x) * -coreArithmeticDef_584 e (u *ᵥ D.w) + -absDef_436 D ℚ x • -coreArithmeticDef_584 e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at linear_recurrence_eq_lem_486; linear_combination (norm := module) -linear_recurrence_eq_lem_486
  rw [linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_500 ⊢
  congr 2
  simp only [matrixLinearDef_962, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • linear_recurrence_eq_lem_500 - (2 : ℚ)⁻¹ • linear_recurrence_eq_lem_320
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : matrixLinearDef_768 n, IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast) → IsMatrixLinearEqPred634 D μ₀ (γ⁻¹.1.map Int.cast) → MatrixLinearNs774 N γ.1 1 →
    ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧ MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ) := by
  obtain ⟨F, hF⟩ := artinGaloisDef_752 e a
  obtain ⟨s, hs⟩ := coeffSumDef_2 e
  generalize hK : ∑ j, (core_arithmetic_eq_lem_154 e j * F j)ᵀ * -J (Fin g) ℚ * (core_arithmetic_eq_lem_154 e j * F j) = K
  have pd : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (mvpolyPolyMvpolyDef_106 ℝ K * artinGaloisDef_132 (tau_2 (e.σ μ).1)).PosDef := fun μ m => by
    convert tot_deg_sum_prod_mem_lem (matrix_mem_lem_96 e a m) (E := fun j => mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvpolyPolyMvpolyDef_106 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvpolyPolyMvpolyDef_106 ℝ _ * _ = _
    rw [matrix_eq_lem_2100 _ (core_arithmetic_eq_lem_154 e j * F j), matrix_eq_lem_2100 _ (-J _ ℚ), matrix_eq_lem_2386, mul_assoc, hF.matrix_linear_mem_lem_1578 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) => mvpoly_poly_ne_zero_lem_320 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : AbelianHeightsNs14 g ℚ)])
    (by simp) (pd μ m) (matrix_mem_lem_96 e a m)
  obtain ⟨M, hM, h⟩ := matrix_exists_lem_252 (submoduleMatrixAbsDef K (K⁻¹ * -J (Fin g) ℚ))
  have mvpolyPolyDef_976 : IsLinearMap ℚ (submoduleZmodDef_2 e F) := ⟨by simp [submoduleZmodDef_2, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [submoduleZmodDef_2, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := matrix_exists_lem_252 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (matrix_linear_eq_of_matrix_lem_86 mvpolyPolyDef_976 hM) (matrix_linear_eq_of_matrix_lem_86 (f := fun X : CoreArithmeticNs1920 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (matrix_linear_eq_lem_3854
    (matrix_linear_eq_of_matrix_lem_86 (f := fun X : CoreArithmeticNs1920 n ℚ => coreArithmeticDef_584 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (matrix_linear_eq_of_matrix_lem_86 (f := fun X : CoreArithmeticNs1920 n ℚ => mvpolyPolyIdealDef_138 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := matrix_linear_prop_lem_860 e a h₀ A
  have q' := matrix_linear_prop_lem_860 e a h₀ A'
  obtain ⟨i, i'⟩ := core_arithmetic_eq_lem_376 γ
  have c : ArtinGaloisNs846 N (submoduleDef_162 γ - 1) := matrix_linear_prop_of_matrix_lem_290 c
  have c' : ArtinGaloisNs846 N (submoduleDef_162 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.artin_galois_iff_lem_86 (B := submoduleDef_162 γ⁻¹) (polynomial_rings_eq_lem_6602 _)).mvpoly_poly_eq_lem_14
  generalize submoduleDef_162 γ = u, submoduleDef_162 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, ArtinGaloisNs846 N (X - 1) → ArtinGaloisNs846 M (submoduleZmodDef_2 e F X - 1) ∧ ArtinGaloisNs846 1 (submoduleZmodDef_2 e F X) ∧ ArtinGaloisNs846 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mvpolyPolyDef_976.map_sub, show submoduleZmodDef_2 e F 1 = 1 by simpa [submoduleZmodDef_2] using hF.1] at this
    exact ⟨this, by simpa using this.mvpoly_poly_eq_lem.add matrix_linear_le_lem_66, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).mvpoly_poly_eq_lem.add matrix_linear_le_lem_66⟩
  have combinatoricsGraphDef_306 : IsCardProdExistsPred12 (mvpolyPolyMvpolyDef_106 ℂ u *ᵥ μ₀) = mvpolyPolyMvpolyDef_106 ℝ u *ᵥ IsCardProdExistsPred12 μ₀ := matrix_linear_iff_lem_192 fun φ => by
    rw [matrix_linear_eq_zero_lem_1356]
    exact .trans (by rw [mulVec_smul]; rfl) (matrix_linear_eq_zero_lem_1356 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : submoduleZmodDef_2 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.convexMeasureDef_680 a h₀ q
    have k' := mul_eq_one_comm.1 (matrix_mem_of_det_lem (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.matrixLinearDef_1624 a q' y).2 o, (hF.matrixLinearDef_1624 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_exists_lem_46 e a m, matrix_exists_lem_46 e a q.mem, combinatoricsGraphDef_306, matrix_linear_eq_zero_lem_1356, hF.absDef_14 a h₀ q i])
    linear_combination (norm := noncomm_ring) (submoduleZmodDef_2 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (submoduleZmodDef_2 e F u)ᵀ * k' * J (Fin g) ℚ * submoduleZmodDef_2 e F u)
  have b := (h3 _ c).mvpoly_poly_eq_lem_14
  have d := (h4 _ c).matrix_linear_le_lem_2338 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)).2.1, sub_zero] at b
  rw [(core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := matrix_linear_eq_lem_6710 (by simpa using ArtinGaloisNs846.add (matrix_linear_prop_lem_1692 (h1 _ c).1.mvpoly_poly_eq_lem b.mvpoly_poly_eq_lem ((b.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).core_arithmetic_prop_lem_12 ((((b.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 b.mvpoly_poly_eq_lem).matrix_linear_le_lem_2338 _).mono 1 (by simp)))) matrix_linear_le_lem_66)
    ((((a.l.val_fld_346 g r).1 ℚ).1 _).2 ⟨_, sp, -coreArithmeticDef_584 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • mvpolyPolyIdealDef_138 e (u *ᵥ D.w), (matrix_linear_exists_lem_734 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := matrix_linear_eq_lem_13412 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.polynomial_rings_exists_lem_10 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) u := ⟨e2 ▸ q.polynomial_rings_exists_lem_10 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, artin_galois_eq_lem_3544 (fun x => matrix_eq_lem_776 fun y => ?_) (polynomial_rings_nonempty_lem e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← matrix_linear_exists_lem_424, ← R.polynomial_rings_exists_lem_10, q.hm.matrix_linear_le_of_matrix_lem_2]
  · convert (polynomial_rings_nonempty_lem e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction, ← matrix_eq_lem_2276, ← mulVec_smul, ← sumDef_444 e m, ← sumDef_444 e q.mem, combinatoricsGraphDef_306, mulVec_mulVec, ← matrix_eq_lem_2100, R.1]
end MixedShimura.ProjectiveVarieties
