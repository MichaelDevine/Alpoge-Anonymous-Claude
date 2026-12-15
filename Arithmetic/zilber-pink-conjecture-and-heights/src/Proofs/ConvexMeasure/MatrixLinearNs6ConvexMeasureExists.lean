import Proofs.MatrixLinear.MatrixLinearNs6MatrixLinearLt
import Proofs.CoreArithmetic.SPolynomialRingsNs1260

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set
open MatrixLinearNs2372 (AbelianHeightsNs14 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm ArtinGaloisNs1088)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 combinatorics_graph_eq_lem_20 artin_galois_mem_lem_1100 matrixMatrixDef_14 absDef_574 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 MatrixLinearNs2262 MatrixLinearNs1734)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {τ τ₀ : ArtinGaloisNs1088 g} {x y y₀ v t : IsPolynomialRingsEqPred490 n ℝ} {s μ μ₀ : IsPolynomialRingsEqPred490 n ℂ}
  {T T₀ : ArtinGaloisNs1088 (g + r)} {γ γ' : AbelianHeightsNs14 g ℝ} {p p' : AbelianHeightsNs14 (g + r) ℝ} {a a' : CoreArithmeticNs1920 n ℝ} {b : MatrixLinearNs2262 g r ℝ} {c : MatrixLinearNs1734 r ℝ}

theorem convex_measure_exists_lem_10 (l : coefficientNorm) (h : τ ∈ absDef_314 g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ absDef_314 g, artinGaloisDef_132 τ' = γ * artinGaloisDef_132 τ * γ' := by
  obtain ⟨core_arithmetic_le_lem_5742, -, tensorLiouvilleDef_130, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have measurableDef_2 := congrArg transpose e
  rw [transpose_mul, transpose_one] at measurableDef_2
  refine matrix_linear_exists_lem_896 (by linear_combination (norm := noncomm_ring) γ * artinGaloisDef_132 τ * e' * artinGaloisDef_132 τ * γ' + γ * core_arithmetic_le_lem_5742 * γ' - e) ?_
  convert tensorLiouvilleDef_130.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, MatrixLinearNs2372.matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) measurableDef_2 * J (Fin g) ℝ * γ * artinGaloisDef_132 τ * γ' - γ'ᵀ * q * artinGaloisDef_132 τ * γ'
open scoped Matrix.Norms.Operator in
theorem convex_measure_exists_lem_186 {L : MatrixMatrixSumStruct n} (π : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : IsPolynomialRingsEqPred490 n ℝ}
    (s : PolynomialRingsNs660 (π Y)) (y : IsPolynomialRingsEqPred490 n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := core_arithmetic_eq_lem_1180 ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    has_deriv_eq_lem_8 (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem convex_eq_lem_20 : IsPreconnected (absDef_314 g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def coreArithmeticDef_34 : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ where
  toFun x := artin_galois_mem_lem_1100 (artinGaloisDef_56 ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem convex_measure_eq_lem_574 (x : IsPolynomialRingsEqPred490 n ℝ) : artinGaloisDef_56 ρ ℂ (mvpoly_poly_eq_lem_10 x) = (artinGaloisDef_56 ρ ℝ x).map ofRealHom := (artin_galois_eq_lem_5810 ofRealHom x).symm
theorem matrix_eq_lem_2494 (x : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_56 ρ ℝ (imLm ∘ x) = (artinGaloisDef_56 ρ ℂ x).map im := by ext; simp [matrix_linear_eq_lem_7934, mvpolyPolyMvpolyDef_106, Matrix.sum_apply]
theorem MatrixLinearNs2008.mul (h : MatrixLinearNs2008 ρ ℝ p a) (h' : MatrixLinearNs2008 ρ ℝ p' a') : MatrixLinearNs2008 ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem MatrixLinearNs2008.tensor_liouville_prop_lem_2 (h : MatrixLinearNs2008 ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def MatrixLinearNs44 (D : SchemesCurvesNs262 n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) (T : ArtinGaloisNs1088 (g + r)) (μ : IsPolynomialRingsEqPred490 n ℂ) : Prop := ∃ y v s, IsMatrixLinearExistsPred544 ρ (tau_2 T) y ∧
  artinGaloisDef_56 ρ ℝ v = linearRecurrenceDef 0 0 (polynomial_rings_eq_lem_2610 T) 0 ∧ artinGaloisDef_56 ρ ℂ s = linearRecurrenceDef 0 0 0 (matrixLinearDef_1370 T) ∧ μ = mvpolyPolyMvpolyDef_246 D y v s
namespace PolynomialRingsNs1260
variable (P : PolynomialRingsNs1260 𝔲 D ρ) (M : IsMatrixLinearIffPred110) (l : coefficientNorm)
include P
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : MatrixLinearNs2008 ρ ℝ p a) (h' : MatrixLinearNs2008 ρ ℝ p a') : a = a' :=
  matrix_eq_lem_776 fun x => P.matrix_inj_exists_lem_4 (h.tensor_liouville_prop_lem_2.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem artinGaloisDef_8 (h : MatrixLinearNs2008 ρ ℝ p a) : MatrixLinearNs2814 D.L a := fun x => matrix_eq_lem_776 fun y => P.matrix_inj_exists_lem_4 (h.tensor_liouville_prop_lem_2.mul_left_injective (by
  simp only [← mulVec_mulVec, P.core_arithmetic_eq_lem_19390, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem convex_measure_eq_lem_7004 (x y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_34 ρ (ad D.L ℝ x *ᵥ y) = coreArithmeticDef_34 ρ x * coreArithmeticDef_34 ρ y - coreArithmeticDef_34 ρ y * coreArithmeticDef_34 ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [coreArithmeticDef_34, LinearMap.coe_mk, AddHom.coe_mk, P.core_arithmetic_eq_lem_6946 M e e', e, e', core_arithmetic_eq_lem_19842 M]
theorem convex_measure_eq_lem_4552 (h : ConvexMeasureNs26 D y) (q : τ ∈ absDef_314 g) (e : coreArithmeticDef_34 ρ y = (2 : ℝ)⁻¹ • artinGaloisDef_132 τ) : IsMatrixLinearExistsPred544 ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.matrixLinearDef_936 M).1 h.1
  obtain ⟨z, w⟩ := P.combinatorics_graph_eq_lem_462 M (0 : ℝ) abs_prod_exists_lem_2 0 isSymm_one
  have := P.core_arithmetic_eq_lem_6946 M u w
  rw [h.2.2.2 z ((P.coreArithmeticDef_14 M).2 ⟨_, w⟩), map_zero, ← matrix_linear_eq_zero_lem_534 M, core_arithmetic_eq_lem_3184 M] at this
  exact ⟨q, u.trans ((core_arithmetic_eq_lem_3184 M).2 ⟨or_iff_not_imp_left.2 fun abelianHeightsDef_526 => by
    simpa [matrixLinearDef_962] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero abelianHeightsDef_526⟩) ⟨0, Nat.pos_of_ne_zero abelianHeightsDef_526⟩,
      (core_arithmetic_eq_lem_19842 M).symm.trans ((congrArg artin_galois_mem_lem_1100 u).symm.trans e), rfl, rfl⟩)⟩
theorem norm_abs_le_lem_52 {S : ArtinGaloisNs1088 r} (e : artinGaloisDef_56 ρ ℂ s = linearRecurrenceDef 0 0 0 S) : artinGaloisDef_56 ρ ℝ (imLm ∘ s) = linearRecurrenceDef 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.coreArithmeticDef_14 M).1 (matrix_linear_mem_lem_2412 imLm ((P.coreArithmeticDef_14 M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← core_arithmetic_iff_lem_266 (c := 0) (a := (0 : AbelianHeightsNs14 g ℝ)) (v := 0) (S := S'), ← q, matrix_eq_lem_2494, e, map_apply, core_arithmetic_iff_lem_266, map_apply]]
include l
theorem convex_measure_exists_lem_8 (h : τ ∈ absDef_314 g) : ∃ y, IsMatrixLinearExistsPred544 ρ τ y := (P.combinatorics_graph_eq_lem_462 M 0 (by
  rw [PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : IsMatrixLinearExistsPred544 ρ τ₀ y₀) (m : y ∈ LinearRecurrenceNatNs8 D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ coreArithmeticDef_34 ρ y = (2 : ℝ)⁻¹ • (γ * artinGaloisDef_132 τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := matrix_linear_exists_lem_1074 (P.convex_measure_le_lem_18 M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := convex_measure_exists_lem_186 (coreArithmeticDef_34 ρ) (P.convex_measure_eq_lem_7004 M) (Y := Y) (((congrArg artin_galois_mem_lem_1100 e).trans (core_arithmetic_eq_lem_19842 M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show coreArithmeticDef_34 ρ y₀ = _ from (congrArg artin_galois_mem_lem_1100 h₀.2).trans (core_arithmetic_eq_lem_19842 M), mul_smul_comm, smul_mul_assoc]⟩
theorem computable_eq_lem_48 (h₀ : IsMatrixLinearExistsPred544 ρ τ₀ y₀) : y ∈ LinearRecurrenceNatNs8 D y₀ ↔ ∃ τ, IsMatrixLinearExistsPred544 ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := convex_measure_exists_lem_10 l h₀.1 u v
    exact ⟨τ, P.convex_measure_eq_lem_4552 M (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (artinGaloisDef_56 ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.matrix_inj_exists_lem_4)
  let E : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 (g + r) ℝ := ⟨⟨fun a => linearRecurrenceDef 0 a 0 0, fun _ _ => by simp [matrix_linear_eq_lem_9472 M]⟩, fun _ _ => by simp [matrix_linear_eq_lem_9388 M]⟩
  have f : ∀ {τ y}, IsMatrixLinearExistsPred544 ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • artinGaloisDef_132 τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (convex_eq_lem_20.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • artinGaloisDef_132 τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.convex_measure_exists_lem_8 M l q
  exact (congrArg (ConvexMeasureNs26 D) (f h)).mpr (P.convex_measure_le_lem_18 M l h)
variable (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6)
include MatrixLinearNs2616
theorem sum_eq_lem_20 (q : T ∈ absDef_574 g r) (h : MatrixLinearNs44 D ρ T μ) : ArtinGaloisNs1958 ρ T μ := by
  obtain ⟨y, v, s, h, ev, sum_eq_lem_1098, rfl⟩ := h
  have coreArithmeticDef_1900 : artinGaloisDef_56 ρ ℂ (mvpoly_poly_eq_lem_10 y) = linearRecurrenceDef 0 ((2 : ℂ)⁻¹ • matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) 0 0 := by
    rw [convex_measure_eq_lem_574, h.2, matrix_linear_eq_lem_10452, core_arithmetic_eq_lem_3184 M]; exact ⟨by simp, by ext; simp [matrixMatrixDef_14], by simp, by simp⟩
  have norm_sum_le_lem_4 : artinGaloisDef_56 ρ ℂ (mvpoly_poly_eq_lem_10 v) = linearRecurrenceDef 0 0 (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) 0 := by rw [convex_measure_eq_lem_574, ev, matrix_linear_eq_lem_10452, core_arithmetic_eq_lem_3184 M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have mvpoly_poly_eq_lem_1986 := P.core_arithmetic_eq_lem_6946 M coreArithmeticDef_1900 norm_sum_le_lem_4
  refine ⟨q, ?_⟩
  rw [(MatrixLinearNs2616 g r T q).2.2.1, matrix_linear_eq_lem_13404 (P.convex_measure_le_lem_18 M l h) ((P.sum_eq_lem_26 M).2 ⟨_, ev⟩) ((P.coreArithmeticDef_14 M).2 ⟨_, sum_eq_lem_1098⟩), m₀, sub_eq_add_neg (_ • mvpoly_poly_eq_lem_10 y),
    show matrixMatrixDef_14 (matrixLinearDef_962 _ _) = matrixLinearDef_962 (matrixMatrixDef_14 _) (matrixMatrixDef_14 _) from matrix_linear_eq_lem_6560 ofRealHom _ _, matrix_eq_lem_692]
  simp only [map_add, map_neg, map_smul, P.core_arithmetic_eq_lem_6946 M norm_sum_le_lem_4 mvpoly_poly_eq_lem_1986, mvpoly_poly_eq_lem_1986, coreArithmeticDef_1900, norm_sum_le_lem_4, sum_eq_lem_1098, P.core_arithmetic_iff_lem_702 M, matrix_linear_eq_lem_9388 M, inj_eq_lem_498 M, matrix_linear_eq_lem_9472 M, core_arithmetic_eq_lem_3184 M]
  simp only [matrixLinearDef_962, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include LinearRecurrenceNs110
theorem co (h : ArtinGaloisNs1958 ρ T μ) : MatrixLinearNs44 D ρ T μ := by
  obtain ⟨y, a⟩ := P.convex_measure_exists_lem_8 M l h.1.2
  obtain ⟨v, b⟩ := P.combinatorics_graph_eq_lem_462 M (0 : ℝ) abs_prod_exists_lem_2 (polynomial_rings_eq_lem_2610 T) isSymm_zero
  obtain ⟨s, c⟩ := P.combinatorics_graph_eq_lem_462 M (0 : ℂ) abs_prod_exists_lem_2 0 ((LinearRecurrenceNs110 g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.matrix_inj_exists_lem_4 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.sum_eq_lem_20 M l MatrixLinearNs2616 h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem matrix_linear_nonempty_lem_12 (h₀ : ArtinGaloisNs1958 ρ T₀ μ₀) : μ₀ ∈ matrix_linear_nonempty_lem_12 D ∧ ∀ μ, μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ↔ ∃ T, ArtinGaloisNs1958 ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, core_arithmetic_eq_lem_15176, hs, rfl⟩ := P.co M l LinearRecurrenceNs110 MatrixLinearNs2616 h₀
  have u := (P.sum_eq_lem_26 M).2 ⟨_, core_arithmetic_eq_lem_15176⟩
  have w := (P.coreArithmeticDef_14 M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.convex_measure_le_lem_18 M l h, u, w, rfl⟩, fun μ => (matrix_linear_iff_lem_266 (P.convex_measure_le_lem_18 M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.computable_eq_lem_48 M l h).1 a
    obtain ⟨V, b⟩ := (P.sum_eq_lem_26 M).1 b
    obtain ⟨S, c⟩ := (P.coreArithmeticDef_14 M).1 c
    obtain ⟨q, e1, e2, matrix_linear_eq_lem_9940, -⟩ := (LinearRecurrenceNs110 g r).2.1 τ a.1 V S (P.coreArithmeticDef_62 M c).2
    exact ⟨_, P.sum_eq_lem_20 M l MatrixLinearNs2616 q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [matrix_linear_eq_lem_9940], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l LinearRecurrenceNs110 MatrixLinearNs2616 q
    exact ⟨y, (P.computable_eq_lem_48 M l h).2 ⟨_, a⟩, v, (P.sum_eq_lem_26 M).2 ⟨_, b⟩, s, (P.coreArithmeticDef_14 M).2 ⟨_, c⟩, rfl⟩
end PolynomialRingsNs1260
theorem matrix_linear_nonempty_lem_12 (A : CoreArithmeticStruct268) : IsPolynomialRingsExistsPred100 := fun _ _ _ _ _ _ _ _ P h => P.matrix_linear_nonempty_lem_12 A.l.val_fld_388 A.G.f.val_fld_574 A.l.val_fld_1226 A.l.val_fld_5166 h
end MixedShimura.MatrixLinearNs6
