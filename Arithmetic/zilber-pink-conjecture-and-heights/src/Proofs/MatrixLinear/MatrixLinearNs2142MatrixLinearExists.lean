import Proofs.MatrixLinear.SMvpolyPolyMvpoly
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixMatrix278
import Proofs.MatrixLinear.ConvexMeasureNs386CoreArithmetic62
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs2142
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L CoreArithmeticNs3622 Module
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (linearRecurrenceDef artin_galois_mem_lem_1100 toC IsTensorLiouvilleExistsPred10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_exists_lem {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem matrix_linear_eq_lem_4728 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← matrix_linear_exists_lem f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def artinGaloisDef_132 (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem matrix_eq_lem_1026 (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : IsPolynomialRingsEqPred490 n ℂ) : (artinGaloisDef_132 f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [artinGaloisDef_132, Fintype.linearCombination_apply, Matrix.sum_apply, toC, OptimalSubvarieties.ConvexMeasureNs386.polynomial_rings_eq_lem_38]
theorem matrix_linear_eq_lem_2396 (φ : ℂ →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : φ ∘ matrix_det_eq_lem_2 ℂ x = φ 1 • x := funext fun i => by
  simpa [matrix_det_eq_lem_2, mul_comm] using φ.map_smul (x i) 1
theorem matrix_linear_eq_lem_4660 (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_132 f (matrix_det_eq_lem_2 ℂ x) = mvpolyPolyMvpolyDef_106 ℂ (f x) := matrix_eq_zero_lem_182 fun φ => by
  rw [matrix_eq_lem_1026, matrix_linear_eq_lem_2396, map_smul, ← matrix_linear_eq_of_matrix_lem_24, one_smul]
theorem matrix_linear_eq_lem_7546 (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AbelianHeightsNs14 g ℂ) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (S : OptimalSubvarieties.MatrixLinearNs1734 r ℂ) :
    (linearRecurrenceDef c a v S).map φ = linearRecurrenceDef (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = mvpolyPolyMvpolyDef_106 ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, mvpolyPolyMvpolyDef_106, one_apply, apply_ite], matrix_eq_lem_1770]; rfl
  rw [linearRecurrenceDef, linearRecurrenceDef, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j <;>
    simp [OptimalSubvarieties.core_arithmetic_eq_lem_17920, one_apply, apply_ite φ]
theorem submodule_le_lem_38 {U : MatrixLinearNs1520 n} {V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ u ∈ U, matrix_det_eq_lem_2 ℂ u ∈ V) : core_arithmetic_le_lem U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem matrix_linear_mem_lem_932 {U : MatrixLinearNs1520 n} {u} (h : u ∈ U) : matrix_det_eq_lem_2 ℂ u ∈ core_arithmetic_le_lem U := Submodule.subset_span ⟨u, h, rfl⟩
theorem submodule_eq_lem_262 {x y : IsPolynomialRingsEqPred490 n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : CoreArithmeticNs1920 n ℂ) : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem tensor_liouville_eq_lem_22 {M : CoreArithmeticNs1920 n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : CoreArithmeticNs1920 n ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ) (T : ArtinGaloisNs1088 G) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ArtinGaloisNs1088 G where
  toFun x := matrixDef_792 T * artinGaloisDef_132 f x * matrixDef_106 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem polynomial_rings_iff_lem_382 (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ) (T : ArtinGaloisNs1088 G) (x : IsPolynomialRingsEqPred490 n ℚ) : ev f T (matrix_det_eq_lem_2 ℂ x) = matrixDef_792 T * toC (f x) * matrixDef_106 T :=
  congrArg (fun A : AbelianHeightsNs14 G ℂ => matrixDef_792 T * A * matrixDef_106 T) (matrix_linear_eq_lem_4660 f x)
theorem matrix_linear_eq_zero_of_det_lem_22 {T : ArtinGaloisNs1088 (g + r)} (d : (OptimalSubvarieties.matrixLinearDef_1116 T).det ≠ 0) : OptimalSubvarieties.matrixLinearDef_1292 T * OptimalSubvarieties.matrixLinearDef_1292 T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [OptimalSubvarieties.matrixLinearDef_1292, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem finrank_inj_card_eq_lem {T : ArtinGaloisNs1088 (g + r)} (d : (OptimalSubvarieties.matrixLinearDef_1116 T).det ≠ 0) {A : AbelianHeightsNs14 (g + r) ℂ} (h : OptimalSubvarieties.matrixLinearDef_1292 T * A = A * OptimalSubvarieties.matrixLinearDef_1292 T - (2 * I) • A)
    (e : matrixDef_792 T * A * matrixDef_106 T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_iff_lem_912 T _).1 ((OptimalSubvarieties.ConvexMeasureNs386.supp_iff_of_mvpoly_poly_lem_2 d _).2 rfl)
  have a : A * matrixDef_106 T = matrixDef_106 T * (A * matrixDef_106 T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * matrixDef_106 T), matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [matrixDef_106, fromRows_mul, Matrix.one_mul, ← matrixDef_106, ← e, fromRows_toRows]
  have b : OptimalSubvarieties.matrixLinearDef_1292 T * (A * matrixDef_106 T) = I • (A * matrixDef_106 T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : OptimalSubvarieties.matrixLinearDef_1292 T * (A * OptimalSubvarieties.ConvexMeasureNs386.MatrixLinearNs1586 T) = (-3 * I) • (A * OptimalSubvarieties.ConvexMeasureNs386.MatrixLinearNs1586 T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * OptimalSubvarieties.ConvexMeasureNs386.MatrixLinearNs1586 T)) (matrix_linear_eq_zero_of_det_lem_22 d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * OptimalSubvarieties.ConvexMeasureNs386.MatrixLinearNs1586 T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, OptimalSubvarieties.ConvexMeasureNs386.matrix_mem_lem_138, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : SchemesCurvesNs262 n} {μ₀ μ ν : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {P : Matrix (Fin B.CoreArithmeticNs3580.n) (Fin n) ℚ} {U : MatrixLinearNs1520 n}
theorem matrix_linear_eq_zero_lem_596 (x y : IsPolynomialRingsEqPred490 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.matrix_linear_le_of_matrix_lem_2 x).2.1, mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_1422 {k : ℕ} {x : IsPolynomialRingsEqPred490 n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := matrix_eq_lem_1636 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← matrix_linear_eq_zero_lem_596, ← matrix_linear_eq_zero_lem_596, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← matrix_linear_exists_lem_22 (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (matrix_abs_lt_lem_2 u), o _ _ (prod_eq_lem_6 u), o _ _ (log_sum_prod_exists_lem u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem matrix_eq_zero_lem_216 {x : IsPolynomialRingsEqPred490 n ℂ} (h : artinGaloisDef_132 e.ρ x = 0) (k : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0) : x = 0 := matrix_eq_zero_lem_294 fun φ => e.inj.2.1 _
  (by rw [← matrix_eq_lem_1026, h, Matrix.map_zero _ φ.map_zero]) (by rw [← matrix_linear_eq_zero_lem_1356, k]; exact funext fun _ => φ.map_zero)
theorem matrix_linear_eq_lem_1758 (x y : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_132 e.ρ (ad D.L ℂ x *ᵥ y) = artinGaloisDef_132 e.ρ x * artinGaloisDef_132 e.ρ y - artinGaloisDef_132 e.ρ y * artinGaloisDef_132 e.ρ x :=
  submodule_le_lem_38 (U := ⊤) (V := LinearMap.eqLocus (artinGaloisDef_132 e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (artinGaloisDef_132 e.ρ x) - LinearMap.mulRight ℂ (artinGaloisDef_132 e.ρ x)) ∘ₗ artinGaloisDef_132 e.ρ)) (fun u _ => matrix_eq_zero_lem_182 fun φ => by
      show (artinGaloisDef_132 e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * artinGaloisDef_132 e.ρ _ - artinGaloisDef_132 e.ρ _ * _).map φ
      rw [matrix_linear_eq_lem_4660, Matrix.map_sub _ φ.map_sub, matrix_eq_lem_1770, matrix_eq_lem_744, matrix_eq_lem_1026, matrix_eq_lem_1026, ← (e.matrix_linear_le_of_matrix_lem_2 _).2.2, ← S.submodule_mem_lem_92]
      exact congrArg _ (funext fun i => matrix_linear_eq_lem_10848 φ _ u)) (convex_measure_iff_lem_52.2 fun _ => trivial)
theorem matrix_linear_iff_lem_1090 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.IsSubmoduleAbsExistsPred58 U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.matrix_linear_le_of_matrix_lem_2 x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem abs_eq_lem_1540 {R : Type} [Field R] (x : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R (H e P) *ᵥ x = MatrixLinearNs806.card_abs_prod_le_lem B.e (mvpolyPolyMvpolyDef_106 R P *ᵥ x) (mvpolyPolyMvpolyDef_106 R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [MatrixLinearNs806.card_abs_prod_le_lem, H, mvpolyPolyMvpolyDef_106, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem supp_sum_mem_lem {R : Type} {x x' : IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n R} {y y' : IsPolynomialRingsEqPred490 B.D.n R} : MatrixLinearNs806.card_abs_prod_le_lem B.e x y = MatrixLinearNs806.card_abs_prod_le_lem B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [MatrixLinearNs806.card_abs_prod_le_lem] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [MatrixLinearNs806.card_abs_prod_le_lem] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem abs_iff_lem_96 {R : Type} [Field R] {x : IsPolynomialRingsEqPred490 n R} : mvpolyPolyMvpolyDef_106 R (H e P) *ᵥ x = 0 ↔ mvpolyPolyMvpolyDef_106 R P *ᵥ x = 0 ∧ mvpolyPolyMvpolyDef_106 R e.α *ᵥ x = 0 := by
  rw [abs_eq_lem_1540, ← supp_sum_mem_lem, show MatrixLinearNs806.card_abs_prod_le_lem B.e (0 : IsPolynomialRingsEqPred490 _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [MatrixLinearNs806.card_abs_prod_le_lem]]
theorem convex_measure_lt_lem_390 {z : B.P r} : mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred z) = I • mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ ν ↔ mvpoly_poly_eq_lem_10 (B.π (OptimalSubvarieties.tau_2 z.1)) = I • mvpolyPolyMvpolyDef_106 ℂ P *ᵥ ν ∧ mvpoly_poly_eq_lem_10 z.2 = I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, abs_eq_lem_1540, ← supp_sum_mem_lem, show mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred z) = MatrixLinearNs806.card_abs_prod_le_lem B.e (mvpoly_poly_eq_lem_10 (B.π (OptimalSubvarieties.tau_2 z.1))) (mvpoly_poly_eq_lem_10 z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [MatrixLinearNs806.card_abs_prod_le_lem, IsMatrixLinearLePred, mvpoly_poly_eq_lem_10]]
variable (a : CoreArithmeticStruct268)
include a
theorem matrix_exists_lem_12 : ∃ P : Matrix (Fin B.CoreArithmeticNs3580.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = artin_galois_mem_lem_1100 (e.ρ x) := by
  choose c h using fun i => (B.sum_prod_eq_lem_184.2.1 _).1 (matrix_linear_eq_lem_10482 a (e.matrix_linear_le_of_matrix_lem_2 (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, artin_galois_mem_lem_1100]
theorem complex_analytic_eq_of_exp_lem (m : μ ∈ IsAbsExistsPred6 D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = linearRecurrenceDef (-1) 0 v S := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), convex_measure_iff_lem_52.1 ((core_arithmetic_le_lem U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← matrix_linear_eq_zero_lem_1356, mulVec_smul, mul_smul, show I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ μ = _ from linear_recurrence_eq_lem_486.symm]
    exact funext fun i => by simp [φ, mvpoly_poly_eq_lem_10]
  · rw [← matrix_eq_lem_1026, map_smul, show (2 * I) • artinGaloisDef_132 e.ρ μ = _ from linear_recurrence_eq_lem_500.symm, (a.l.val_fld_5166 g r _ k.1).2.2.1, matrix_linear_eq_lem_7546]
    refine ⟨_, _, congrFun₂ (congrArg₂ linearRecurrenceDef ?_ (Matrix.ext fun i j => by simp [φ, OptimalSubvarieties.matrixMatrixDef_14])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ IsAbsExistsPred6 D μ₀ U) {d} (h : d ∈ U) (k : artin_galois_mem_lem_1100 (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, v₀, S₀, complexAnalyticDef_128⟩ := complex_analytic_eq_of_exp_lem e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (polynomial_rings_ne_zero_lem_164 a).1 (e.matrix_linear_le_of_matrix_lem_2 d).1
  obtain rfl : b = 0 := (matrix_linear_eq_lem_12902 a c b v S).symm.trans (q ▸ k)
  have M := (a.l.val_fld_388 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = linearRecurrenceDef 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = linearRecurrenceDef 0 0 (v + t • v) (S + t • (OptimalSubvarieties.matrixLinearDef_962 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w abelianHeightsDef_260 x u)), by simp only [mulVec_add, mulVec_smul, matrix_linear_eq_zero_lem_596, complexAnalyticDef_38, sum_eq_zero_lem_176]; simp, by
      rw [map_add, map_smul, (e.matrix_linear_le_of_matrix_lem_2 w).2.2, q, complexAnalyticDef_128, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [MatrixLinearNs2372.PolynomialRingsNs660]) (by simp [MatrixLinearNs2372.PolynomialRingsNs660]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := st (-1) _ (add_mem h (U.smul_mem c abelianHeightsDef_260)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, complexAnalyticDef_128, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := st (-2⁻¹) x x1 _ _ core_arithmetic_le_lem_5916
  refine ⟨y, core_arithmetic_le_lem_1694, h_val_hyp_172.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, core_arithmetic_le_lem_5742, mulVec_add, mulVec_smul, complexAnalyticDef_38, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.matrixLinearDef_962 v₀ 0 = 0 by simp [OptimalSubvarieties.matrixLinearDef_962], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = artin_galois_mem_lem_1100 (e.ρ x))
include p
theorem matrix_linear_eq_lem_5920 (x : IsPolynomialRingsEqPred490 n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := matrix_eq_lem_776 fun y => by
  have h := abs_eq_lem_1540 (R := ℚ) e (P := P)
  simp only [matrix_linear_eq_of_matrix_lem_182] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.card_prod_le_lem_40.1, matrix_linear_eq_zero_lem_596, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.CoreArithmeticNs3580.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.sum_prod_eq_lem_184.1 (by rw [B.sum_prod_eq_lem_184.2.2.2.1, p, p, p, (e.matrix_linear_le_of_matrix_lem_2 x).2.2]; exact matrix_linear_eq_lem_4242 a (e.matrix_linear_le_of_matrix_lem_2 x).1 (e.matrix_linear_le_of_matrix_lem_2 y).1)]
  simp [MatrixLinearNs806.matrixLinearDef_486, MatrixLinearNs806.card_abs_prod_le_lem, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem matrix_linear_eq_lem_11554 (x y : IsPolynomialRingsEqPred490 n ℂ) : mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ x) *ᵥ mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, S.submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, matrix_linear_eq_lem_5920 e a p])
omit a in
theorem submodule_mem_lem_358 : (e.IsSubmoduleAbsExistsPred58 U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (abs_eq_lem_1540 e x).trans (by rw [k, B.sum_prod_eq_lem_184.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (abs_eq_lem_1540 e x)⟩
theorem submodule_eq_lem_2 {T : ArtinGaloisNs1088 (g + r)} (k : T ∈ OptimalSubvarieties.absDef_574 g r) (h : OptimalSubvarieties.matrixLinearDef_1292 T = (2 * I) • artinGaloisDef_132 e.ρ ν) : mvpoly_poly_eq_lem_10 (B.π (OptimalSubvarieties.tau_2 T)) = I • mvpolyPolyMvpolyDef_106 ℂ P *ᵥ ν := by
  have := congrArg artin_galois_mem_lem_1100 h
  rw [(a.l.val_fld_5166 g r _ k).2.2.1, ((a.l.val_fld_388 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.sum_prod_eq_lem_184.2.2.2.2.2 (OptimalSubvarieties.tau_2 T) k.2, ← map_smul,
    show artin_galois_mem_lem_1100 (artinGaloisDef_132 e.ρ _) = artinGaloisDef_132 B.ρ (mvpolyPolyMvpolyDef_106 ℂ P *ᵥ ((2 * I) • ν)) from matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_1026, matrix_linear_eq_zero_lem_1356, p, ← matrix_eq_lem_1026]; rfl,
    show OptimalSubvarieties.matrixMatrixDef_14 _ = artinGaloisDef_132 B.ρ ((2 : ℂ) • mvpoly_poly_eq_lem_10 (B.π (OptimalSubvarieties.tau_2 T))) from Matrix.ext fun i j => by
      simp [OptimalSubvarieties.matrixMatrixDef_14, artinGaloisDef_132, Fintype.linearCombination_apply, Matrix.sum_apply, mvpoly_poly_eq_lem_10, MatrixLinearNs2372.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := matrix_eq_zero_lem_294 fun φ => B.sum_prod_eq_lem_184.1 ((matrix_eq_lem_1026 B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem matrix_linear_mem_lem_918 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : e.σ μ ∈ B.X r ∧ OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = (2 * I) • artinGaloisDef_132 e.ρ μ ∧ mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred (e.σ μ)) = I • mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ μ :=
  let ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, linear_recurrence_eq_lem_500, (convex_measure_lt_lem_390 e).2 ⟨submodule_eq_lem_2 e a p k.1 linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_486⟩⟩
theorem val_eq_lem_8 {l : B.L r} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : ConvexMeasureNs1540 l (e.σ μ) ↔ (∀ A ∈ l.1, IsTensorLiouvilleExistsPred10 A) ∧ B.E.Sub l.2 ∧
    μ ∈ core_arithmetic_le_lem (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_mem_lem_918 e a p m
  have h1 : OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [linear_recurrence_eq_lem_486, Submodule.smul_mem_iff _ (by simp)]
    exact (OptimalSubvarieties.ConvexMeasureNs386.supp_iff_lem_4 (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [matrix_eq_lem_1026]; rfl)
  have h2 : B.IsMatrixLinearLePred (e.σ μ) ∈ matrixLinearDef_666 l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.artin_galois_iff_lem_40, linear_recurrence_eq_lem_500, Submodule.smul_mem_iff _ I_ne_zero, convex_measure_iff_lem_52, matrix_linear_eq_zero_lem_1356]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, convex_measure_iff_lem_52.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (convex_measure_iff_lem_52.1 h.2.2 φ).1⟩, (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (convex_measure_iff_lem_52.1 h.2.2 φ).2⟩⟩
theorem matrix_linear_eq_lem_4178 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ IsAbsExistsPred6 D μ₀ U) : ConvexMeasureNs1540 (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ) :=
  (val_eq_lem_8 e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (matrix_linear_iff_lem_1090 e s).1 h; k ▸ (e.matrix_linear_le_of_matrix_lem_2 x).1, by
    rw [submodule_mem_lem_358 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_5920 e a p]⟩,
  convex_measure_iff_lem_52.2 fun φ => have u := convex_measure_iff_lem_52.1 m.2 φ; ⟨(matrix_linear_iff_lem_1090 e s).2 ⟨_, u, rfl⟩, (submodule_mem_lem_358 e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem artin_galois_iff_lem_156 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : core_arithmetic_le_lem (U.map A.mulVecLin) ≤ (core_arithmetic_le_lem U).map (mvpolyPolyMvpolyDef_106 ℂ A).mulVecLin :=
  submodule_le_lem_38 (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, matrix_linear_mem_lem_932 u, matrix_linear_eq_of_matrix_lem_546 A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ IsAbsExistsPred6 D μ₀ U) {z} (h : ConvexMeasureNs1540 (e.IsSubmoduleAbsExistsPred58 U) z) :
    z ∈ e.σ '' IsAbsExistsPred6 D μ₀ U := by
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := (Submodule.span_le (p := (core_arithmetic_le_lem U).map (artinGaloisDef_132 e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (matrix_linear_iff_lem_1090 e s).1 k
    exact ⟨_, matrix_linear_mem_lem_932 u, matrix_linear_eq_lem_4660 _ x⟩) ((OptimalSubvarieties.core_arithmetic_le_lem _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := artin_galois_iff_lem_156 _ (submodule_mem_lem_358 e p ▸ (core_arithmetic_le_lem _).smul_mem I⁻¹ (LT.A.artin_galois_iff_lem_40.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at core_arithmetic_le_lem_5742 y2
  replace y2 := (convex_measure_lt_lem_390 e).1 y2
  obtain ⟨k, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := submodule_le_lem_38 (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((core_arithmetic_le_lem U ⊓ LinearMap.ker (artinGaloisDef_132 e.ρ)).map (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin).comap
    (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨matrix_linear_mem_lem_932 b, (matrix_linear_eq_lem_4660 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (matrix_linear_eq_of_matrix_lem_546 _ d').trans (q ▸ (matrix_linear_eq_of_matrix_lem_546 _ d).symm)⟩)
    (convex_measure_iff_lem_52.2 fun φ => ⟨convex_measure_iff_lem_52.1 (sub_mem x1 core_arithmetic_le_lem_1694) φ, (matrix_linear_eq_zero_lem_1356 φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((submodule_eq_lem_2 e a p h.1.1 core_arithmetic_le_lem_5742).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.card_prod_le_lem_40.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ k = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ _ from linear_recurrence_eq_lem_320, mulVec_sub, sub_sub_cancel])),
    core_arithmetic_le_lem_5742.trans (congrArg _ (show _ = artinGaloisDef_132 e.ρ _ by rw [map_sub, show artinGaloisDef_132 e.ρ k = 0 from linear_recurrence_eq_lem_500, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 linear_recurrence_eq_lem_486⟩, this.2.symm⟩
variable (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
include m
theorem log_height_finrank_eq_lem (x) : (2 * I) • artinGaloisDef_132 e.ρ (ad D.L ℂ μ *ᵥ x) = OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 * artinGaloisDef_132 e.ρ x - artinGaloisDef_132 e.ρ x * OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 := by
  rw [matrix_linear_eq_lem_1758, (matrix_linear_mem_lem_918 e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem artinGaloisDef_18 (x) : ad B.E.L ℂ (mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred (e.σ μ))) *ᵥ mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ x = I • mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [matrix_linear_eq_lem_11554 e a p, (matrix_linear_mem_lem_918 e a p m).2.2, matrix_linear_eq_zero_lem_1314, smul_mulVec]
theorem top : ConvexMeasureNs1540 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ) := matrix_linear_eq_lem_4178 e a p (fun _ _ _ _ => trivial) ⟨m, convex_measure_iff_lem_52.2 fun _ => trivial⟩
theorem matrix_det_sum_eq_lem : (OptimalSubvarieties.matrixLinearDef_1116 (e.σ μ).1).det ≠ 0 := (a.l.val_fld_5166 g r _ (matrix_linear_mem_lem_918 e a p m).1.1).1
theorem witt_subspace_eq_lem_336 (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := tensor_liouville_eq_lem_22.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (matrix_eq_zero_lem_216 e ?_ ((abs_iff_lem_96 e (P := P)).1 ?_).2)
  · have := matrix_linear_eq_zero_of_det_lem_22 (matrix_det_sum_eq_lem e a p m)
    rw [(matrix_linear_mem_lem_918 e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, matrix_linear_eq_lem_1758, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ x) (matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, artinGaloisDef_18 e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, submodule_eq_lem_262 this, sub_self])
theorem core_arithmetic_exists_lem_182 (x) : B.E.pm (B.IsMatrixLinearLePred (e.σ μ)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ x = mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, artinGaloisDef_18 e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem matrix_linear_ne_zero_lem_334 (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := matrix_det_sum_eq_lem e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, log_height_finrank_eq_lem e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_eq_of_det_lem_50 d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (OptimalSubvarieties.matrixLinearDef_1292 _), ((OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_iff_lem_912 _ _).1 ((OptimalSubvarieties.ConvexMeasureNs386.supp_iff_of_mvpoly_poly_lem_2 d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem abelian_heights_eq_lem_14 : B.E.slice (e.IsSubmoduleAbsExistsPred58 ⊤).2 (B.IsMatrixLinearLePred (e.σ μ)) = (E (ad D.L ℂ μ)).map (mvpolyPolyMvpolyDef_106 ℂ (H e P)).mulVecLin := by
  rw [submodule_mem_lem_358 e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := artin_galois_iff_lem_156 _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, witt_subspace_eq_lem_336 e a p m x, (core_arithmetic_exists_lem_182 e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, matrix_linear_eq_lem_9066 (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨convex_measure_iff_lem_52.2 fun φ => ⟨_, trivial, (matrix_linear_eq_zero_lem_1356 φ _ x).symm⟩, _, (core_arithmetic_exists_lem_182 e a p m x).trans (congrArg (mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, tensor_liouville_eq_lem_22.1 h, mulVec_neg]; module
theorem e2 : OptimalSubvarieties.finrankDef_12 ((e.IsSubmoduleAbsExistsPred58 ⊤).1 ⊓ polynomial_rings_eq_lem_2 g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (mvpolyPolyMvpolyDef_106 ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : MatrixLinearNs1520 n), ∀ y ∈ (⊤ : MatrixLinearNs1520 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : MatrixLinearNs1520 n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    submodule_le_lem_38 (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (convex_measure_iff_lem_52.2 fun φ => (matrix_linear_eq_zero_lem_1356 φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (matrix_linear_iff_lem_1090 e s).1 u
    have v := ((submodule_iff_lem_34 a).1 v).2
    obtain ⟨y, -, core_arithmetic_le_lem_1694, y2⟩ := split e a s ⟨m, convex_measure_iff_lem_52.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (abs_iff_lem_96 e (R := ℚ)).2 ⟨B.sum_prod_eq_lem_184.1 (by rw [matrix_linear_eq_of_matrix_lem_182, p, map_sub, core_arithmetic_le_lem_1694, sub_zero, v, map_zero]), by
      rw [matrix_linear_eq_of_matrix_lem_182, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨witt_subspace_eq_lem_336 e a p m (matrix_det_eq_lem_2 ℂ (x - y)), (core_arithmetic_exists_lem_182 e a p m _).symm.trans (by rw [matrix_linear_eq_of_matrix_lem_546, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, matrix_linear_ne_zero_lem_334 e a p m, matrix_linear_ne_zero_lem_334 e a p m, polynomial_rings_iff_lem_382, map_sub, core_arithmetic_le_lem_1694, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(matrix_linear_iff_lem_1090 e s).2 ⟨u, trivial, rfl⟩, (submodule_iff_lem_34 a).2 ⟨(e.matrix_linear_le_of_matrix_lem_2 u).1, by
      rw [← p, show P *ᵥ u = 0 from ((abs_iff_lem_96 e (R := ℚ)).1 t).1, map_zero]⟩⟩, (polynomial_rings_iff_lem_382 _ _ u).symm⟩
  · rw [show mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : finrankDef_12 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.IsSubmoduleAbsExistsPred58 ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.IsSubmoduleAbsExistsPred58 ⊤).1, artin_galois_mem_lem_1100 A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [submodule_mem_lem_358 e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (matrix_linear_iff_lem_1090 e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from abs_eq_lem_1540 (R := ℚ) e x]; simp [MatrixLinearNs806.card_abs_prod_le_lem, matrix_linear_eq_of_matrix_lem_182]))⟩
  have v := matrix_linear_eq_lem_4728 (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (mvpolyPolyMvpolyDef_106 ℂ (H e P)).mulVecLin) fun x h z => matrix_eq_zero_lem_216 e (finrank_inj_card_eq_lem (matrix_det_sum_eq_lem e a p m) (by
    have := log_height_finrank_eq_lem e a p m x
    rw [tensor_liouville_eq_lem_22.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((abs_iff_lem_96 e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [finrankDef_12, inf_eq_left.2 u, ← (core_arithmetic_le_lem_6338 _ _ _ (abelian_heights_eq_lem_404 (top e a p m).2)).2.2.2.2.2.2.1, abelian_heights_eq_lem_14 e a p m, ← polynomial_rings_eq_lem_2, e2 e a p m, v, add_comm, matrix_linear_exists_lem]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem norm_exists_of_val_lem (x : CoreArithmeticStruct38) (l1 : IsFinrankIffPred4) : MatrixLinearNs1186 := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := matrix_exists_lem_12 e a
  have M := a.l.val_fld_388 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => matrix_linear_eq_zero_lem_1422 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.core_arithmetic_le_lem_6338, ?_, fun U s μ h => ⟨matrix_linear_eq_lem_4178 e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (matrix_linear_eq_lem_4178 e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ matrix_linear_eq_lem_4178 e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : linearRecurrenceDef 0 0 0 0 = (0 : AbelianHeightsNs14 (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : OptimalSubvarieties.MatrixLinearNs1734 r ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ :=
      { toFun := linearRecurrenceDef 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← matrix_linear_eq_lem_4728 f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← matrix_linear_eq_lem_4728 e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.IsMatrixSumEqPred2.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.IsMatrixSumEqPred2.2 A).1 u
    exact (matrix_linear_iff_lem_1090 e s).2 ⟨y, k b, rfl⟩
  have t := (val_eq_lem_8 e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.matrix_linear_le_of_matrix_lem_2 y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, matrix_linear_eq_lem_5920 e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((val_eq_lem_8 e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.IsMatrixSumEqPred2.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((abs_iff_lem_96 e (R := ℚ)).2 ⟨B.sum_prod_eq_lem_184.1 (by rw [matrix_linear_eq_of_matrix_lem_182, p, q, matrix_linear_eq_lem_12902 a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end MixedShimura.MatrixLinearNs2142
