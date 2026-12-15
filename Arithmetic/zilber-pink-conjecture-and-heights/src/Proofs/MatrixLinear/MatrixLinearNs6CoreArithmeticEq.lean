import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix Complex PureShimura
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 matrixDef_792 matrixDef_106 PolynomialRingsNs660)
section
variable {n G N : ℕ} {L : MatrixMatrixSumStruct n} {φ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ} {T T' : ArtinGaloisNs1088 G} {μ : IsPolynomialRingsEqPred490 n ℂ}

theorem core_arithmetic_eq_lem_24842 {a b : Type} [Fintype a] [DecidableEq a] {A B : Matrix a b ℂ} (h : ∀ x, x ᵥ* A = x ᵥ* B) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem det_mem_lem (ψ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 N ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : x ᵥ* (of fun i => ψ (Pi.single i 1)) = ψ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext j; simp [vecMul, dotProduct]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
omit [Fintype a] [DecidableEq a] in
theorem core_arithmetic_eq_of_matrix_lem_842 {A : E → Matrix a b ℂ} {B : E → Matrix b c ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (h' : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem det_eq_of_matrix_lem_250 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) : AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matrix_linear_eq_of_matrix_det_lem_94 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) (o : (A x).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((det_eq_of_matrix_lem_250 h).inv o).mul (det_eq_of_matrix_lem_250 fun k l => ?_)
  by_cases e : k = j
  · simp only [updateRow_apply, ite_eq_left e]; exact analyticAt_const
  · simp only [updateRow_apply, ite_eq_right e]; exact h k l
omit [DecidableEq a] in
theorem complex_analytic_eq_lem_682 {F : a → b → ℂ} (i j) : AnalyticAt ℂ (fun z : a → b → ℂ => z i j) F :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : a => b → ℂ) i)).analyticAt F
end
theorem mvpoly_poly_cont_eq_lem_6 (X : AbelianHeightsNs14 G ℂ) (T : Fin G → Fin G → ℂ) (a b) :
    AnalyticAt ℂ (fun T : Fin G → Fin G → ℂ => (matrixDef_792 (of T) * X * matrixDef_106 (of T)) a b) T := by
  refine core_arithmetic_eq_of_matrix_lem_842 (A := fun T => matrixDef_792 (of T) * X) (B := fun T => matrixDef_106 (of T))
    (core_arithmetic_eq_of_matrix_lem_842 (A := fun T => matrixDef_792 (of T)) (B := fun _ => X) ?_ fun _ _ => analyticAt_const) ?_ a b
  · rintro a (b | b)
    · simp only [matrixDef_792, fromCols_apply_inl]; exact analyticAt_const
    · simp only [matrixDef_792, fromCols_apply_inr]; exact (complex_analytic_eq_lem_682 a b).neg
  · rintro (a | a) b
    · simp only [matrixDef_106, fromRows_apply_inl, of_apply]; exact complex_analytic_eq_lem_682 a b
    · simp only [matrixDef_106, fromRows_apply_inr]; exact analyticAt_const

theorem matrix_linear_eq_lem_11714 (h : T.IsSymm) : (matrixDef_106 T)ᵀ * J (Fin G) ℂ = matrixDef_792 T := by
  rw [matrixDef_106, matrixDef_792, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem matrix_eq_zero_lem_172 (T : ArtinGaloisNs1088 G) : matrixDef_792 T * matrixDef_106 T = 0 := by rw [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]; simp
theorem matrix_eq_zero_lem_46 {b : Type} {Z : Matrix (artinGaloisDef_1040 G) b ℂ} (h : matrixDef_792 T * Z = 0) : Z = matrixDef_106 T * Z.toRows₂ := by
  rw [← fromRows_toRows Z, matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [matrixDef_106, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem matrix_eq_lem_2172 {b : Type} {Z : Matrix b (artinGaloisDef_1040 G) ℂ} (h : Z * matrixDef_106 T = 0) : Z = Z.toCols₁ * matrixDef_792 T := by
  rw [← fromCols_toCols Z, matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [matrixDef_792, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h, fromCols_toCols]
theorem matrix_linear_eq_lem_338 (T : ArtinGaloisNs1088 G) : fromCols (0 : ArtinGaloisNs1088 G) (1 : ArtinGaloisNs1088 G) * matrixDef_106 T = 1 := by rw [matrixDef_106, fromCols_mul_fromRows]; simp
theorem matrix_linear_eq_lem_6746 {X : AbelianHeightsNs14 G ℂ} (h : PolynomialRingsNs660 X) : Xᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * X) := eq_neg_of_add_eq_zero_left h

def ev (φ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ) (T : ArtinGaloisNs1088 G) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ArtinGaloisNs1088 G where
  toFun x := matrixDef_792 T * φ x * matrixDef_106 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem mvpoly_poly_eq_lem_994 (x : IsPolynomialRingsEqPred490 n ℂ) : ev φ T x = matrixDef_792 T * φ x * matrixDef_106 T := rfl
theorem matrix_linear_eq_lem_4518 {x : IsPolynomialRingsEqPred490 n ℂ} {a b d : ArtinGaloisNs1088 G} (h : φ x = fromBlocks a b 0 d) : ev φ T x = a * T + (b - T * d) := by
  rw [mvpoly_poly_eq_lem_994, h, matrixDef_792, matrixDef_106, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
structure CoreArithmeticNs3162 (L : MatrixMatrixSumStruct n) (φ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ) : Prop where
  inj : Function.Injective φ
  sp : ∀ x, PolynomialRingsNs660 (φ x)
  matrix_linear_le_of_matrix_lem_2 : ∀ x y, φ (ad L ℂ x *ᵥ y) = φ x * φ y - φ y * φ x
  tr : ∀ S : ArtinGaloisNs1088 G, S.IsSymm → ∃ x, φ x = fromBlocks 0 S 0 0
  h : ∃ x, φ x = fromBlocks 1 0 0 (-1)
def ArtinGaloisNs636 (φ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ) (T : ArtinGaloisNs1088 G) (μ : IsPolynomialRingsEqPred490 n ℂ) : Prop := T.IsSymm ∧ φ μ * matrixDef_106 T = (2 : ℂ)⁻¹ • matrixDef_106 T
namespace CoreArithmeticNs3162
variable (R : CoreArithmeticNs3162 L φ)
include R
theorem sym (h : T.IsSymm) (x : IsPolynomialRingsEqPred490 n ℂ) : (ev φ T x).IsSymm := by
  rw [IsSymm, mvpoly_poly_eq_lem_994, ← matrix_linear_eq_lem_11714 h, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc (φ x)ᵀ, matrix_linear_eq_lem_6746 (R.sp x), Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]
variable (h : ArtinGaloisNs636 φ T μ)
include h
theorem artin_galois_eq_lem_6632 : matrixDef_792 T * φ μ = -((2 : ℂ)⁻¹ • matrixDef_792 T) := by
  rw [← matrix_linear_eq_lem_11714 h.1, Matrix.mul_assoc, ← neg_neg (J _ _ * φ μ), ← matrix_linear_eq_lem_6746 (R.sp μ), Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    h.2, transpose_smul, Matrix.smul_mul]
theorem matrix_eq_zero_lem_20 (x : IsPolynomialRingsEqPred490 n ℂ) : ev φ T (ad L ℂ μ *ᵥ x) = -ev φ T x := by
  rw [mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_994, R.matrix_linear_le_of_matrix_lem_2, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, R.artin_galois_eq_lem_6632 h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (φ μ),
    h.2, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module
theorem card_eq_lem_12 {x : IsPolynomialRingsEqPred490 n ℂ} (e : ev φ T x = 0) : ad L ℂ μ *ᵥ ad L ℂ μ *ᵥ x = ad L ℂ μ *ᵥ x := by
  have a := matrix_eq_zero_lem_46 (T := T) (Z := 1 + (φ μ + φ μ)) (by
    rw [Matrix.mul_add, Matrix.mul_add, R.artin_galois_eq_lem_6632 h, Matrix.mul_one]; module)
  have b := matrix_eq_lem_2172 (T := T) (Z := 1 - (φ μ + φ μ)) (by
    rw [Matrix.sub_mul, Matrix.add_mul, h.2, Matrix.one_mul]; module)
  have c : ∀ X : AbelianHeightsNs14 G ℂ, matrixDef_792 T * X * matrixDef_106 T = 0 → (1 - (φ μ + φ μ)) * X * (1 + (φ μ + φ μ)) = 0 := fun X e => by
    rw [a, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixDef_792 T), Matrix.mul_assoc _ _ (matrixDef_106 T), e, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := c 1 (by rw [Matrix.mul_one, matrix_eq_zero_lem_172])
  have c2 := c _ e
  refine R.inj (smul_right_injective _ (by norm_num : (2 + 2 : ℂ) ≠ 0) ?_)
  simp only [R.matrix_linear_le_of_matrix_lem_2, add_smul, two_smul]
  linear_combination (norm := noncomm_ring) 2 * c2 - c1 * φ x - φ x * c1
theorem mvpoly_poly_le_lem : LinearMap.ker (ev φ T) = LinearMap.range (ad L ℂ μ + 1).mulVecLin := by
  refine le_antisymm (fun x e => ?_) ?_
  · refine ⟨x - (2 : ℂ)⁻¹ • ad L ℂ μ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, R.card_eq_lem_12 h e]; module
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, map_add, R.matrix_eq_zero_lem_20 h, neg_add_cancel]
theorem IsMatrixLinearLePred72 (S : ArtinGaloisNs1088 G) : S ∈ LinearMap.range (ev φ T) ↔ S.IsSymm :=
  ⟨by rintro ⟨x, rfl⟩; exact R.sym h.1 x, fun s => (R.tr S s).imp fun x e => by simp [matrix_linear_eq_lem_4518 e]⟩
theorem schemes_curves_eq_lem_4022 (e : N = n - (ad L ℂ μ + 1).rank) : ∃ (l : ArtinGaloisNs1088 G →ₗ[ℂ] IsPolynomialRingsEqPred490 N ℂ) (l' : IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ArtinGaloisNs1088 G),
    (∀ w, l (l' w) = w ∧ (l' w).IsSymm) ∧ ∀ S : ArtinGaloisNs1088 G, S.IsSymm → l' (l S) = S := by
  have k := (ev φ T).finrank_range_add_finrank_ker
  rw [R.mvpoly_poly_le_lem h, Module.finrank_fin_fun] at k
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (ev φ T)) (n := N) ((Nat.eq_sub_of_add_eq k).trans e.symm)
  obtain ⟨l, q⟩ := ((LinearMap.range (ev φ T)).subtype ∘ₗ b.equivFun.symm.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  refine ⟨l, _, fun w => ⟨LinearMap.congr_fun q w, (R.IsMatrixLinearLePred72 h _).1 (b.equivFun.symm w).2⟩, fun S s => ?_⟩
  obtain ⟨w, e⟩ := b.equivFun.symm.surjective ⟨S, (R.IsMatrixLinearLePred72 h S).2 s⟩
  obtain rfl : (b.equivFun.symm w).1 = S := congrArg Subtype.val e
  exact congrArg (fun z => (b.equivFun.symm z).1) (LinearMap.congr_fun q w)
omit h
theorem matrixLinearDef_1116 {l : ArtinGaloisNs1088 G →ₗ[ℂ] IsPolynomialRingsEqPred490 N ℂ} {l' : IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ArtinGaloisNs1088 G} (q : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (q' : ∀ S : ArtinGaloisNs1088 G, S.IsSymm → l' (l S) = S) :
    ∃ (B : ArtinGaloisNs1088 G → Fin n → Fin N → ℂ) (t : (Fin n → Fin N → ℂ) → Fin G → Fin G → ℂ),
      Differentiable ℂ (fun T : Fin G → Fin G → ℂ => B (of T)) ∧ (∀ F, (of (t F)).IsSymm) ∧ ∀ T μ, ArtinGaloisNs636 φ T μ →
        ((ad L ℂ μ)ᵀ * of (B T) = -of (B T) ∧ (of (B T)).rank = N) ∧
        (∀ F, (ad L ℂ μ)ᵀ * of F = -of F → (of F).rank = N → of (t F) = T ∧ AnalyticAt ℂ t F) ∧
        ∀ (p : AbelianHeightsNs14 G ℂ) (a : CoreArithmeticNs1920 n ℂ) T', pᵀ * J (Fin G) ℂ * p = J (Fin G) ℂ → (∀ x, φ (a *ᵥ x) * p = p * φ x) → ArtinGaloisNs636 φ T' (a *ᵥ μ) →
          ∃ d : ArtinGaloisNs1088 G, p * matrixDef_106 T = matrixDef_106 T' * d ∧ d.det ≠ 0 ∧
            aᵀ * of (B T') * (of fun i => l (dᵀ * l' (Pi.single i 1) * d)) = of (B T) := by
  choose A eA using fun j : Fin N => R.tr _ (q (Pi.single j 1)).2
  obtain ⟨η, eη⟩ := R.h
  have vA : ∀ T w, ev φ T (w ᵥ* of A) = l' w := fun T w => LinearMap.congr_fun
    ((Pi.basisFun ℂ (Fin N)).ext (f₁ := ev φ T ∘ₗ (of A).vecMulLinear) (f₂ := l') fun j => by
      have : (of A).row j = A j := rfl
      simp [this, matrix_linear_eq_lem_4518 (eA j)]) w
  have core_arithmetic_le_lem_4344 : ∀ T x, x ᵥ* (of fun i => l (ev φ T (Pi.single i 1))) = l (ev φ T x) := fun T x => det_mem_lem (l ∘ₗ ev φ T) x
  refine ⟨fun T i => l (ev φ T (Pi.single i 1)), fun F => l' (((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)),
    differentiable_pi.2 fun i T => ?_, fun F => (q _).2, fun T μ h => ⟨⟨core_arithmetic_eq_lem_24842 fun x => ?_, ?_⟩, fun F e k => ?_, fun p a T' s c h' => ?_⟩⟩
  · exact (((LinearMap.toContinuousLinearMap (l ∘ₗ (ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp
      (f := fun T : Fin G → Fin G → ℂ => fun a b => (matrixDef_792 (of T) * φ (Pi.single i 1) * matrixDef_106 (of T)) a b)
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => mvpoly_poly_cont_eq_lem_6 _ T a b)).differentiableAt
  · rw [← vecMul_vecMul, vecMul_transpose, vecMul_neg, core_arithmetic_le_lem_4344, core_arithmetic_le_lem_4344, R.matrix_eq_zero_lem_20 h, map_neg]
  · refine le_antisymm (rank_le_width _) ?_
    have : of A * (of fun i => l (ev φ T (Pi.single i 1))) = 1 := core_arithmetic_eq_lem_24842 fun w => by
      rw [← vecMul_vecMul, core_arithmetic_le_lem_4344, vA, vecMul_one, (q w).1]
    have k := rank_mul_le_right (of A) (of fun i => l (ev φ T (Pi.single i 1)))
    rwa [this, rank_one, Fintype.card_fin] at k
  · have f : of F = (of fun i => l (ev φ T (Pi.single i 1))) * (of A * of F) := core_arithmetic_eq_lem_24842 fun x => by
      obtain ⟨z, u⟩ := (R.mvpoly_poly_le_lem h).le (show ev φ T (x - l (ev φ T x) ᵥ* of A) = 0 by
        rw [map_sub, vA, q' _ (R.sym h.1 x), sub_self])
      rw [← vecMul_vecMul, ← vecMul_vecMul, core_arithmetic_le_lem_4344, ← sub_eq_zero, ← sub_vecMul, ← u, mulVecLin_apply, ← vecMul_transpose,
        vecMul_vecMul, transpose_add, Matrix.add_mul, e, transpose_one, Matrix.one_mul, neg_add_cancel, vecMul_zero]
    have o : (of A * of F).det ≠ 0 := fun o => by
      obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 o
      have u := (of F).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, ← Matrix.rank, k, add_eq_left, Submodule.finrank_eq_zero] at u
      exact v0 ((LinearMap.ker_eq_bot'.1 u) v (by rw [mulVecLin_apply, f, ← mulVec_mulVec, v1, mulVec_zero]))
    refine ⟨?_, ((LinearMap.toContinuousLinearMap ((ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ l')).analyticAt _).comp
      (f := fun F : Fin n → Fin N → ℂ => ((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)) (analyticAt_pi_iff.2 fun j =>
        Finset.analyticAt_fun_sum (f := fun i (F : Fin n → Fin N → ℂ) => ((2 : ℂ)⁻¹ • η) i * (of F * (of A * of F)⁻¹) i j) Finset.univ fun i _ =>
          analyticAt_const.mul (core_arithmetic_eq_of_matrix_lem_842 (A := fun F => of F) complex_analytic_eq_lem_682
          (matrix_linear_eq_of_matrix_det_lem_94 (A := fun F => of A * of F) (core_arithmetic_eq_of_matrix_lem_842 (B := fun F => of F) (fun _ _ => analyticAt_const) complex_analytic_eq_lem_682) o) i j))⟩
    show l' (_ ᵥ* (of F * _)) = T
    nth_rw 1 [f]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit o), Matrix.mul_one, core_arithmetic_le_lem_4344, q' _ (R.sym h.1 _), map_smul, matrix_linear_eq_lem_4518 eη,
      one_mul, mul_neg, mul_one]
    module
  · have z : matrixDef_792 T' * (p * matrixDef_106 T) = 0 := by
      have u : matrixDef_792 T' * (φ (a *ᵥ μ) * p) * matrixDef_106 T = matrixDef_792 T' * (p * φ μ) * matrixDef_106 T := by rw [c]
      rw [← Matrix.mul_assoc, R.artin_galois_eq_lem_6632 h', Matrix.mul_assoc (matrixDef_792 T'), Matrix.mul_assoc p, h.2, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, neg_eq_iff_add_eq_zero, ← add_smul] at u
      exact (smul_eq_zero_iff_right (by norm_num)).1 u
    obtain ⟨d, e⟩ : ∃ d, p * matrixDef_106 T = matrixDef_106 T' * d := ⟨_, matrix_eq_zero_lem_46 z⟩
    refine ⟨d, e, (isUnit_det_of_left_inverse
      (B := fromCols (0 : ArtinGaloisNs1088 G) (1 : ArtinGaloisNs1088 G) * (-J (Fin G) ℂ * (pᵀ * J (Fin G) ℂ)) * matrixDef_106 T') ?_).ne_zero, core_arithmetic_eq_lem_24842 fun x => ?_⟩
    · rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ p, Matrix.mul_assoc _ _ p, s, neg_mul, J_squared, neg_neg,
        Matrix.mul_one, matrix_linear_eq_lem_338]
    · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, core_arithmetic_le_lem_4344, core_arithmetic_le_lem_4344]
      refine (det_mem_lem (l ∘ₗ LinearMap.mulLeftRight ℂ (dᵀ, d) ∘ₗ l') _).trans (congrArg l ?_)
      show dᵀ * l' _ * d = _
      rw [q' _ (R.sym h'.1 _), mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_994, ← matrix_linear_eq_lem_11714 h.1, ← matrix_linear_eq_lem_11714 h'.1]
      calc _ = (matrixDef_106 T' * d)ᵀ * J (Fin G) ℂ * φ (a *ᵥ x) * (matrixDef_106 T' * d) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (matrixDef_106 T)ᵀ * (pᵀ * J (Fin G) ℂ * (φ (a *ᵥ x) * p)) * matrixDef_106 T := by simp only [← e, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [c, ← Matrix.mul_assoc _ p, s, ← Matrix.mul_assoc]
end CoreArithmeticNs3162

section
open OptimalSubvarieties (tau_2 low IsMatrixCoeffMatrixEqZeroPred linearRecurrenceDef)
variable {g r : ℕ}
theorem matrix_sum_eq_lem_10 {S : ArtinGaloisNs1088 r} (h : S.IsSymm) : ∑ i, ∑ j, (S i j / 2) • (single i j 1 + single j i 1 : ArtinGaloisNs1088 r) = S := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, ite_and, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [h.apply a b]; ring
theorem matrix_linear_eq_lem_10436 (S : ArtinGaloisNs1088 r) : linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) S = fromBlocks 0 (IsMatrixCoeffMatrixEqZeroPred g S) 0 0 := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective b
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, OptimalSubvarieties.matrix_linear_eq_lem_9940, IsMatrixCoeffMatrixEqZeroPred]
theorem matrix_linear_eq_lem_13770 {p : AbelianHeightsNs14 G ℂ} {d : ArtinGaloisNs1088 G} (e : p * matrixDef_106 T = matrixDef_106 T' * d) : d = p.toBlocks₂₁ * T + p.toBlocks₂₂ := by
  have := congrArg toRows₂ e
  rw [← fromBlocks_toBlocks p, matrixDef_106, matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul] at this
  simpa using this.symm
theorem det_eq_lem_232 {γ : AbelianHeightsNs14 G ℤ} (h : (MatrixLinearNs2372.den γ T).det ≠ 0) : γ.map (Int.cast : ℤ → ℂ) * matrixDef_106 T = matrixDef_106 (MatrixLinearNs2372.arithmeticAction γ T) * MatrixLinearNs2372.den γ T := by
  rw [matrixDef_106, matrixDef_106, fromRows_mul, MatrixLinearNs2372.arithmeticAction, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), MatrixLinearNs2372.den]
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), fromBlocks_mul_fromRows]
  simp
def primeDef (T : ArtinGaloisNs1088 (g + r)) : ℝ := ((tau_2 T).map im).det
theorem matrix_linear_eq_lem_11570 (h : T.IsSymm) : (matrixDef_106 T)ᴴ * J (Fin G) ℂ * matrixDef_106 T = (2 * I) • (T.map im).map ofReal := by
  rw [matrixDef_106, conjTranspose_fromRows_eq_fromCols_conjTranspose, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext a b
  simp [conjTranspose_apply, h.apply a b, Complex.ext_iff]
  ring
theorem det_norm_eq_lem_16 {T T' d : ArtinGaloisNs1088 (g + r)} {p : AbelianHeightsNs14 (g + r) ℂ} (h : T.IsSymm) (h' : T'.IsSymm) (c : pᴴ = pᵀ)
    (s : pᵀ * J _ ℂ * p = J _ ℂ) (l : ∀ j, p *ᵥ low ℂ g j = low ℂ g j) (e : p * matrixDef_106 T = matrixDef_106 T' * d) : primeDef T = ‖d.det‖ ^ 2 * primeDef T' := by
  have a : (T.map im).map ofReal = dᴴ * (T'.map im).map ofReal * d :=
    smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      show (2 * I) • _ = (2 * I) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, ← matrix_linear_eq_lem_11570 h, ← matrix_linear_eq_lem_11570 h']
      calc _ = (p * matrixDef_106 T)ᴴ * J (Fin (g + r)) ℂ * (p * matrixDef_106 T) := by
            conv_lhs => rw [← s]
            simp only [conjTranspose_mul, c, Matrix.mul_assoc]
        _ = _ := by simp only [e, conjTranspose_mul, Matrix.mul_assoc])
  have u : ∀ (T : ArtinGaloisNs1088 (g + r)) j, low ℂ g j ᵥ* J (Fin (g + r)) ℂ ᵥ* matrixDef_106 T = -Pi.single (Fin.natAdd g j) 1 := fun T j => by
    rw [vecMul_vecMul, J, matrixDef_106, fromBlocks_mul_fromRows]
    ext b; simp [low, one_apply, Pi.single_apply, eq_comm]
  have v : ∀ j b, d (Fin.natAdd g j) b = (Pi.single (Fin.natAdd g j) 1 : Fin (g + r) → ℂ) b := fun j b => by
    have := u T j
    rw [← s, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, l, vecMul_vecMul _ p, e, ← vecMul_vecMul, u,
      neg_vecMul, neg_inj] at this
    simpa using congrFun this b
  have w : d.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (tau_2 d) (OptimalSubvarieties.submoduleDef_176 d) 0 1 := by
    ext (a | a) (b | b)
    exacts [rfl, rfl, (v a _).trans (by simp [Pi.single_apply, Fin.ext_iff]; omega),
      (v a _).trans (by simp [Pi.single_apply, one_apply, eq_comm])]
  have x : d.det = (tau_2 d).det := by rw [← det_submatrix_equiv_self finSumFinEquiv, w, det_fromBlocks_zero₂₁, det_one, mul_one]
  have y := congrArg (fun A : ArtinGaloisNs1088 (g + r) => (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det) a
  simp only [← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, w] at y
  rw [← fromBlocks_toBlocks (((T'.map im).map ofReal).submatrix _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at y
  simp only [toBlocks_fromBlocks₁₁, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, det_mul, det_conjTranspose] at y
  have k : ∀ T : ArtinGaloisNs1088 (g + r), (((T.map im).map ofReal).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det = (primeDef T : ℂ) :=
    fun T => (ofRealHom.map_det ((tau_2 T).map im)).symm
  rw [k, k, ← x, mul_right_comm, star_def, conj_mul'] at y
  exact_mod_cast y
theorem det_le_lem_20 {c : ℝ} (c0 : 0 < c) {τ : ArtinGaloisNs1088 g} (h : MatrixLinearNs2372.CombinatoricsGraphNs10 c τ) : (c ^ 2) ^ g ≤ (τ.map im).det := by
  have H := h.1.2.isHermitian
  rw [H.det_eq_prod_eigenvalues, ← Fin.prod_const]
  gcongr with i
  have a := h.2.2.2.1 (H.eigenvectorBasis i)
  have b : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
    rw [H.eigenvectorBasis.orthonormal.1 i] at this
    simpa [dotProduct, pow_two] using this.symm
  rw [H.mulVec_eigenvectorBasis, dotProduct_smul, b, smul_eq_mul, mul_one] at a
  refine le_trans ?_ a
  rw [pow_two, ← mul_one (c * c), ← b, mul_assoc, dotProduct, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) c0.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.2.1 j) (mul_self_nonneg _)
end

end

open MatrixLinearNs2372 (IsMultiplicativeSpectrumPoint combinatoricsGraphDef_32)
open OptimalSubvarieties (absDef_574 matrixLinearDef_1370 tau_2 low linearRecurrenceDef IsMatrixCoeffMatrixEqZeroPred IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 IsMatrixLinearIffPred6)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {T : ArtinGaloisNs1088 (g + r)} {μ : IsPolynomialRingsEqPred490 n ℂ}
  {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem matrix_eq_lem_1558 (f : K →+* K') (x : IsPolynomialRingsEqPred490 n K) : artinGaloisDef_56 ρ K' (f ∘ x) = f.mapMatrix (artinGaloisDef_56 ρ K x) := by
  ext a b; simp [artinGaloisDef_56, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrix_eq_lem_1682 (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K x) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [artinGaloisDef_56, matrix_det_eq_lem_2, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem MatrixLinearNs2008.map (f : K →+* K') {p : AbelianHeightsNs14 (g + r) K} {a : CoreArithmeticNs1920 n K} (h : MatrixLinearNs2008 ρ K p a) : MatrixLinearNs2008 ρ K' (p.map f) (a.map f) := by
  have l : ∀ {ι : Type} [DecidableEq ι] (i : ι), (Pi.single i 1 : ι → K') = f ∘ Pi.single i 1 := fun i => funext fun k => by
    simp [Pi.single_apply, apply_ite f]
  refine ⟨SymplecticGroup.mem_iff'.2 ?_, fun j => funext fun k => ?_, fun x => ?_⟩
  · rw [← Matrix.map_J _ f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 h.1]
  · rw [low, l, ← RingHom.map_mulVec]
    exact congrArg f (congrFun (h.2.1 j) k)
  · refine LinearMap.congr_fun ((Pi.basisFun K' (Fin n)).ext
      (f₁ := LinearMap.mulRight K' (p.map f) ∘ₗ artinGaloisDef_56 ρ K' ∘ₗ (a.map f).mulVecLin) (f₂ := LinearMap.mulLeft K' (p.map f) ∘ₗ artinGaloisDef_56 ρ K')
      fun i => ?_) x
    show artinGaloisDef_56 ρ K' (a.map f *ᵥ _) * f.mapMatrix p = f.mapMatrix p * artinGaloisDef_56 ρ K' _
    rw [Pi.basisFun_apply, l, show a.map f *ᵥ (f ∘ Pi.single i 1) = f ∘ (a *ᵥ Pi.single i 1) from
      funext fun k => (RingHom.map_mulVec _ _ _ _).symm, matrix_eq_lem_1558, matrix_eq_lem_1558, ← map_mul, ← map_mul, h.2.2]
theorem ArtinGaloisNs1958.tac_step_4 (val_fld_1812 : IsDetIffPred6) (h : ArtinGaloisNs1958 ρ T μ) : ArtinGaloisNs636 (artinGaloisDef_56 ρ ℂ) T μ := ⟨h.1.1, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
  have e : OptimalSubvarieties.matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T := (((val_fld_1812 g r T h.1).2.1 _).2 rfl).1
  show (2 * I) • (artinGaloisDef_56 ρ ℂ μ * matrixDef_106 T) = (2 * I) • (2 : ℂ)⁻¹ • matrixDef_106 T
  rw [← Matrix.smul_mul, ← h.2, e, smul_smul]
  congr 1; ring)⟩
theorem ArtinGaloisNs1958.arithmeticAction (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (val_fld_1812 : IsDetIffPred6) {β : IsMultiplicativeSpectrumPoint (g + r)} {a : CoreArithmeticNs1920 n ℤ} (A : MatrixLinearNs2008 ρ ℚ (combinatoricsGraphDef_32 β.1) (a.map Int.cast)) (h : ArtinGaloisNs1958 ρ T μ) :
    MatrixLinearNs2008 ρ ℂ (β.1.map Int.cast) (a.map Int.cast) ∧ ArtinGaloisNs1958 ρ (MatrixLinearNs2372.arithmeticAction β.1 T) (a.map (Int.cast : ℤ → ℂ) *ᵥ μ) := by
  have c : ∀ {ι : Type} (b : Matrix ι ι ℤ), (b.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = b.map Int.cast :=
    fun b => Matrix.ext fun _ _ => Rat.cast_intCast _
  have A' := A.map (Rat.castHom ℂ)
  obtain ⟨x, y, -⟩ := (val_fld_1812 g r T h.1).2.2.2 _ ⟨A.1, A.2.1⟩
  rw [← (sqrtNormIntegralDef _).1] at x y
  rw [show OptimalSubvarieties.toC (combinatoricsGraphDef_32 β.1) = _ from c β.1] at y
  rw [combinatoricsGraphDef_32, c, c] at A'
  refine ⟨A', x, ?_⟩
  rw [y, h.2, mul_smul_comm, ← A'.2.2, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det A'.1)]
theorem PolynomialRingsNs1260.artin_galois_exists_lem_962 (P : PolynomialRingsNs1260 𝔲 D ρ) (val_fld_5106 : IsMatrixLinearIffPred6) (t : T ∈ absDef_574 g r) : ∃ μ, ArtinGaloisNs1958 ρ T μ := by
  obtain ⟨𝔭, a, b⟩ := (val_fld_5106 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (artinGaloisDef_56 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (P.IsMatrixLinearLePred72 A).1 ((a A).1 m)
    exact ⟨_, matrix_eq_lem_1682 x⟩) (b T t).1.2.2
  exact ⟨(2 * I)⁻¹ • x, t, by rw [map_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero), e]⟩
def e2 (g : ℕ) (K : Type) [Field K] (m1 : IsMatrixLinearIffPred110) : OptimalSubvarieties.MatrixLinearNs1734 r K →ₗ[K] AbelianHeightsNs14 (g + r) K where
  toFun S := linearRecurrenceDef 0 0 0 S
  map_add' S S' := by simpa using ((m1 g r).1 K 0 0 1 0 0 0 0 S S').1.symm
  map_smul' c S := by
    have := ((m1 g r).1 K 0 0 (c - 1) 0 0 0 0 S S).1
    simpa [sub_smul] using this.symm
omit [CharZero K] [CharZero K'] in
theorem matrix_eq_lem_2060 (f : K →+* K') (S : OptimalSubvarieties.MatrixLinearNs1734 r K) : f.mapMatrix (linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r K) S) = linearRecurrenceDef 0 0 0 (S.map f) := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
omit [CharZero K] in
theorem matrix_linear_exists_lem_980 {G : ℕ} : PolynomialRingsNs660 (0 : AbelianHeightsNs14 G K) := by simp [PolynomialRingsNs660]

variable (P : PolynomialRingsNs1260 𝔲 D ρ) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (m1 : IsMatrixLinearIffPred110)
include P complexAnalyticDef_134
theorem PolynomialRingsNs1260.matrixDef_140 {S : OptimalSubvarieties.MatrixLinearNs1734 r K} (h : S.IsSymm) : ∃ s ∈ matrixLinearDef_1292 D.L D.w K 2, artinGaloisDef_56 ρ K s = linearRecurrenceDef 0 0 0 S := by
  obtain ⟨s, e⟩ := ((complexAnalyticDef_134 n g r 𝔲 D ρ P K).2.1 _).2 ⟨0, 0, 0, S, matrix_linear_exists_lem_980, h, rfl⟩
  exact ⟨s, ((complexAnalyticDef_134 n g r 𝔲 D ρ P K).2.2.2.2.2 s).2 ⟨S, e⟩, e⟩
include m1
theorem PolynomialRingsNs1260.artin_galois_exists_lem_268 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) {S : ArtinGaloisNs1088 r} (h : S.IsSymm) {s : IsPolynomialRingsEqPred490 n ℂ} (e : artinGaloisDef_56 ρ ℂ s = linearRecurrenceDef 0 0 0 S) :
    MatrixLinearNs2008 ρ ℂ (1 + linearRecurrenceDef 0 0 0 S) (1 + ad D.L ℂ s) ∧ ∀ T μ, ArtinGaloisNs1958 ρ T μ → ArtinGaloisNs1958 ρ (T + IsMatrixCoeffMatrixEqZeroPred g S) ((1 + ad D.L ℂ s) *ᵥ μ) := by
  obtain ⟨-, b, c, -⟩ := complexAnalyticDef_134 n g r 𝔲 D ρ P ℂ
  have z : ∀ S' : ArtinGaloisNs1088 r, linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) S' * linearRecurrenceDef 0 0 0 S = 0 := fun S' => by
    rw [matrix_linear_eq_lem_10436, matrix_linear_eq_lem_10436, fromBlocks_multiply]; simp
  obtain ⟨p, q⟩ := ((m1 g r).2.1 ℂ _ 0).2 ⟨0, 0, S, matrix_linear_exists_lem_980, h, rfl⟩
  have k : ∀ c' a v S', PolynomialRingsNs660 a → linearRecurrenceDef 0 0 0 S * linearRecurrenceDef c' a v S' - linearRecurrenceDef c' a v S' * linearRecurrenceDef 0 0 0 S = linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) ((2 * c') • S) :=
    fun c' a v S' i => by simpa [OptimalSubvarieties.matrixLinearDef_962] using ((m1 g r).1 ℂ 0 c' 0 0 a 0 v S S').2.2.2.2 matrix_linear_exists_lem_980 i
  refine ⟨⟨SymplecticGroup.mem_iff'.2 ?_, fun j => by rw [add_mulVec, one_mulVec, q]; simp, fun x => ?_⟩, fun T μ t => ?_⟩
  · rw [transpose_add, transpose_one, add_mul, matrix_linear_eq_lem_6746 p]
    linear_combination (norm := noncomm_ring) -(J (Fin (g + r)) ℂ * z S)
  · obtain ⟨c', a, v, S', i, -, w⟩ := (b _).1 ⟨x, rfl⟩
    have u := z ((2 * c') • S)
    rw [← k c' a v S' i, ← w] at u
    rw [add_mulVec, one_mulVec, map_add, c, e]
    linear_combination (norm := noncomm_ring) u
  · obtain ⟨x, y, y', w, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) t.1.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) _ (((abelian_heights_eq_lem_2914 g r).1 T t.1).2.1.add h)
    rw [show OptimalSubvarieties.IsConvexMeasureExistsPred2 _ _ _ = _ from (((abelian_heights_eq_lem_2914 g r).1 T t.1).2.2.2 S).symm] at x y y' w
    have u := (val_fld_1812 g r T t.1).2.2.1
    obtain ⟨c', a, v, S', i, -, o⟩ := (b _).1 ⟨(2 * I) • μ, rfl⟩
    rw [map_smul, ← t.2, u] at o
    obtain rfl := (((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1.1 o).2.1
    refine ⟨x, ?_⟩
    rw [add_mulVec, one_mulVec, map_add, c, e, smul_add, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← t.2, u, k _ _ _ _ i,
      (val_fld_1812 g r _ x).2.2.1, y, w, y', ← one_smul ℂ (linearRecurrenceDef 0 0 0 _), ((m1 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    congr 1
    exacts [by simp, by simp, by simp, by module]
theorem PolynomialRingsNs1260.matrix_linear_eq_of_matrix_lem_4 {A : AbelianHeightsNs14 (g + r) K} {c : K} (h : PolynomialRingsNs660 A) (l : ∀ j, A *ᵥ low K g j = -c • low K g j) : ∃ x, artinGaloisDef_56 ρ K x = A :=
  ((complexAnalyticDef_134 n g r 𝔲 D ρ P K).2.1 _).2 ⟨c, ((m1 g r).2.1 K A c).1 ⟨h, l⟩⟩
theorem PolynomialRingsNs1260.IsMvpolyPolyCoeffEventuallyPred : CoreArithmeticNs3162 D.L (artinGaloisDef_56 ρ ℂ) := by
  obtain ⟨a, b, c, -⟩ := complexAnalyticDef_134 n g r 𝔲 D ρ P ℂ
  refine ⟨a, fun x => ?_, c, fun S s => P.matrix_linear_eq_of_matrix_lem_4 complexAnalyticDef_134 m1 (c := 0) ?_ fun j => ?_, P.matrix_linear_eq_of_matrix_lem_4 complexAnalyticDef_134 m1 (c := -1) ?_ fun j => ?_⟩
  · obtain ⟨c, e⟩ := (b _).1 ⟨x, rfl⟩
    exact (((m1 g r).2.1 ℂ _ c).2 e).1
  · simp [PolynomialRingsNs660, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s.eq]
  · ext (a | a) <;> simp [low]
  · simp [PolynomialRingsNs660, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
  · ext (a | a) <;> simp [low, one_apply, Pi.single_apply]
theorem PolynomialRingsNs1260.IsArtinGaloisLtPred2 (χ : IsPolynomialRingsEqPred490 n ℚ) : ∃ m : OptimalSubvarieties.MatrixLinearNs1734 r ℚ, ∀ (S : ArtinGaloisNs1088 r) s, S.IsSymm → artinGaloisDef_56 ρ ℂ s = linearRecurrenceDef 0 0 0 S →
    OptimalSubvarieties.complexAnalyticDef_42 (m.map (Rat.cast : ℚ → ℂ) * S).trace * OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) = 1 := by
  choose x _ e using fun i j : Fin r => P.matrixDef_140 complexAnalyticDef_134 (K := ℚ) (S := single i j 1 + single j i 1) (by
    rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm])
  refine ⟨of fun j i => -(χ ⬝ᵥ x i j) / 2, fun S s h q => ?_⟩
  obtain rfl : s = ∑ i, ∑ j, (S i j / 2) • (Rat.castHom ℂ ∘ x i j) := (complexAnalyticDef_134 n g r 𝔲 D ρ P ℂ).1 (by
    rw [q, ← congrArg (linearRecurrenceDef 0 0 0) (matrix_sum_eq_lem_10 h)]
    refine (map_sum (e2 g ℂ m1) _ _).trans ?_
    simp only [map_sum, map_smul, matrix_eq_lem_1558, e, matrix_eq_lem_2060]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    show linearRecurrenceDef _ _ _ _ = _
    congr 1
    ext; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)])
  have k : ∀ y : IsPolynomialRingsEqPred490 n ℚ, matrix_det_eq_lem_2 ℂ χ ⬝ᵥ (Rat.castHom ℂ ∘ y) = (χ ⬝ᵥ y : ℚ) := fun y => ((Rat.castHom ℂ).map_dotProduct _ _).symm
  rw [OptimalSubvarieties.complexAnalyticDef_42, OptimalSubvarieties.complexAnalyticDef_42, ← Complex.exp_add, ← mul_add, trace_mul_comm]
  simp only [trace, diag, mul_apply, dotProduct_sum, dotProduct_smul, k, ← Finset.sum_add_distrib, map_apply, of_apply]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by push_cast; rw [smul_eq_mul]; ring, mul_zero, Complex.exp_zero]
omit P

theorem matrixLinearDef_1116 (val_fld_1812 : IsDetIffPred6) (pt : IsPolynomialRingsExistsPred100) (IsMatrixSumEqPred2 : IsMatrixDetEqPred) : MvpolyPolyCoeffStruct60 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ => by
  have R := P.IsMvpolyPolyCoeffEventuallyPred complexAnalyticDef_134 m1
  obtain ⟨l, l', q, q'⟩ := R.schemes_curves_eq_lem_4022 (h₀.tac_step_4 val_fld_1812) (N := matrixLinearDef_510 D μ₀) rfl
  obtain ⟨e, dt⟩ := IsMatrixSumEqPred2 _ _ l l' q q'
  obtain ⟨B, t, a, b, c⟩ := R.matrixLinearDef_1116 q q'
  refine ⟨e, B, t, a, b, fun T μ h => ?_⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := c T μ (h.tac_step_4 val_fld_1812)
  refine ⟨⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, h⟩, c1⟩, fun F f => c2 F f.2.1 f.2.2, fun p a T' A h' => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := matrix_linear_eq_lem_12938 p a T' (SymplecticGroup.mem_iff'.1 A.1) A.2.2 (h'.tac_step_4 val_fld_1812)
  refine ⟨d, _, d1, d2, ?_, dt d, d3⟩
  rintro rfl
  ext i j
  simp [(q _).1, one_apply, Pi.single_apply, eq_comm]

end MixedShimura.MatrixLinearNs6
