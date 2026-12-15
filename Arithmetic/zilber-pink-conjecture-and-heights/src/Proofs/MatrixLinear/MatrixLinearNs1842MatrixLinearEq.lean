import Proofs.MatrixLinear.CoreArithmeticNs3844MatrixLinear28
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart7
import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixEq2256
import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
import Proofs.MatrixLinear.MatrixLinearNs1842ArtinGaloisNs42
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (sum_mem_lem_1990 CoreArithmeticNs626 MvpolyPolyTotDegStruct32)
variable {g r : ℕ}

def up (lam : ℝ) (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 (g + r) := T + IsMatrixCoeffMatrixEqZeroPred g (((lam : ℂ) * I) • (1 : ArtinGaloisNs1088 r))
@[simp] theorem matrix_linear_eq_zero_lem_1050 (S : ArtinGaloisNs1088 r) (i : Fin g) (b : Fin (g + r)) : IsMatrixCoeffMatrixEqZeroPred g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [IsMatrixCoeffMatrixEqZeroPred]
@[simp] theorem matrix_linear_eq_zero_lem_1186 (S : ArtinGaloisNs1088 r) (i : Fin g) (b : Fin (g + r)) : IsMatrixCoeffMatrixEqZeroPred g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [IsMatrixCoeffMatrixEqZeroPred]
@[simp] theorem matrix_eq_lem_1638 (S : ArtinGaloisNs1088 r) (i j : Fin r) : IsMatrixCoeffMatrixEqZeroPred g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [IsMatrixCoeffMatrixEqZeroPred]
theorem matrix_linear_eq_of_matrix_lem_1214 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem matrix_linear_eq_zero_lem_232 (S S' : ArtinGaloisNs1088 r) : IsMatrixCoeffMatrixEqZeroPred g S + IsMatrixCoeffMatrixEqZeroPred g S' = IsMatrixCoeffMatrixEqZeroPred g (S + S') := matrix_linear_eq_of_matrix_lem_1214 (by simp) (by simp) (by simp)
theorem matrix_linear_eq_zero_lem_1560 : IsMatrixCoeffMatrixEqZeroPred g (0 : ArtinGaloisNs1088 r) = 0 := matrix_linear_eq_of_matrix_lem_1214 (by simp) (by simp) (by simp)
theorem matrix_linear_eq_lem_8966 {S : ArtinGaloisNs1088 r} (h : S.IsSymm) : (IsMatrixCoeffMatrixEqZeroPred g S).IsSymm :=
  matrix_linear_eq_of_matrix_lem_1214 (by simp) (by simp) fun i j => by simp [h.apply]
theorem matrix_linear_eq_lem_5962 (c : ℂ) : (c • (1 : ArtinGaloisNs1088 r)).IsSymm := isSymm_one.smul c
theorem matrix_linear_mem_lem_576 (T : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r) : tau_2 (T + IsMatrixCoeffMatrixEqZeroPred g S) = tau_2 T := by ext i j; simp [tau_2]
theorem matrix_linear_mem_lem_1534 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) : T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r :=
  ⟨h.1.add (matrix_linear_eq_lem_8966 hS), by have := matrix_linear_mem_lem_576 T S; unfold tau_2 at this; rw [this]; exact h.2⟩
theorem matrix_linear_mem_of_inj_lem_6 {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : ArtinGaloisNs1088 G} (h : τ ∈ absDef_314 G) :
    τ.submatrix ι ι ∈ absDef_314 G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem matrix_linear_mem_lem_1084 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_314 (g + r)) : T ∈ absDef_574 g r :=
  ⟨h.1, matrix_linear_mem_of_inj_lem_6 (Fin.castAdd_injective _ _) h⟩
theorem matrix_linear_mem_lem_1664 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (lam : ℝ) : up lam T ∈ absDef_574 g r := matrix_linear_mem_lem_1534 h (matrix_linear_eq_lem_5962 _)
theorem matrix_linear_eq_zero_lem_8 (lam : ℝ) (T : ArtinGaloisNs1088 (g + r)) : up lam T + IsMatrixCoeffMatrixEqZeroPred g (-((lam : ℂ) * I) • (1 : ArtinGaloisNs1088 r)) = T := by
  rw [up, add_assoc, matrix_linear_eq_zero_lem_232, neg_smul, add_neg_cancel, matrix_linear_eq_zero_lem_1560, add_zero]

theorem matrix_linear_eq_lem_1848 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    arithmeticAction γ.1 T ∈ absDef_574 g r ∧ tau_2 (arithmeticAction γ.1 T) = arithmeticAction (artin_galois_mem_lem_1100 γ.1) (tau_2 T) ∧
      ∀ S : ArtinGaloisNs1088 r, S.IsSymm → arithmeticAction γ.1 (T + IsMatrixCoeffMatrixEqZeroPred g S) = arithmeticAction γ.1 T + IsMatrixCoeffMatrixEqZeroPred g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1
  have e0 : combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1) = γ₀ := (congrArg artin_galois_mem_lem_1100 e).trans (((log_sum_prod_exists_lem g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, matrix_linear_lt_lem_352⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have h_lt_hyp_930 : artinGaloisDef_1512 γ₀ (tau_2 T) ∈ absDef_314 g := (((sqrtNormIntegralDef g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ₀ * polynomial_rings_eq_lem_2610 T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : ArtinGaloisNs1088 r, s.IsSymm → arithmeticAction γ.1 (IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T) s) = IsConvexMeasureExistsPred2 (artinGaloisDef_1512 γ₀ (tau_2 T)) (toR γ₀ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b)
      (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ₀ * polynomial_rings_eq_lem_2610 T))) := fun s hs => by
    rw [(sqrtNormIntegralDef _).1, e]; exact ((abelian_heights_eq_lem_2914 g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have linear_recurrence_eq_lem_486 := key _ t2
  rw [t1] at linear_recurrence_eq_lem_486
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ h_lt_hyp_930 (toR γ₀ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) _ (t2.add s0)
  rw [← linear_recurrence_eq_lem_486] at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4
  refine ⟨u1, by rw [core_arithmetic_eq_lem_20322, (sqrtNormIntegralDef g).1, e0], fun S hS => ?_⟩
  rw [matrix_linear_lt_lem_352, key _ (t2.add hS), ((abelian_heights_eq_lem_2914 g r).1 _ u1).2.2.2, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, add_right_comm]

theorem matrix_linear_eq_lem_12046 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {Γ : Type} [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) (h : ∀ γ, MatrixLinearNs1276 (ρ γ)) :
    ∃ π : Γ →* IsMultiplicativeSpectrumPoint g, ∀ γ, (π γ).1 = artin_galois_mem_lem_1100 (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((log_sum_prod_exists_lem g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : AbelianHeightsNs14 G ℤ), combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : IsMultiplicativeSpectrumPoint g, combinatoricsGraphDef_32 δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : combinatoricsGraphDef_32 (ρ (γ * δ)).1 = combinatoricsGraphDef_32 (ρ γ).1 * combinatoricsGraphDef_32 (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg artin_galois_mem_lem_1100 e1
  rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (sp _) _ _).1, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem matrix_linear_iff_lem_258 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (lam : ℝ) :
    up lam T ∈ absDef_314 (g + r) ↔ ((matrixLinearDef_1370 T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, matrix_linear_lt_lem_352⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  rw [((abelian_heights_eq_lem_2914 g r).1 _ (matrix_linear_mem_lem_1664 hT lam)).2.2.1, up, matrix_linear_lt_lem_352, ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 _ _ (t2.add (matrix_linear_eq_lem_5962 _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem matrix_linear_le_lem_1944 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {B : ℝ} (hB : AbelianHeightsNs314 B (artinGaloisDef_132 τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (matrix_linear_le_lem_1754 l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [matrix_linear_eq_lem_1002 τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem matrix_linear_eq_lem_1482 (T : ArtinGaloisNs1088 (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (tau_2 T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, tau_2]
theorem sum_eq_lem_1632 (lam : ℝ) (T : ArtinGaloisNs1088 (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine matrix_linear_eq_of_matrix_lem_1214 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def IsMatrixLinearLePred20 (lam : ℝ) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem matrix_linear_eq_lem_3258 {lam : ℝ} {T : ArtinGaloisNs1088 (g + r)} (h : up lam T ∈ absDef_314 (g + r)) : IsMatrixLinearLePred20 lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem matrix_linear_eq_lem_3550 (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem convex_measure_lt_lem_304 {lam : ℝ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (h : IsMatrixLinearLePred20 lam T) : up (lam + 1) T ∈ absDef_314 (g + r) := by
  have hs := (matrix_linear_mem_lem_1664 hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, matrix_linear_eq_lem_1482, up, matrix_linear_mem_lem_576]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [sum_eq_lem_1632]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem matrix_linear_prop_lem_2056 (l1 : coefficientNorm) {lam B M : ℝ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (h : IsMatrixLinearLePred20 lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : AbelianHeightsNs314 B (artinGaloisDef_132 (tau_2 T))) (hM : AbelianHeightsNs314 M ((up (lam + 1) T).map im)) :
    AbelianHeightsNs314 (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := convex_measure_lt_lem_304 hT h
  refine matrix_abs_le_of_sum_lem hQ.2 (by positivity) fun x a => ?_
  have q0 := matrix_linear_eq_lem_3258 hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [sum_eq_lem_1632]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := combinatorics_graph_le_lem_38 hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := matrix_linear_eq_lem_1482 (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have polynomial_rings_le_lem_1128 := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have polynomial_rings_le_lem_1056 := q0 x
  rw [matrix_linear_eq_lem_3550, show tau_2 (up (lam + 1) T) = tau_2 T from matrix_linear_mem_lem_576 _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 polynomial_rings_le_lem_1128
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 polynomial_rings_le_lem_1128
  have polynomial_rings_exists_lem_148 : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := matrix_linear_le_lem_1944 l1 (show tau_2 T ∈ absDef_314 g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have core_arithmetic_le_lem_6554 := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (tau_2 T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : ArtinGaloisNs42 B K) (e : ∀ i, AbelianHeightsNs314 (K i) (F i)) :
    PolynomialRingsRingNs B F := fun p q => h.core_arithmetic_le_lem_78 fun i => (e i p q).trans (le_abs_self _)
theorem PolynomialRingsRingNs.linear_recurrence_eq_of_computable_lem {m n : Type} {F : ι → Matrix m n ℂ} (h : PolynomialRingsRingNs B F) : PolynomialRingsRingNs B fun i => (F i).map re := h.map abs_re_le_norm
theorem PolynomialRingsRingNs.IsSubmoduleAbsExistsPred2 {m n : Type} {F : ι → Matrix m n ℂ} (h : PolynomialRingsRingNs B F) : PolynomialRingsRingNs B fun i => (F i).map im := h.map abs_im_le_norm
theorem PolynomialRingsRingNs.matrixMatrixDef_14 {m n : Type} {F : ι → Matrix m n ℝ} (h : PolynomialRingsRingNs B F) : PolynomialRingsRingNs B fun i => matrixMatrixDef_14 (F i) := h.map fun x => (norm_real x).le
include hB
theorem ArtinGaloisNs42.polynomial_rings_eq_lem_6 : ArtinGaloisNs42 B B := ArtinGaloisNs42.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem PolynomialRingsRingNs.artinGaloisDef_132 {τ : ι → ArtinGaloisNs1088 g} (h : PolynomialRingsRingNs B τ) (h' : PolynomialRingsRingNs B fun i => ((τ i).map Complex.im)⁻¹) : PolynomialRingsRingNs B fun i => artinGaloisDef_132 (τ i) :=
  PolynomialRingsRingNs.disjointDef (h.linear_recurrence_eq_of_computable_lem.mul hB h') (h.IsSubmoduleAbsExistsPred2.add hB ((h.linear_recurrence_eq_of_computable_lem.mul hB h').mul hB h.linear_recurrence_eq_of_computable_lem)).mvpoly_poly_eq_lem_14 h' (h'.mul hB h.linear_recurrence_eq_of_computable_lem).mvpoly_poly_eq_lem_14
theorem PolynomialRingsRingNs.artin_galois_exists_lem_268 {c : ι → ℂ} (h : ArtinGaloisNs42 B c) : PolynomialRingsRingNs B fun i => IsMatrixCoeffMatrixEqZeroPred g (c i • (1 : ArtinGaloisNs1088 r)) :=
  (PolynomialRingsRingNs.disjointDef (PolynomialRingsRingNs.const hB 0) (PolynomialRingsRingNs.const hB 0) (PolynomialRingsRingNs.const hB 0) fun p q => h.mul (ArtinGaloisNs42.const hB ((1 : ArtinGaloisNs1088 r) p q))).sub' _ _
theorem PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 {τ : ι → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g ∧ AbelianHeightsNs314 (B i) (MatrixLinearNs2372.artinGaloisDef_132 (τ i))) : PolynomialRingsRingNs B τ :=
  PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 ((ArtinGaloisNs42.const hB ((g : ℝ) + 1)).mul ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).pow hB 2)) fun i =>
    matrix_linear_eq_lem_12954 _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem core_arithmetic_lt_lem_330 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) : MvpolyPolyTotDegStruct32 := by
  intro g r
  let ι := {x : ℝ × complexAnalyticDef_90 (g + r) × ℝ // x.2.1 ∈ ArtinGaloisNs2080 (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ AbelianHeightsNs314 x.2.2 (IsAbsExistsPred380 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → ArtinGaloisNs1088 (g + r) := fun i => sum_mem_lem_1990 i.1.1 i.1.2.1
  have p1 : PolynomialRingsRingNs B T := (PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (PolynomialRingsRingNs.artin_galois_exists_lem_268 hB (ArtinGaloisNs42.self fun i => by simpa using i.2.2.2.1))
  have p2 : PolynomialRingsRingNs B fun i => tau_2 (T i) := p1.sub' _ _
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs B fun i => ((tau_2 (T i)).map im)⁻¹ := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i => by
    rw [show tau_2 (T i) = tau_2 (sym i.1.2.1) from matrix_linear_mem_lem_576 _ _]
    refine matrix_abs_le_of_sum_lem (matrix_linear_mem_lem_1084 i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := matrix_linear_le_lem_1944 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [matrix_linear_eq_lem_1482, Fin.append_left] at this
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs B fun i => submoduleDef_176 (T i) := p1.sub' _ _
  have core_arithmetic_iff_lem_736 : PolynomialRingsRingNs B fun i => polynomial_rings_eq_lem_2610 (T i) := by
    rintro (p | p) q
    exacts [(matrix_linear_le_lem_512.linear_recurrence_eq_of_computable_lem.core_arithmetic_prop_lem_12 hB (p2.linear_recurrence_eq_of_computable_lem.mul hB (core_arithmetic_ne_zero_lem_70.mul hB matrix_linear_le_lem_512.IsSubmoduleAbsExistsPred2))) p q, (core_arithmetic_ne_zero_lem_70.mul hB matrix_linear_le_lem_512.IsSubmoduleAbsExistsPred2).mvpoly_poly_eq_lem_14 p q]
  have matrix_linear_eq_lem_10522 : PolynomialRingsRingNs B fun i => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)).toRows₂ := PolynomialRingsRingNs.matrixMatrixDef_14 fun p q => core_arithmetic_iff_lem_736 (.inr p) q
  have val_fld_5902 : PolynomialRingsRingNs B fun i => matrixLinearDef_1370 (T i) := (p1.sub' _ _).add hB (((matrix_linear_eq_lem_10522.mvpoly_poly_eq_lem_4.mul hB matrix_linear_le_lem_512).add hB (matrix_linear_le_lem_512.mvpoly_poly_eq_lem_4.mul hB matrix_linear_eq_lem_10522)).smul hB _)
  obtain ⟨c, hc⟩ := (PolynomialRingsRingNs.disjointDef (PolynomialRingsRingNs.disjointDef p1 (PolynomialRingsRingNs.const hB 0) (PolynomialRingsRingNs.const hB 0) val_fld_5902) (PolynomialRingsRingNs.const hB 0) (PolynomialRingsRingNs.const hB 0)
    (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem (p2.artinGaloisDef_132 hB core_arithmetic_ne_zero_lem_70).matrixMatrixDef_14 core_arithmetic_iff_lem_736.matrixMatrixDef_14)).IsMvpolyPolyCardExistsPred10 hB
  refine ⟨c, fun lam w hw => ⟨matrix_linear_mem_lem_1534 (matrix_linear_mem_lem_1084 hw) (matrix_linear_eq_lem_5962 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [sum_mem_lem_1990, sum_mem_lem_1990, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ w hw, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hγ (matrix_linear_mem_lem_1084 hw)).2.2 _ (matrix_linear_eq_lem_5962 _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem matrix_linear_eq_lem_5994 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    (∀ p q, linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inl q)) = a p q) ∧
    (∀ p q, linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inr (.inl p))) (matrix_linear_eq_lem_9940 g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]

theorem abs_le_lem_1738 (l1 : coefficientNorm) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ absDef_574 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    IsMatrixLinearLePred20 lam T → AbelianHeightsNs314 B (matrixLinearDef_1292 T) → AbelianHeightsNs314 (B ^ c) (artinGaloisDef_132 (up (lam + 1) T)) := by
  let ι := {x : ℝ × ArtinGaloisNs1088 (g + r) × ℝ // x.2.1 ∈ absDef_574 g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ IsMatrixLinearLePred20 x.1 x.2.1 ∧ AbelianHeightsNs314 x.2.2 (matrixLinearDef_1292 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → ArtinGaloisNs1088 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, AbelianHeightsNs314 (B i) (linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T i)))) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i)))
      ((2 * I) • matrixLinearDef_1370 (T i) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i))))) := fun i =>
    (val_fld_1812 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have mvpoly_poly_eq_lem_1986 : ∀ i, AbelianHeightsNs314 (B i) (artinGaloisDef_132 (tau_2 (T i))) := fun i p q => by
    have := hg i (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inl q))
    rw [(matrix_linear_eq_lem_5994 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : PolynomialRingsRingNs B fun i => artinGaloisDef_132 (tau_2 (T i)) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) mvpoly_poly_eq_lem_1986
  have p2 : PolynomialRingsRingNs B fun i => tau_2 (T i) := PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 hB fun i => ⟨i.2.1.2, mvpoly_poly_eq_lem_1986 i⟩
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs B fun i => polynomial_rings_eq_lem_2610 (T i) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inr (.inr q))))
    rw [(matrix_linear_eq_lem_5994 _ _ _ _).2.1] at this
    simpa [matrixMatrixDef_14] using this
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs B fun i => (2 * I) • matrixLinearDef_1370 (T i) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i))) :=
    PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i p q => by
      have := hg i (matrix_linear_eq_lem_9940 g r (.inr (.inl p))) (matrix_linear_eq_lem_9940 g r (.inr (.inr q)))
      rwa [(matrix_linear_eq_lem_5994 _ _ _ _).2.2] at this
  have core_arithmetic_iff_lem_736 := p1.mul hB core_arithmetic_ne_zero_lem_70
  have matrix_linear_eq_lem_10522 : PolynomialRingsRingNs B fun i => matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i)) :=
    ((core_arithmetic_iff_lem_736.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.const hB _)).mul hB core_arithmetic_ne_zero_lem_70).core_arithmetic_prop_lem_12 hB ((core_arithmetic_ne_zero_lem_70.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.const hB _)).mul hB core_arithmetic_iff_lem_736)
  have val_fld_5902 : PolynomialRingsRingNs B fun i => matrixLinearDef_1370 (T i) := ((matrix_linear_le_lem_512.add hB (matrix_linear_eq_lem_10522.matrixMatrixDef_14.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have core_arithmetic_le_lem_5828 : PolynomialRingsRingNs B fun i => matrixDef_792 (tau_2 (T i)) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)) := (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem (PolynomialRingsRingNs.const hB 1) p2.mvpoly_poly_eq_lem_14).mul hB core_arithmetic_ne_zero_lem_70.matrixMatrixDef_14
  have h_eq_hyp_2622 : PolynomialRingsRingNs B fun i => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)).toRows₂ := PolynomialRingsRingNs.matrixMatrixDef_14 fun p q => core_arithmetic_ne_zero_lem_70 (.inr p) q
  have witt_subspace_eq_lem_336 : PolynomialRingsRingNs B fun i => IsConvexMeasureExistsPred2 (tau_2 (T i)) (polynomial_rings_eq_lem_2610 (T i)) (matrixLinearDef_1370 (T i)) :=
    (PolynomialRingsRingNs.disjointDef p2 core_arithmetic_le_lem_5828 core_arithmetic_le_lem_5828.mvpoly_poly_eq_lem_4 (val_fld_5902.core_arithmetic_prop_lem_12 hB (((h_eq_hyp_2622.mvpoly_poly_eq_lem_4.mul hB core_arithmetic_le_lem_5828).add hB (core_arithmetic_le_lem_5828.mvpoly_poly_eq_lem_4.mul hB h_eq_hyp_2622)).smul hB _))).sub' _ _
  have core_arithmetic_exists_lem_182 : PolynomialRingsRingNs B fun i => up (i.1.1 + 1) (T i) := (witt_subspace_eq_lem_336.congr fun i => ((abelian_heights_eq_lem_2914 g r).1 _ i.2.1).1.symm).add hB
    (PolynomialRingsRingNs.artin_galois_exists_lem_268 hB (ArtinGaloisNs42.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182.IsSubmoduleAbsExistsPred2.IsMvpolyPolyCardExistsPred10 hB
  have matrix_linear_ne_zero_lem_334 : PolynomialRingsRingNs B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2
    ((ArtinGaloisNs42.const hB 1).add hB ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).mul ((ArtinGaloisNs42.const hB 2).add hB ((ArtinGaloisNs42.const hB 2).mul ((ArtinGaloisNs42.const hB _).mul
      ((ArtinGaloisNs42.const hB _).mul ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).pow hB c))))))) fun i =>
    matrix_linear_prop_lem_2056 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (mvpoly_poly_eq_lem_1986 i) (hc i)
  obtain ⟨c', hc'⟩ := (core_arithmetic_exists_lem_182.artinGaloisDef_132 hB matrix_linear_ne_zero_lem_334).IsMvpolyPolyCardExistsPred10 hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end OptimalSubvarieties.MatrixLinearNs1842
