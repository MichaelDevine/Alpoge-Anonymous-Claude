import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.CoreArithmetic.ArtinGaloisNs1916MatrixLinearEq
import Proofs.CoreArithmetic.SPolynomialRingsNs1260
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.ArtinGaloisNs1916
open Matrix Complex PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs812
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_940 matrix_linear_eq_lem_8980)
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 combinatoricsGraphDef_32 toR)
open MatrixLinearNs2372.PolynomialRingsNs244 (matrix_eq_lem_772 matrix_eq_lem_1702)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 combinatorics_graph_eq_lem_20 core_arithmetic_eq_lem_17920 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 IsTensorLiouvilleExistsPred10 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsDetIffPred6 low MatrixLinearNs1276 IsConvexMeasureLtPred artin_galois_mem_lem_1100 absDef_574 toC)
variable {n g r : ℕ}

def MatrixLinearNs2716 {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem MatrixLinearNs2716.mul [Fintype κ] (a : MatrixLinearNs2716 A) (b : MatrixLinearNs2716 B) : MatrixLinearNs2716 (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem MatrixLinearNs2716.smul (a : MatrixLinearNs2716 A) (h : c ∈ (Int.castRingHom ℚ).range) : MatrixLinearNs2716 (c • A) := fun i j => mul_mem h (a i j)
theorem MatrixLinearNs2716.mvpoly_poly_eq_lem_14 (a : MatrixLinearNs2716 A) : MatrixLinearNs2716 (-A) := fun i j => neg_mem (a i j)
theorem MatrixLinearNs2716.mvpoly_poly_eq_lem_4 (a : MatrixLinearNs2716 A) : MatrixLinearNs2716 Aᵀ := fun i j => a j i
theorem matrixLinearDef_10 : MatrixLinearNs2716 (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem matrix_linear_mem_lem_1776 [DecidableEq ι] : MatrixLinearNs2716 (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem matrix_iff_lem_182 {A : AbelianHeightsNs14 g ℚ} : MatrixLinearNs2716 A ↔ ∃ B, A = combinatoricsGraphDef_32 B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem abs_lt_lem_102 (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem core_arithmetic_eq_lem_20772 : MatrixLinearNs2716 (J (Fin g) ℚ) := matrix_iff_lem_182.2 ⟨_, (abs_lt_lem_102 ℚ).symm⟩
theorem core_arithmetic_prop_lem_1716 {a v v' S c d} (ha : MatrixLinearNs2716 a) (core_arithmetic_eq_lem_15176 : MatrixLinearNs2716 v) (hv' : MatrixLinearNs2716 v') (hS : MatrixLinearNs2716 S) (hc : MatrixLinearNs2716 c) (hd : MatrixLinearNs2716 d) :
    MatrixLinearNs2716 (core_arithmetic_eq_lem_17920 a v v' S c d : AbelianHeightsNs14 (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, core_arithmetic_eq_lem_15176 _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem IsCoreArithmeticLtPred84 {c : ℚ} {v : MatrixLinearNs2262 g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (core_arithmetic_eq_lem_15176 : MatrixLinearNs2716 v) : MatrixLinearNs2716 (linearRecurrenceDef c 0 v 0) :=
  core_arithmetic_prop_lem_1716 matrixLinearDef_10 core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_15176.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_20772).mvpoly_poly_eq_lem_14 matrixLinearDef_10 (matrix_linear_mem_lem_1776.smul (neg_mem h)) (matrix_linear_mem_lem_1776.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem core_arithmetic_iff_lem_56 {β : IsMultiplicativeSpectrumPoint (g + r)} : MatrixLinearNs1276 β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem submodule_mem_lem_290 {B : AbelianHeightsNs14 g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← abs_lt_lem_102 K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (M : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (MatrixLinearNs2616 : IsDetIffPred6) {φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} (h : MatrixLinearNs2814 φ)
    (i0 : ∀ A, IsTensorLiouvilleExistsPred10 A → φ A = 0 → A = 0) (core_arithmetic_eq_of_matrix_lem_184 : ∀ A, IsTensorLiouvilleExistsPred10 A → MatrixLinearNs2716 A → MatrixLinearNs2716 (φ A)) (complexAnalyticDef_38 : ∃ B, MatrixLinearNs2716 B ∧ φ (IsConvexMeasureLtPred g r) = IsConvexMeasureLtPred g r + (2 : ℚ) • B)
    (matrixLinearDef_510 : ∀ T ∈ absDef_574 g r, ∀ A, IsTensorLiouvilleExistsPred10 A → OptimalSubvarieties.matrixLinearDef_1292 T = toC A → ∃ T' ∈ absDef_574 g r, OptimalSubvarieties.matrixLinearDef_1292 T' = toC (φ A)) :
    ∃ β : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 β ∧ ∀ A, IsTensorLiouvilleExistsPred10 A → φ A * combinatoricsGraphDef_32 β.1 = combinatoricsGraphDef_32 β.1 * A := by
  rcases r with _ | r
  · have tensorLiouvilleDef_126 : ∀ A : AbelianHeightsNs14 (g + 0) ℚ, PolynomialRingsNs660 A → IsTensorLiouvilleExistsPred10 A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : AbelianHeightsNs14 (g + 0) ℂ, artin_galois_mem_lem_1100 A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ absDef_574 g 0, OptimalSubvarieties.matrixLinearDef_1292 T = OptimalSubvarieties.matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 T) := fun T t => (pu _).symm.trans
      ((congrArg artin_galois_mem_lem_1100 (MatrixLinearNs2616 g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have IsMvpolyPolyCoeffNeZeroPred : ∀ A : AbelianHeightsNs14 (g + 0) ℚ, OptimalSubvarieties.matrixMatrixDef_14 (toR A) = toC A := fun A => by ext; simp [OptimalSubvarieties.matrixMatrixDef_14, toR, toC]
    obtain ⟨β, e⟩ := MatrixLinearNs812.tot_deg_ne_zero_lem_2 l1 sqrtNormIntegralDef φ (fun A a => (h.par A (tensorLiouvilleDef_126 A a)).1) (fun A B a b => h.matrix_linear_le_of_matrix_lem_2 A B (tensorLiouvilleDef_126 A a) (tensorLiouvilleDef_126 B b))
      (fun B b => (h.artin_galois_eq_of_matrix_lem B (tensorLiouvilleDef_126 B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (tensorLiouvilleDef_126 A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := matrixLinearDef_510 τ ⟨t.1, t⟩ Y (tensorLiouvilleDef_126 Y y) (by rw [gc τ ⟨t.1, t⟩, e, IsMvpolyPolyCoeffNeZeroPred])
        rw [gc T t', ← IsMvpolyPolyCoeffNeZeroPred] at e'
        exact ⟨(h.par Y (tensorLiouvilleDef_126 Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => matrix_iff_lem_182.1 (core_arithmetic_eq_of_matrix_lem_184 _ (tensorLiouvilleDef_126 _ (mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) a)) (matrix_iff_lem_182.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, core_arithmetic_eq_lem_15176, H⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 M 0 h M2
  obtain ⟨B, zmodZmodDef_114, eB⟩ := complexAnalyticDef_38
  have h_step_hyp_17528 : MatrixLinearNs2716 γ := fun i k => by
    have := congrFun₂ (core_arithmetic_eq_lem_15176 (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ core_arithmetic_eq_of_matrix_lem_184 _ (P M 0 _ coreArithmeticDef_32 isSymm_zero) (IsCoreArithmeticLtPred84 (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • coreArithmeticDef_584 B := by simpa [IsConvexMeasureLtPred, core_arithmetic_eq_lem_20302] using congrArg coreArithmeticDef_584 (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [IsConvexMeasureLtPred, core_arithmetic_eq_zero_lem_730] using congrArg pS (e.symm.trans eB)
  have artinGaloisDef_98 : MatrixLinearNs2716 (coreArithmeticDef_584 B) := fun _ _ => zmodZmodDef_114 _ _
  have surjDef_24 := artinGaloisDef_98.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := matrix_iff_lem_182.1 (show MatrixLinearNs2716 (combinatorics_graph_eq_lem_20 γ ((2 : ℚ) • coreArithmeticDef_584 B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    core_arithmetic_prop_lem_1716 h_step_hyp_17528 surjDef_24 ((surjDef_24.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_20772).mul h_step_hyp_17528).mvpoly_poly_eq_lem_14 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (zmodZmodDef_114 _ _) ((surjDef_24.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_20772).mul artinGaloisDef_98 i j)) matrix_linear_mem_lem_1776 matrix_linear_mem_lem_1776)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (submodule_mem_lem_290 ℚ).2 p1⟩, (core_arithmetic_iff_lem_56 ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {β β' : IsMultiplicativeSpectrumPoint (g + r)} {a a' : CoreArithmeticNs1920 n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem sum_eq_lem_798 (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [artinGaloisDef_56, Fintype.linearCombination_apply, Matrix.sum_apply, matrix_det_eq_lem_2]
theorem matrix_linear_eq_lem_2974 (a : CoreArithmeticNs1920 n ℤ) (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_det_eq_lem_2 K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ matrix_det_eq_lem_2 K x :=
  funext fun i => by simp [matrix_det_eq_lem_2, mulVec, dotProduct]
theorem inj_eq_lem_302 (x y : IsPolynomialRingsEqPred490 n ℚ) : matrix_det_eq_lem_2 K (ad D.L ℚ x *ᵥ y) = ad D.L K (matrix_det_eq_lem_2 K x) *ᵥ matrix_det_eq_lem_2 K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.matrix_sum_eq_lem_132]; rfl)
theorem torusFourierDef : Function.Injective (matrix_det_eq_lem_2 K : IsPolynomialRingsEqPred490 n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem matrix_linear_eq_of_mvpoly_poly_lem {f : IsPolynomialRingsEqPred490 n K →ₗ[K] AbelianHeightsNs14 g K} {a : CoreArithmeticNs1920 n K} {p : AbelianHeightsNs14 g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : IsPolynomialRingsEqPred490 n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem core_arithmetic_eq_lem_24180 (a : CoreArithmeticNs1920 n ℤ) (b : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (a *ᵥ b) = a.map Int.cast *ᵥ submoduleDef_248 b := funext fun i => by simp [submoduleDef_248, mulVec, dotProduct]
variable (ρ) in
def PolynomialRingsNs756 (β : IsMultiplicativeSpectrumPoint (g + r)) (a : CoreArithmeticNs1920 n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * combinatoricsGraphDef_32 β.1 = combinatoricsGraphDef_32 β.1 * ρ x
theorem PolynomialRingsNs756.mul (h : PolynomialRingsNs756 ρ β a) (h' : PolynomialRingsNs756 ρ β' a') : PolynomialRingsNs756 ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show combinatoricsGraphDef_32 (β * β').1 = combinatoricsGraphDef_32 β.1 * combinatoricsGraphDef_32 β'.1 from matrix_eq_lem_772 _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem core_arithmetic_iff_lem_206 (β : IsMultiplicativeSpectrumPoint g) : combinatoricsGraphDef_32 β.1 * combinatoricsGraphDef_32 (β⁻¹).1 = 1 ∧ combinatoricsGraphDef_32 (β⁻¹).1 * combinatoricsGraphDef_32 β.1 = 1 :=
  ⟨(matrix_eq_lem_772 _ _).symm.trans ((congrArg (combinatoricsGraphDef_32 ·.1) (mul_inv_cancel β)).trans matrix_eq_lem_1702),
    (matrix_eq_lem_772 _ _).symm.trans ((congrArg (combinatoricsGraphDef_32 ·.1) (inv_mul_cancel β)).trans matrix_eq_lem_1702)⟩
theorem PolynomialRingsNs756.core_arithmetic_eq_lem_90 {γ : matrixLinearDef_768 n} (h : PolynomialRingsNs756 ρ β γ.1) : PolynomialRingsNs756 ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (core_arithmetic_iff_lem_206 β).2, mul_assoc, ← mul_assoc (combinatoricsGraphDef_32 β.1), ← this, mul_assoc, (core_arithmetic_iff_lem_206 β).1, mul_one]
theorem core_arithmetic_iff_lem_372 : PolynomialRingsNs756 ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from matrix_eq_lem_1702, mul_one, one_mul]
theorem PolynomialRingsNs756.ad (K : Type) [Field K] [CharZero K] (p : MatrixLinearNs1276 β) (h : PolynomialRingsNs756 ρ β a) : MatrixLinearNs2008 ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(submodule_mem_lem_290 K).1 β.2, (core_arithmetic_iff_lem_56 K).1 p, matrix_linear_eq_of_mvpoly_poly_lem K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : IsPolynomialRingsEqPred490 n K) = matrix_det_eq_lem_2 K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [matrix_det_eq_lem_2, e],
      ← matrix_linear_eq_lem_2974, sum_eq_lem_798, sum_eq_lem_798, show β.1.map (Int.cast : ℤ → K) = (combinatoricsGraphDef_32 β.1).map (Rat.castHom K) by ext; simp [combinatoricsGraphDef_32]]
    exact this⟩
theorem core_arithmetic_exists_lem_990 (Q : PolynomialRingsNs1260 𝔲 D ρ) (p : MatrixLinearNs1276 β) (p' : MatrixLinearNs1276 β⁻¹) : ∃ a, PolynomialRingsNs756 ρ β a := by
  have s : (combinatoricsGraphDef_32 (β⁻¹).1)ᵀ * J _ ℚ * combinatoricsGraphDef_32 (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((submodule_mem_lem_290 ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * combinatoricsGraphDef_32 β.1 = (combinatoricsGraphDef_32 (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (core_arithmetic_iff_lem_206 β).2, mul_one, s]
  have s2 : (combinatoricsGraphDef_32 β.1)ᵀ * J _ ℚ = J _ ℚ * combinatoricsGraphDef_32 (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (submoduleDef_248 b) = combinatoricsGraphDef_32 β.1 * ρ (Pi.single i 1) * combinatoricsGraphDef_32 (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [submoduleDef_248, e]⟩
    obtain ⟨u, c, v⟩ := (Q.IsMatrixLinearLePred72 _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.IsMatrixLinearLePred72 (combinatoricsGraphDef_32 β.1 * ρ (Pi.single i 1) * combinatoricsGraphDef_32 (β⁻¹).1)).1 ⟨by
      rw [PolynomialRingsNs660, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show combinatoricsGraphDef_32 (β⁻¹).1 *ᵥ _ = _ from (core_arithmetic_iff_lem_56 ℚ).1 p' j, v, mulVec_smul,
        show combinatoricsGraphDef_32 β.1 *ᵥ _ = _ from (core_arithmetic_iff_lem_56 ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, matrix_eq_lem_772, matrix_eq_lem_772]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, matrix_linear_eq_of_mvpoly_poly_lem ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (submoduleDef_248 (b i)) * _ = _
  rw [hb, mul_assoc, (core_arithmetic_iff_lem_206 β).2, mul_one]
theorem core_arithmetic_eq_lem_3650 (M2 : IsMatrixLinearIffPred122) (Q : PolynomialRingsNs1260 𝔲 D ρ) (β : IsMultiplicativeSpectrumPoint (g + r)) (p : MatrixLinearNs1276 β) : ∃ γ : matrixLinearDef_768 n, PolynomialRingsNs756 ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := core_arithmetic_exists_lem_990 Q p p'
  obtain ⟨a', h'⟩ := core_arithmetic_exists_lem_990 Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (norm_exists_lem_136 fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, core_arithmetic_iff_lem_372] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem core_arithmetic_exists_lem_794 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (M : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (MatrixLinearNs2616 : IsDetIffPred6) (Q : PolynomialRingsNs1260 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ↔ ∃ T, ArtinGaloisNs1958 ρ T μ)
    {δ : matrixLinearDef_768 n} (h : IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ δ)) {z} (hz : artinGaloisDef_1108 ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • submoduleDef_248 z) : ∃ β, MatrixLinearNs1276 β ∧ PolynomialRingsNs756 ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ, ∀ x, φ (ρ x) = ρ (artinGaloisDef_1108 ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (artinGaloisDef_1108 ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (artinGaloisDef_1108 ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, IsTensorLiouvilleExistsPred10 (ρ x) := fun x => (Q.IsMatrixLinearLePred72 _).2 ⟨x, rfl⟩
  have core_arithmetic_le_lem_2850 : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 sqrtNormIntegralDef M M2 MatrixLinearNs2616 (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (submoduleDef_248 z), (matrix_iff_lem_182.2 ((Q.int _).1 ⟨z, rfl⟩)).mvpoly_poly_eq_lem_14, by
      rw [← neg_neg (IsConvexMeasureLtPred g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.IsMatrixLinearLePred72 _).1 (P M 0 0 coreArithmeticDef_32 q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.matrix_linear_le_of_matrix_lem_2, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, IsConvexMeasureLtPred, polynomial_rings_eq_lem_4406 M coreArithmeticDef_32, smul M]; simp [matrix_linear_eq_zero_lem_1312])
    rw [← ex, e, torusFourierDef ℝ ((matrix_linear_eq_lem_2974 ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← inj_eq_lem_302, this]; ext; simp [matrix_det_eq_lem_2])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.IsMatrixLinearLePred72 _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.IsMatrixLinearLePred72 _).1 s'
    rw [← Q.matrix_linear_le_of_matrix_lem_2, e, e, e, ← Q.matrix_linear_le_of_matrix_lem_2]
    refine congrArg ρ (torusFourierDef ℝ ?_)
    rw [matrix_linear_eq_lem_2974, inj_eq_lem_302, inj_eq_lem_302, matrix_linear_eq_lem_2974, matrix_linear_eq_lem_2974, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (artinGaloisDef_1108 ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (matrix_linear_eq_lem_8980 δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (matrix_iff_lem_182.1 z)
    exact e _ ▸ matrix_iff_lem_182.2 ((Q.int _).1 ⟨_, (core_arithmetic_eq_lem_24180 _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ core_arithmetic_le_lem_2850, sum_eq_lem_798]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ core_arithmetic_le_lem_2850, show (artinGaloisDef_1108 ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← matrix_linear_eq_lem_2974, sum_eq_lem_798]
    rfl

theorem core_arithmetic_eq_lem_8796 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (M : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (MatrixLinearNs2616 : IsDetIffPred6) (matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100) (core_arithmetic_eq_lem_6820 : IsConvexMeasureEventuallyPred32) : IsPolynomialRingsExistsPred442 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using core_arithmetic_eq_lem_3650 M2 Q
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (Q.int D.w).2 (matrix_iff_lem_182.1 (Q.w ▸ (IsCoreArithmeticLtPred84 (one_mem _) matrixLinearDef_10).mvpoly_poly_eq_lem_14))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : matrixLinearDef_768 n => γ ∈ S.polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, PolynomialRingsNs756 ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, core_arithmetic_iff_lem_372.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.core_arithmetic_eq_lem_90⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (core_arithmetic_eq_lem_6820 n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : matrixLinearDef_768 n => γ' ∈ S.polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : artinGaloisDef_1108 ℚ γ *ᵥ submoduleDef_248 w = artinGaloisDef_1108 ℚ (t k) *ᵥ submoduleDef_248 w + (2 : ℚ) • submoduleDef_248 z := by
    rw [← core_arithmetic_eq_lem_24180, ← core_arithmetic_eq_lem_24180]
    funext i
    simp only [submoduleDef_248, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := core_arithmetic_exists_lem_794 l1 sqrtNormIntegralDef M M2 MatrixLinearNs2616 Q (matrix_linear_nonempty_lem_12 n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).mul_mem ((S.polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [primeSpectrumIdealPrimeSpectrumDef_10, matrix_eq_lem_940, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (matrix_linear_eq_lem_8980 _).2, one_mulVec, mulVec_smul, core_arithmetic_eq_lem_24180])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').core_arithmetic_eq_lem_90.mul q
theorem artin_galois_eq_lem_3910 (a : CoreArithmeticStruct268) : IsPolynomialRingsExistsPred100 → IsConvexMeasureEventuallyPred32 → IsPolynomialRingsExistsPred442 := core_arithmetic_eq_lem_8796 a.G.f.val_fld_574 a.G.f.val_fld_4024 a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_5166
end MixedShimura.MatrixLinearNs6.ArtinGaloisNs1916
