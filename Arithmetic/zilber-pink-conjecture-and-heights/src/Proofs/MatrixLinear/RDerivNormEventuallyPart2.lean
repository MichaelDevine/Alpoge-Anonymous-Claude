import Proofs.CoreArithmetic.RProdLt50
import Proofs.MatrixLinear.RSmall
import Proofs.MatrixLinear.TCount2
import Proofs.TensorLiouville.MatrixLinearNs2372MatrixLinearLePart2
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up)
open PureShimura.CoreArithmeticNs3740.T (witt_subspace_eq_of_mvpoly_poly_lem clear)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {T : ℝ}

theorem deriv_norm_eventually_lem {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem matrix_linear_le_lem_98 (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem abs_le_lem_2158 (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using witt_subspace_eq_of_mvpoly_poly_lem C 0 t
theorem abs_le_lem_1710 {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def val_iff_lem_8 (J A : AbelianHeightsNs14 g ℝ) : ℝ := (J * A * J * A).trace
theorem matrix_linear_eq_lem_6066 {σ : ArtinGaloisNs1088 g} (h : σ ∈ absDef_314 g) {A : AbelianHeightsNs14 g ℤ} (s : PolynomialRingsNs660 (matrixMatrixDef_80 A)) (c : artinGaloisDef_132 σ * matrixMatrixDef_80 A = matrixMatrixDef_80 A * artinGaloisDef_132 σ) :
    val_iff_lem_8 (artinGaloisDef_132 σ) (matrixMatrixDef_80 A) = (matrixDef_582 A : ℤ) := by
  have j := ((matrix_linear_eq_lem_7998 g).1 σ h).1
  replace s : _ = _ := s
  rw [matrixDef_582, Int.cast_neg, ← Rat.cast_intCast, ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_4956, ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_mem_lem_1104, core_arithmetic_eq_lem_9436, matrix_eq_lem_2440, matrix_eq_lem_2440, matrix_eq_lem_2440, val_iff_lem_8,
    ← trace_neg, show matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show matrixMatrixDef_80 Aᵀ = (matrixMatrixDef_80 A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * artinGaloisDef_132 σ + matrixMatrixDef_80 A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * matrixMatrixDef_80 A) * matrixMatrixDef_80 A)
theorem matrix_iff_lem_168 {A : AbelianHeightsNs14 g ℤ} : PolynomialRingsNs660 (matrixMatrixDef_80 A) ↔ PolynomialRingsNs660 A := by
  rw [PolynomialRingsNs660, PolynomialRingsNs660, ← show matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (matrixMatrixDef_80 A)ᵀ = matrixMatrixDef_80 Aᵀ from rfl,
    ← matrix_eq_lem_2440, ← matrix_eq_lem_2440, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixMatrixDef_80, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem core_arithmetic_exists_lem_36 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ absDef_314 g, ∀ (𝒜 : Set (AbelianHeightsNs14 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, PolynomialRingsNs660 (matrixMatrixDef_80 A) ∧ val_iff_lem_8 (artinGaloisDef_132 σ) (matrixMatrixDef_80 A) ≤ ν) → artinGaloisDef_132 σ ∈ Submodule.span ℝ (matrixMatrixDef_80 '' 𝒜) → ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
      (∀ i j, |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, PolynomialRingsNs660 A → ∀ i j, (matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * val_iff_lem_8 (artinGaloisDef_132 σ) A := by
  obtain ⟨c, hc, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨a, ha, H⟩ := MatrixLinearNs2372.combinatorics_graph_eq_lem_1990 g c hc
  obtain ⟨b, hb, H'⟩ := MatrixLinearNs2372.tensor_liouville_eq_lem_446 (artinGaloisDef_1040 g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, ArtinGaloisNs1956, ArtinGaloisNs2232, ArtinGaloisNs1226, ArtinGaloisNs2846⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν val_fld_3136 h hs => ?_⟩
  obtain ⟨δ, r⟩ := matrix_linear_exists_lem_470 σ hσ
  have e := MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 δ hσ
  obtain ⟨χ, x1, core_arithmetic_le_lem_5742⟩ : ∃ χ : artinGaloisDef_1040 g → ℝ, (∀ i, χ (.inl i) = ((MatrixLinearNs2372.arithmeticAction δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (MatrixLinearNs2372.arithmeticAction δ.1 σ i i).im) ∧
    MatrixLinearNs2372.ConvexMeasureNs1494 a (MatrixLinearNs2372.matrixMatrixDef_250 (MatrixLinearNs2372.arithmeticAction δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ _ _ _ _ m0 ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ Unit _ _ _ ha core_arithmetic_le_lem_5742).1 _ m0 (min_le_left _ _))).2 _ _
    ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ Unit _ _ _ hb (H' _ _ core_arithmetic_le_lem_5742).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, PolynomialRingsNs660 A → ∀ i j, χ i * (χ j)⁻¹ * (matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) i j ^ 2 ≤ R * val_iff_lem_8 (artinGaloisDef_132 σ) A := fun A s i j => by
    have n : val_iff_lem_8 (artinGaloisDef_132 σ) A = val_iff_lem_8 (artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ)) (matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) := by
      rw [val_iff_lem_8, val_iff_lem_8, e, ← mul_assoc, trace_mul_comm _ (matrixMatrixDef_80 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (matrixMatrixDef_80 δ⁻¹.1) (matrixMatrixDef_80 δ.1), matrix_mem_lem_2, one_mul]
    have s' := MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_10682 δ s
    generalize matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = val_iff_lem_8 (artinGaloisDef_132 σ) A by
      rw [n, val_iff_lem_8, ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eventually_lem_2 matrix_linear_eq_lem_7998 r.1 s', ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_474, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) ArtinGaloisNs2846).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have h_le_hyp_7604 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le ArtinGaloisNs1956 val_fld_3136
  have core_arithmetic_le_lem_1694 : ∀ i, (MatrixLinearNs2372.arithmeticAction δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (matrixMatrixDef_80 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (matrixMatrixDef_80 δ.1 * matrixMatrixDef_80 A * matrixMatrixDef_80 δ⁻¹.1) _ _ = 0
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440, matrixMatrixDef_80, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have matrix_linear_mem_lem_1776 : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left matrix_linear_mem_lem_1776 (mul_self_nonneg (MatrixLinearNs2372.arithmeticAction δ.1 σ i i).im)]
  have y2 : ∀ i, ((MatrixLinearNs2372.arithmeticAction δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 ArtinGaloisNs2232).trans (le_mul_of_one_le_right R.cast_nonneg val_fld_3136))
  have h_val_hyp_172 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, core_arithmetic_le_lem_1694 i⟩, by rw [(x1 i).2]; exact ⟨core_arithmetic_le_lem_1694 i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |MatrixLinearNs2372.witt_subspace_exists_lem_2 ((MatrixLinearNs2372.arithmeticAction δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) ArtinGaloisNs2232).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (core_arithmetic_le_lem_1694 i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have polynomial_rings_not_lem_24 := (le_mul_of_one_le_left (abs_nonneg _) ArtinGaloisNs1226).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ) + MatrixLinearNs2372.witt_subspace_exists_lem_2 ((MatrixLinearNs2372.arithmeticAction δ.1 σ).map im)) i j) (MatrixLinearNs2372.witt_subspace_exists_lem_2 ((MatrixLinearNs2372.arithmeticAction δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_7604 R.cast_nonneg, mul_le_mul_of_nonneg_right ArtinGaloisNs1956 (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := core_arithmetic_le_lem_5742.2.1 i
    have p2 := core_arithmetic_le_lem_5742.2.1 j
    have linear_recurrence_eq_lem_486 := k A s i j
    have := mul_le_mul (mul_le_mul (h_val_hyp_172 i).2 (h_val_hyp_172 j).1 p2.le (by positivity)) linear_recurrence_eq_lem_486 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) i j)]

theorem submodule_abs_exists_lem_46 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : IsPolynomialRingsEqPred490 b ℤ) : card_iff_lem_18 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ card_iff_lem_18 v :=
  funext fun i => by simp [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct]
theorem matrix_linear_eq_lem_9642 (a b : IsPolynomialRingsEqPred490 D.n ℤ) : card_iff_lem_18 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 b = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ b : ℤ) := by
  simp [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct, matrix_linear_mem_lem_2370]
theorem matrix_sum_eq_lem_24 (a : IsPolynomialRingsEqPred490 D.n ℤ) : ad D.L ℝ (card_iff_lem_18 a) = matrixMatrixDef_80 (ad D.L ℤ a) := by
  ext i j; simp [ad, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrixMatrixDef_80, Matrix.sum_apply, -zsmul_eq_mul]
theorem core_arithmetic_le_lem_3396 (h : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D y v := (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem matrix_linear_eq_zero_lem_1414 (h : y ∈ D.X) (e : euclid_norm_eq_lem_8 D y v = 0) : v = 0 := by_contra fun z => ((matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)).dotProduct_mulVec_pos z).ne' e
theorem matrix_linear_eq_zero_lem_618 (e : ad D.L ℝ y *ᵥ v = 0) : D.exp_norm_exists_lem_6 y *ᵥ v = -(matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := by
  rw [PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem matrix_linear_iff_lem_772 (e : ad D.L ℝ y *ᵥ v = 0) : euclid_norm_eq_lem_8 D y v = -(v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := by rw [euclid_norm_eq_lem_8, matrix_linear_eq_zero_lem_618 e, dotProduct_neg]
theorem matrix_linear_le_lem_438 (c : ℝ) : euclid_norm_eq_lem_8 D y (c • v) = c ^ 2 * euclid_norm_eq_lem_8 D y v := by
  simp only [euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem matrix_linear_le_lem_838 (h : y ∈ D.X) (u v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D y (u + v) ≤ 2 * euclid_norm_eq_lem_8 D y u + 2 * euclid_norm_eq_lem_8 D y v := by
  have := core_arithmetic_le_lem_3396 h (u - v)
  simp only [euclid_norm_eq_lem_8, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem sum_eq_lem_1468 (P : matrixLinearDef_768 D.n) (v : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ c : IsPolynomialRingsEqPred490 D.n ℝ, v = ∑ i, c i • card_iff_lem_18 (P.1ᵀ i) := ⟨artinGaloisDef_1108 ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (matrix_linear_eq_lem_8980 P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mul_comm]⟩
def separable_eq_lem_16 (R : Fin D.n → AbelianHeightsNs14 g ℤ) (v : IsPolynomialRingsEqPred490 D.n ℤ) : AbelianHeightsNs14 g ℤ := ∑ k, v k • R k
variable (l r) in
structure MatrixLinearNs2588 (m : ℕ) (V : CoreArithmeticNs1920 D.n ℤ) (R : Fin D.n → AbelianHeightsNs14 g ℤ) : Prop where
  m0 : 0 < m
  hV : matrixMatrixDef_80 V = (m : ℝ) • (1 + artin_galois_iff_lem_86 l)
  hR : ∀ v, matrixMatrixDef_80 (separable_eq_lem_16 R v) = (m : ℝ) • contDef_18 r (card_iff_lem_18 v)
variable (D τ) in
structure WittSubspaceNs580 (y : IsPolynomialRingsEqPred490 D.n ℝ) (T : ℝ) (P : matrixLinearDef_768 D.n) (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : Prop where
  hP : ∀ i, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) ≤ T
  matrix_eq_zero_lem_168 : ∀ i j, |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, PolynomialRingsNs660 A → ∀ i j, (matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) i j ^ 2 ≤ T * val_iff_lem_8 (artinGaloisDef_132 (τ y)) A

variable (h : ConvexMeasureNs1758 D l r τ B q) {m : ℕ} {V : CoreArithmeticNs1920 D.n ℤ} {R : Fin D.n → AbelianHeightsNs14 g ℤ}
include h
theorem sum_prop_of_coeff_lem : ∃ m V R, MatrixLinearNs2588 l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (polynomial_rings_eq_lem_4406 k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => matrix_linear_eq_lem_4104 k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => mvpoly_poly_eq_lem_1986 k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [matrixMatrixDef_80, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [artin_galois_iff_lem_86, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [matrixMatrixDef_80, separable_eq_lem_16, contDef_18, Fintype.linearCombination_apply, Matrix.sum_apply, this, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem matrix_linear_eq_lem_1056 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D y (artin_galois_iff_lem_86 l *ᵥ v) = euclid_norm_eq_lem_8 D y v := by
  have := (prod_exists_lem h).euclid_norm_eq_lem_8 (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem polynomial_rings_eq_lem_6904 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_iff_lem_86 l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : artinGaloisDef_132 (τ y) * contDef_18 r v = contDef_18 r v * artinGaloisDef_132 (τ y) :=
  sub_eq_zero.1 (by rw [matrix_linear_eq_lem_2952 h hy b, e, map_zero, smul_zero])
theorem matrix_linear_exists_lem_96 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_iff_lem_86 l *ᵥ v = v) : val_iff_lem_8 (artinGaloisDef_132 (τ y)) (contDef_18 r v) ≤ (B + q) * euclid_norm_eq_lem_8 D y v := by
  obtain ⟨p, k, p1, p2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩ : ∃ p k, artin_galois_iff_lem_86 l *ᵥ p = p ∧ p ∈ D.pp y ∧ artin_galois_iff_lem_86 l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := complex_analytic_mem_lem_142 h hy.2 (complex_analytic_mem_lem_142 h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, matrix_linear_eq_lem_10982 (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : euclid_norm_eq_lem_8 D y (k + p) = euclid_norm_eq_lem_8 D y k + euclid_norm_eq_lem_8 D y p := by
    rw [matrix_linear_iff_lem_772 linear_recurrence_eq_lem_500, matrix_det_eq_lem_348 hy.1 p2, euclid_norm_eq_lem_8, mulVec_add, matrix_linear_eq_zero_lem_618 linear_recurrence_eq_lem_500, show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, matrix_linear_eq_lem_2948 p k]
    ring
  have t1 := (h.mvpoly_poly_tot_deg_le_lem_20 y hy p p1).1 p2
  have t2 := (h.mvpoly_poly_tot_deg_le_lem_20 y hy k linear_recurrence_eq_lem_486).2 linear_recurrence_eq_lem_500
  have a1 := (norm_sum_le_lem h hy p1 p2).1
  have a2 := polynomial_rings_eq_lem_6904 h hy linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have j := ((matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [complex_analytic_eq_lem_734] at t1 t2
  rw [e, map_add, val_iff_lem_8, show artinGaloisDef_132 (τ y) * (contDef_18 r k + contDef_18 r p) * artinGaloisDef_132 (τ y) = contDef_18 r p - contDef_18 r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * artinGaloisDef_132 (τ y) + contDef_18 r k * j + artinGaloisDef_132 (τ y) * a1 - j * contDef_18 r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (contDef_18 r p) (contDef_18 r k), ← sq]
  nlinarith [mul_nonneg q0.le (core_arithmetic_le_lem_3396 hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (core_arithmetic_le_lem_3396 hy.1 p)]
theorem MatrixLinearNs2588.polynomial_rings_exists_lem (z : MatrixLinearNs2588 l r m V R) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (u : IsPolynomialRingsEqPred490 D.n ℤ) :
    artin_galois_iff_lem_86 l *ᵥ card_iff_lem_18 (V *ᵥ u) = card_iff_lem_18 (V *ᵥ u) ∧ euclid_norm_eq_lem_8 D y (card_iff_lem_18 (V *ᵥ u)) ≤ m ^ 2 * (4 * euclid_norm_eq_lem_8 D y (card_iff_lem_18 u)) := by
  rw [submodule_abs_exists_lem_46, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (prod_exists_lem h).core_arithmetic_mem_lem_6, matrix_linear_le_lem_438, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((matrix_linear_le_lem_838 hy.1 _ _).trans_eq (by rw [matrix_linear_eq_lem_1056 h hy]; ring)) (sq_nonneg _)⟩
theorem MatrixLinearNs2588.val_iff_lem_8 (z : MatrixLinearNs2588 l r m V R) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {u : IsPolynomialRingsEqPred490 D.n ℤ} (b : artin_galois_iff_lem_86 l *ᵥ card_iff_lem_18 u = card_iff_lem_18 u) :
    PolynomialRingsNs660 (matrixMatrixDef_80 (separable_eq_lem_16 R u)) ∧ val_iff_lem_8 (artinGaloisDef_132 (τ y)) (matrixMatrixDef_80 (separable_eq_lem_16 R u)) ≤ (B + q) * (m ^ 2 * euclid_norm_eq_lem_8 D y (card_iff_lem_18 u)) := by
  have b' : artin_galois_iff_lem_86 l *ᵥ (m : ℝ) • card_iff_lem_18 u = (m : ℝ) • card_iff_lem_18 u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← matrix_linear_le_lem_438]
  exact ⟨(h.lie _ _ b' b').1, matrix_linear_exists_lem_96 h hy b'⟩
theorem cen : ∃ Z : Set (AbelianHeightsNs14 g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ PolynomialRingsNs660 (matrixMatrixDef_80 A) ∧ matrixDef_582 A ≤ B ∧
    ∀ v, artin_galois_iff_lem_86 l *ᵥ v = v → matrixMatrixDef_80 A * contDef_18 r v = contDef_18 r v * matrixMatrixDef_80 A) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (∀ A ∈ Z, artinGaloisDef_132 (τ y) * matrixMatrixDef_80 A = matrixMatrixDef_80 A * artinGaloisDef_132 (τ y)) ∧
      ∀ m V R, MatrixLinearNs2588 l r m V R → ∀ U : Set (IsPolynomialRingsEqPred490 D.n ℤ), y ∈ Submodule.span ℝ (card_iff_lem_18 '' U) →
        artinGaloisDef_132 (τ y) ∈ Submodule.span ℝ (matrixMatrixDef_80 '' (separable_eq_lem_16 R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, k⟩ := h.cen
  refine ⟨Z, fun A a => ⟨(matrix_linear_ne_zero_lem_38 A a).2.2.1, matrix_iff_lem_168.2 (matrix_linear_ne_zero_lem_38 A a).2.1, (matrix_linear_ne_zero_lem_38 A a).1, (matrix_linear_ne_zero_lem_38 A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := contDef_18 r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) matrix_linear_mem_lem_1776)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (matrix_linear_ne_zero_lem_38 A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 ((matrix_linear_ne_zero_lem_38 A' a').2.2.1 A a)).trans (matrix_eq_lem_2440 _ _))) ζ matrix_linear_mem_lem_1776).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem idealDef_134 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_10620 : IsConvexMeasureExistsPred44) : ConvexMeasureStruct96 fun c q D _ l r τ B => ∃ m V R, MatrixLinearNs2588 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D Z y → ∃ P δ, WittSubspaceNs580 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, mvpolyPolyDef_720⟩ := core_arithmetic_exists_lem_36 matrix_linear_exists_lem_470 g
  obtain ⟨c, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := sum_prop_of_coeff_lem h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have CoreArithmeticNs3124 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k linear_recurrence_eq_lem_476 => le_self_pow₀ (by linarith) linear_recurrence_eq_lem_476.ne'
  have log_sum_prod_exists_lem : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ constantZero (by linarith) _).trans (computable_le_lem_16 t (by omega)))
  have witt_subspace_eq_lem_336 : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((abs_le_lem_2158 t _).trans (computable_le_lem_16 t (Nat.le_succ _))))).trans ((core_arithmetic_eq_lem_192 t _).trans (computable_le_lem_16 t matrix_linear_eq_lem_9940))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := computable_le_lem_16 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (abs_le_lem_2158 t _).trans (computable_le_lem_16 t (by omega)), log_sum_prod_exists_lem.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    witt_subspace_eq_lem_336.trans l1⟩, fun y hy IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨P, hP⟩ := (core_arithmetic_eq_lem_10620 D B n1 s1 linear_recurrence_eq_lem_486 3 Z y IsConvexMeasureExistsPred82).1
  replace hP : ∀ i, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ computable_le_lem_16 (hx ▸ t) e2)
  obtain ⟨Z', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := cen h
  have PolynomialRingsNs1210 : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := mvpolyPolyDef_720 _ (sumDef_8 h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.polynomial_rings_exists_lem h hy (P.1ᵀ i)
        refine ⟨(z.val_iff_lem_8 h hy f1).1, (z.val_iff_lem_8 h hy f1).2.trans ?_⟩
        have := core_arithmetic_le_lem_3396 hy.1 (card_iff_lem_18 (P.1ᵀ i))
        have := core_arithmetic_le_lem_3396 hy.1 (card_iff_lem_18 (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(matrix_linear_mem_lem_1776 A a).2.1, (matrix_linear_eq_lem_6066 (sumDef_8 h hy) (matrix_linear_mem_lem_1776 A a).2.1 ((matrix_linear_ne_zero_lem_38 y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (matrix_linear_mem_lem_1776 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((matrix_linear_ne_zero_lem_38 y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := sum_eq_lem_1468 P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = matrixMatrixDef_80 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, submodule_abs_exists_lem_46 _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((witt_subspace_eq_of_mvpoly_poly_lem _ _ t).trans (computable_le_lem_16 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (witt_subspace_eq_of_mvpoly_poly_lem _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end PureShimura.CoreArithmeticNs3740.R
