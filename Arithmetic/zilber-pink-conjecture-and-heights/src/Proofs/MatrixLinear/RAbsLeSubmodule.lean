import Proofs.MatrixLinear.RDerivNormEventuallyPart2
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.PolynomialRingsNs1986PolynomialRingsLe
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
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
theorem abs_le_of_submodule_lem_2 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (g : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ absDef_314 g, ∀ (𝒜 : Set (AbelianHeightsNs14 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, PolynomialRingsNs660 (matrixMatrixDef_80 A) ∧ val_iff_lem_8 (artinGaloisDef_132 σ) (matrixMatrixDef_80 A) ≤ ν) → artinGaloisDef_132 σ ∈ Submodule.span ℝ (matrixMatrixDef_80 '' 𝒜) → ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
      (∀ i j, |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, PolynomialRingsNs660 A → ∀ i j, (matrixMatrixDef_80 δ.1 * A * matrixMatrixDef_80 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * val_iff_lem_8 (artinGaloisDef_132 σ) A := by
  obtain ⟨c, hc, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨a, ha, H⟩ := PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1986.witt_subspace_eq_lem_3180 MatrixLinearNs2372.combinatorics_graph_eq_lem_1990 g hc
  obtain ⟨b, hb, H'⟩ := PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1986.idealDef_4 MatrixLinearNs2372.tensor_liouville_eq_lem_446 g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := PureShimuraBounds.CoreArithmeticNs3752.artin_galois_le_lem_1452 (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨ArtinGaloisNs1956, ArtinGaloisNs2232, ArtinGaloisNs1226, ArtinGaloisNs2846⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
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
variable (h : ConvexMeasureNs1758 D l r τ B q) {m : ℕ} {V : CoreArithmeticNs1920 D.n ℤ} {R : Fin D.n → AbelianHeightsNs14 g ℤ}
include h
omit h
theorem matrix_linear_exists_lem_476 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_10620 : MatrixLinearNs1074) : IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c q D _ l r τ B => ∃ m V R, MatrixLinearNs2588 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D Z y → ∃ P δ, WittSubspaceNs580 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, mvpolyPolyDef_720⟩ := abs_le_of_submodule_lem_2 matrix_linear_exists_lem_470 g
  obtain ⟨c, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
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
