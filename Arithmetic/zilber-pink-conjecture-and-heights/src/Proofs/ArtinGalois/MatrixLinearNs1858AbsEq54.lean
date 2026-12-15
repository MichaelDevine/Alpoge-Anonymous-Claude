import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928
import Proofs.MatrixLinear.MatrixLinearNs1858MatrixLinearExists
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1858
open Matrix Finset
open L (MatrixLinearNs2814 matrixDef_210)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86)
open scoped Matrix.Norms.Frobenius

theorem abs_eq_lem_54 {n : ℕ} {L : MatrixMatrixSumStruct n} {R : Type} [CommRing R] {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) (j : ℕ) : MatrixLinearNs2814 L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem sum_eq_lem_2258 (D : PolynomialRingsNs280) {E : CoreArithmeticNs1920 D.n ℤ} {a₀ : IsPolynomialRingsEqPred490 D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, submoduleDef_248 a = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) • a₀ := by
  have k : matrix_linear_mem_lem_2370 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (matrix_linear_mem_lem_2370 D.L ℤ) := rfl
  have b : submoduleDef_248 (fun i => (D.L.c i * E).trace) = matrix_linear_mem_lem_2370 D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.matrix_linear_eq_lem_12614 (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ submoduleDef_248 _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem artin_galois_eq_lem_4962 : IsAnalyticExpEventuallyPred := by
  intro n
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, hw⟩ := deriv_log_eq_lem_2 n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have mvpolyPolySumDef_62 : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) mvpolyPolySumDef_62
  have p : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := val_exists_lem (P := -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y)) p.2
  have tt := L.matrix_linear_eq_lem_4560 p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (matrixDef_210 D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.matrix_linear_eq_lem_8440 p.1).matrix_linear_eq_lem_11628 tt, neg_mul_neg, mul_neg, ← mul_assoc _ (matrix_linear_mem_lem_2370 _ _), L.matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc, ← mul_assoc (matrixDef_210 _ _),
      ← mul_assoc (matrixDef_210 _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, euclid_norm_eq_lem_8 D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [matrixNormSumDef, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.matrix_linear_eq_lem_12614, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', MatrixLinearNs2814 D.L G → G * G' = 1 → φ (matrixDef_210 D.L y * G' * matrixDef_210 D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.matrix_linear_mem_lem_2370 e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (matrixDef_210 _ _), ← mul_assoc (matrixDef_210 _ _), tt, one_mul, mul_assoc])
  have core_arithmetic_iff_lem_206 : ∀ g : MatrixLinearNs1452 D.n, artin_galois_iff_lem_86 g.1 * artin_galois_iff_lem_86 g⁻¹.1 = 1 := fun g => (L.matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 g.mul_inv).trans L.matrix_eq_lem_870)
  have hG : MatrixLinearNs2814 D.L (artin_galois_iff_lem_86 g.1) := L.submodule_abs_mem_lem_16 h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (coreArithmeticDef_224 g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (artin_galois_iff_lem_86 g.1) * (φ (artin_galois_iff_lem_86 g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have mvpolyPolyDef_720 : ∀ x, φ (matrixDef_210 D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [matrixDef_210, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine abelian_heights_eq_lem_3072 mvpolyPolySumDef_62 (J := φ (ad D.L ℝ y)) (by rw [← a1, L.matrix_eq_lem_2460, map_neg]) (mvpolyPolyDef_720 y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.matrix_linear_eq_lem_7480, add_sub_cancel, ← mvpolyPolyDef_720, ← a3 _ _ hG (core_arithmetic_iff_lem_206 g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.matrixDef_210 (core_arithmetic_iff_lem_206 g)]
    rfl
  rw [← hε]
  refine ⟨fun e j tendstoDef_18 => ?_, fun Z ⟨γ, l, e⟩ matrix_linear_le_lem_2338 => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : artin_galois_iff_lem_86 (g ^ j).1 = artin_galois_iff_lem_86 g.1 ^ j := (congrArg artin_galois_iff_lem_86 (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := norm_le_lem_800 ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, matrixNormSumDef, ← a3 _ _ (e2 ▸ abs_eq_lem_54 hG j) (core_arithmetic_iff_lem_206 _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) tendstoDef_18) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have CoreArithmeticNs3124 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at matrix_linear_le_lem_2338
  have linear_recurrence_eq_lem_486 : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ matrix_linear_le_lem_2338
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at linear_recurrence_eq_lem_486
  have val_fld_3528 : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have h_norm_le_hyp_56 : η ≤ η * m := le_mul_of_one_le_right (ε0.trans val_fld_3528) m1
  have h_norm_le_hyp_86 : 0 ≤ η * m := (ε0.trans val_fld_3528).trans h_norm_le_hyp_56
  have h_le_hyp_8664 : η * m ≤ 1 := ((le_mul_of_one_le_left h_norm_le_hyp_86 (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans linear_recurrence_eq_lem_486.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.card_abs_eq_lem_4 D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (artin_galois_iff_lem_86 g.1) = 1 + φ (artin_galois_iff_lem_86 N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (h_norm_le_hyp_56.trans h_le_hyp_8664)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, artin_galois_iff_lem_86])).trans (map_smul _ _ _)))))).smul 3).map _
  have polynomial_rings_not_lem_24 := zmodDef_266 mvpolyPolySumDef_62 gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have convexMeasureDef_106 := pow_eq_zero_of_le nn (prime_norm_eq_zero_of_matrix_lem n1)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := submodule_abs_sum_exists_lem (w := fun k => w k) convexMeasureDef_106 (by simp [polynomial_rings_lt_lem_158]) (by simpa using abelianHeightsDef_260)
  obtain ⟨a₀, ha⟩ := L.matrix_linear_exists_of_matrix_lem_38 D.mem (hw _ (L.matrixDef_478 D.L ℚ) N _ convexMeasureDef_106 rfl (e1 ▸ abs_eq_lem_54 h.1))
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := sum_eq_lem_2258 D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have matrix_linear_eq_lem_9940 := (congrArg (ad D.L ℚ) matrix_linear_eq_lem_13958).trans (L.matrix_linear_eq_zero_lem_1314 _ _)
  rw [← ha] at matrix_linear_eq_lem_9940
  refine ⟨a, matrix_linear_eq_lem_9940 ▸ f1.smul _, matrix_linear_eq_lem_9940 ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using linear_recurrence_eq_lem_228), ?_, fun z => ?_⟩
  · have matrix_linear_eq_lem_662 : φ (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a))) = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (artin_galois_iff_lem_86 N) ^ k := by
      rw [L.matrix_eq_lem_2154, matrix_linear_eq_lem_9940]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (matrix_norm_abs_exists_lem (A := φ (artin_galois_iff_lem_86 N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (artin_galois_iff_lem_86 N))]) (by simp [polynomial_rings_lt_lem_158])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, matrix_linear_eq_lem_662, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) polynomial_rings_not_lem_24 (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) linear_recurrence_eq_lem_486
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show submoduleDef_248 (0 : IsPolynomialRingsEqPred490 D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.sum_eq_zero_lem_176] at matrix_linear_eq_lem_9940
    have := f2 ((smul_eq_zero.1 matrix_linear_eq_lem_9940.symm).resolve_left fun z => L.det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1858
