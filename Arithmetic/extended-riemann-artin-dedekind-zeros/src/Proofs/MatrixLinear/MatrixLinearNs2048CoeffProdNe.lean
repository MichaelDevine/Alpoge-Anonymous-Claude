module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.MatrixLinearNs2048CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1056MvpolyPolyLin
public import Proofs.ArtinGalois.FieldArtinGalois416
public import Proofs.ArtinGalois.FieldWittSubspace960
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace MatrixLinearNs1208

variable {h} {k : ℕ}

theorem coeff_prod_ne_zero_lem (E : h.ArtinGaloisNs1830 k) : (primeZmodPrimeDef E).coeff 0 = ∏ v, E.submoduleZmodDef_2 v 0 1 := by
  simp [primeZmodPrimeDef, coeffAbsSumDef, ConvexMeasureNs2026.matrixMatrixDef_274, coeff_zero_prod]

theorem coeff_ne_zero_lem_16 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) :
    algebraMap (𝓞 L) L ((primeZmodPrimeDef E).coeff 0) ≠ 0 := by
  rw [coeff_prod_ne_zero_lem, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have core_arithmetic_eq_lem_15176 := h₀.2 v
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_zero, mul_one, zero_add] at core_arithmetic_eq_lem_15176
  rw [E.cast v] at core_arithmetic_eq_lem_15176
  simpa only [toF, Matrix.map_apply] using core_arithmetic_eq_lem_15176

theorem coeff_eq_zero_lem_54 (E : h.ArtinGaloisNs1830 k) (b : ℕ) {r m : Fin (artin_galois_le_lem_2990 k b)} (hrm : r < m) : matrix_det_ne_zero_of_lin_indep_lem_4 E b r m = 0 := by
  simp only [matrix_det_ne_zero_of_lin_indep_lem_4, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem coeff_eq_lem_190 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (m : Fin (artin_galois_le_lem_2990 k b)) :
    matrix_det_ne_zero_of_lin_indep_lem_4 E b m m = (primeZmodPrimeDef E).coeff 0 ^ ((artin_galois_le_lem_2990 k b - 1 - m) / k) := by
  simp only [matrix_det_ne_zero_of_lin_indep_lem_4, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem matrix_eq_zero_lem_148 (E : h.ArtinGaloisNs1830 k) (b : ℕ) {r m : Fin (artin_galois_le_lem_2990 k b)} (hrm : r < m) :
    (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, coeff_eq_zero_lem_54 E b hrm, map_zero]

theorem matrix_ne_zero_lem_18 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (b : ℕ) (m : Fin (artin_galois_le_lem_2990 k b)) :
    (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, coeff_eq_lem_190, map_pow]
  exact pow_ne_zero _ (coeff_ne_zero_lem_16 E h₀)

theorem det_ne_zero_of_matrix_lem_20 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem matrix_linear_eq_of_matrix_lem_1120 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W B y j = B j j • y j := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem matrix_linear_eq_lem_216 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : CoreArithmeticNs170.Sub.map (c • t) A = CoreArithmeticNs170.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [PlacedTensorLiouville.convex_measure_eq_lem_5700, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [PlacedTensorLiouville.convex_measure_eq_lem_5700, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem matrix_linear_eq_of_matrix_lem_404 {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    ArtinGaloisNs1896.convexMeasureDef_810 h i (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 B G) = ArtinGaloisNs1896.convexMeasureDef_810 h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [ArtinGaloisNs1896.ArtinGaloisNs244.core_arithmetic_iff_lem_968 hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (ArtinGaloisNs1896.convexMeasureDef_810 h i G).1 := by
        rw [ArtinGaloisNs1896.ArtinGaloisNs244.core_arithmetic_iff_lem_968 hi]
        refine ⟨PlacedTensorLiouville.arithmeticAction h.W.M.W B y, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp hy, fun j hj => ?_, ?_⟩
        · rw [matrix_linear_eq_of_matrix_lem_1120 hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [matrix_linear_eq_of_matrix_lem_1120 hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [ArtinGaloisNs1896.ArtinGaloisNs244.core_arithmetic_iff_lem_968 hi] at hc
      obtain ⟨g, hg, h0, matrix_linear_mem_lem_2216⟩ := hc
      have hg' : g ∈ ((CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 B G).map B).1 := by
        rw [PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_eq_of_matrix_det_lem_78 (det_ne_zero_of_matrix_lem_20 hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := matrix_linear_eq_of_matrix_lem_1120 hB polynomial_rings_le_of_mvpoly_poly_lem_152
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (ArtinGaloisNs1896.convexMeasureDef_810 h i (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 B G)).1 := by
        rw [ArtinGaloisNs1896.ArtinGaloisNs244.core_arithmetic_iff_lem_968 hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := matrix_linear_eq_of_matrix_lem_1120 (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, matrix_linear_mem_lem_2216] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : ArtinGaloisNs1896.coreArithmeticDef_298 h i (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 B G) = ArtinGaloisNs1896.coreArithmeticDef_298 h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold ArtinGaloisNs1896.convexMeasureDef_810
    rw [e]

theorem matrix_det_ne_zero_lem_70 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (b : ℕ) :
    (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L).det ≠ 0 :=
  det_ne_zero_of_matrix_lem_20 (fun _ _ hij => matrix_eq_zero_lem_148 E b hij) (matrix_ne_zero_lem_18 E h₀ b)

theorem matrix_eq_of_sum_lem_12 {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end MatrixLinearNs1208

theorem matrix_inj_prop_lem {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (b : ℕ) :
    Function.Injective (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact MatrixLinearNs1208.matrix_det_ne_zero_lem_70 E h₀ b

theorem matrix_linear_eq_lem_5956 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    ArtinGaloisNs1896.convexMeasureDef_810 h i (polynomialRingsDef_682 h E z b) = ArtinGaloisNs1896.convexMeasureDef_810 h i (artinGaloisDef_1432 h E z b) := by
  unfold polynomialRingsDef_682
  exact MatrixLinearNs1208.matrix_linear_eq_of_matrix_lem_404 _ (fun _ _ hij => MatrixLinearNs1208.matrix_eq_zero_lem_148 E b hij)
    (MatrixLinearNs1208.matrix_ne_zero_lem_18 E h₀ b) _ i

theorem matrix_coeff_le_lem (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.ArtinGaloisNs1830 k), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) * toF Q = (((primeZmodPrimeDef E).coeff 0 : 𝓞 L) : L) ^ artin_galois_le_lem_2990 k b • toF (polynomialRingsDef_2 E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ artin_galois_le_lem_2990 k b := by
  obtain ⟨IsArtinGaloisExistsPred490, h_ne_zero_hyp_174⟩ : ∃ IsArtinGaloisExistsPred490 : ℝ, IsArtinGaloisExistsPred490 = max 1 (H : ℝ) := ⟨_, rfl⟩
  have h_le_hyp_8464 : 1 ≤ IsArtinGaloisExistsPred490 := h_ne_zero_hyp_174 ▸ le_max_left _ _
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℝ, K = CombinatoricsGraphNs1056.IsCoreArithmeticLePred36 IsArtinGaloisExistsPred490 k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * IsArtinGaloisExistsPred490) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [h_step_hyp_26958]
    unfold CombinatoricsGraphNs1056.IsCoreArithmeticLePred36
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E h_log_le_hyp_294 h₀ b
  by_cases abs_eq_lem_1206 : k = 0 ∨ b = 0
  · have he : artin_galois_le_lem_2990 k b = 0 := by
      rcases abs_eq_lem_1206 with rfl | rfl <;> simp [artin_galois_le_lem_2990]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at abs_eq_lem_1206
  obtain ⟨core_arithmetic_exists_lem_758, polynomial_rings_eq_lem_496⟩ := abs_eq_lem_1206
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr core_arithmetic_exists_lem_758
  have he1 : 1 ≤ artin_galois_le_lem_2990 k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero core_arithmetic_exists_lem_758)) (Nat.pos_of_ne_zero polynomial_rings_eq_lem_496)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v i j, CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem (E.submoduleZmodDef_2 v i j) ≤ IsArtinGaloisExistsPred490 := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr h_log_le_hyp_294).trans (h_ne_zero_hyp_174 ▸ le_max_right _ _))
  have h_step_hyp_50862 : primeZmodPrimeDef E = ∏ v ∈ Finset.univ, (C (E.submoduleZmodDef_2 v 0 0) * X + C (E.submoduleZmodDef_2 v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : primeZmodPrimeDef E = C ((primeZmodPrimeDef E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((primeZmodPrimeDef E).coeff (l + 1)) * X ^ l := by
    refine CombinatoricsGraphNs1056.coeff_sum_mem_of_nat_deg_lem_12 ?_
    have := CombinatoricsGraphNs1056.card_nat_deg_prod_le_lem_2 (Finset.univ : Finset (Fin k)) (fun v => E.submoduleZmodDef_2 v 0 0)
      (fun v => E.submoduleZmodDef_2 v 0 1)
    rw [hcard] at this
    rw [h_step_hyp_50862]
    exact this
  have hK : ∀ a' b' : 𝓞 L, CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem a' ≤ IsArtinGaloisExistsPred490 → CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem b' ≤ IsArtinGaloisExistsPred490 →
      CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem ((primeZmodPrimeDef E).coeff 0) * CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem a' + CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem b' *
        (CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem ((primeZmodPrimeDef E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem ((primeZmodPrimeDef E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := CombinatoricsGraphNs1056.submodule_le_of_witt_mvpoly_lem (Finset.univ : Finset (Fin k)) (fun v => E.submoduleZmodDef_2 v 0 0) (fun v => E.submoduleZmodDef_2 v 0 1)
      (by linarith) (fun v _ => supp_coeff_le_of_mvpoly_poly_lem_80 v 0 0) (fun v _ => supp_coeff_le_of_mvpoly_poly_lem_80 v 0 1) ha hb
    rw [hcard, ← h_step_hyp_26958] at this
    exact this
  have hπ : CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem ((primeZmodPrimeDef E).coeff 0) ≤ (2 * IsArtinGaloisExistsPred490) ^ k := by
    have := CombinatoricsGraphNs1056.card_coeff_prod_le_lem_8 (Finset.univ : Finset (Fin k)) (fun v => E.submoduleZmodDef_2 v 0 0)
      (fun v => E.submoduleZmodDef_2 v 0 1) (by linarith) (fun v _ => supp_coeff_le_of_mvpoly_poly_lem_80 v 0 0) (fun v _ => supp_coeff_le_of_mvpoly_poly_lem_80 v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((primeZmodPrimeDef E).coeff 0) ^ (artin_galois_le_lem_2990 k b - 1) * (coeffAbsSumDef E p.1 ^ (p.2 : ℕ) * artinGaloisDef_1036 E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, coeffAbsSumDef E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (artin_galois_le_lem_2990 k b - 1 + 1), C (q m) * CombinatoricsGraphNs1056.matrix_linear_eq_of_mvpoly_poly_lem (primeZmodPrimeDef E) k (artin_galois_le_lem_2990 k b - 1) m ∧
      ∑ m ∈ Finset.range (artin_galois_le_lem_2990 k b - 1 + 1), CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem (q m) ≤ K ^ (artin_galois_le_lem_2990 k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (CombinatoricsGraphNs1056.artin_galois_eventually_lem_120 (P := primeZmodPrimeDef E) (k := k) ((primeZmodPrimeDef E).coeff 0)).combinatorics_graph_prop_lem_1104 hk hP
      (E.submoduleZmodDef_2 v 0 0) (E.submoduleZmodDef_2 v 0 1) (hK _ _ (supp_coeff_le_of_mvpoly_poly_lem_80 v 0 0) (supp_coeff_le_of_mvpoly_poly_lem_80 v 0 1)) (i : ℕ)
    have r2 := r1.combinatorics_graph_prop_lem_1104 hk hP (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) (hK _ _ (supp_coeff_le_of_mvpoly_poly_lem_80 v 1 0) (supp_coeff_le_of_mvpoly_poly_lem_80 v 1 1))
      (2 * b - 1 - i)
    have matrix_linear_le_lem_238 := r2.abelian_heights_eq_lem_2182 hk hP (Finset.univ.erase v) (fun v' => E.submoduleZmodDef_2 v' 0 0) (fun v' => E.submoduleZmodDef_2 v' 0 1)
      (fun v' _ => hK _ _ (supp_coeff_le_of_mvpoly_poly_lem_80 v' 0 0) (supp_coeff_le_of_mvpoly_poly_lem_80 v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at matrix_linear_le_lem_238
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = artin_galois_le_lem_2990 k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [artin_galois_le_lem_2990, Nat.add_sub_cancel, e]
      omega
    rw [hD] at matrix_linear_le_lem_238
    obtain ⟨q, hq, hqb⟩ := matrix_linear_le_lem_238
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [coeffAbsSumDef, artinGaloisDef_1036, ConvexMeasureNs2026.matrixMatrixDef_274, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (artin_galois_le_lem_2990 k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (artin_galois_le_lem_2990 k b), matrix_det_ne_zero_of_lin_indep_lem_4 E b r m * ((primeZmodPrimeDef E).coeff 0 * q p m) =
        (primeZmodPrimeDef E).coeff 0 ^ artin_galois_le_lem_2990 k b * polynomialRingsDef_2 E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (artin_galois_le_lem_2990 k b), matrix_det_ne_zero_of_lin_indep_lem_4 E b r m * ((primeZmodPrimeDef E).coeff 0 * q p m) =
        (primeZmodPrimeDef E).coeff 0 * ∑ m ∈ Finset.range (artin_galois_le_lem_2990 k b),
          q p m * (CombinatoricsGraphNs1056.matrix_linear_eq_of_mvpoly_poly_lem (primeZmodPrimeDef E) k (artin_galois_le_lem_2990 k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (primeZmodPrimeDef E).coeff 0 *
        (q p m * (CombinatoricsGraphNs1056.matrix_linear_eq_of_mvpoly_poly_lem (primeZmodPrimeDef E) k (artin_galois_le_lem_2990 k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [matrix_det_ne_zero_of_lin_indep_lem_4, CombinatoricsGraphNs1056.matrix_linear_eq_of_mvpoly_poly_lem]
      ring
    have h3 : (primeZmodPrimeDef E).coeff 0 ^ artin_galois_le_lem_2990 k b = (primeZmodPrimeDef E).coeff 0 * (primeZmodPrimeDef E).coeff 0 ^ (artin_galois_le_lem_2990 k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [polynomialRingsDef_2]
    ring
  refine ⟨fun r p => (primeZmodPrimeDef E).coeff 0 * q p r, ?_, ?_⟩
  · have M := MatrixLinearNs1208.matrix_eq_of_sum_lem_12 (matrix_det_ne_zero_of_lin_indep_lem_4 E b) (fun r p => (primeZmodPrimeDef E).coeff 0 * q p r) _ (polynomialRingsDef_2 E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have polynomial_rings_eq_lem_774 : CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem (q p r) ≤ K ^ (artin_galois_le_lem_2990 k b - 1) :=
      (Finset.single_le_sum (fun m _ => CombinatoricsGraphNs1056.log_height_le_lem_84 (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * IsArtinGaloisExistsPred490) ^ k ≤ max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) := le_max_right _ _
    have hM : K ^ (artin_galois_le_lem_2990 k b - 1) ≤ max 1 K ^ (artin_galois_le_lem_2990 k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) ≤ max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) ^ artin_galois_le_lem_2990 k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (artin_galois_le_lem_2990 k b - 1) ≤ max 1 K ^ artin_galois_le_lem_2990 k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have h_ne_zero_hyp_1368 : 0 ≤ max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) ^ artin_galois_le_lem_2990 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have prop_fld_1538 : 0 ≤ max 1 K ^ artin_galois_le_lem_2990 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((primeZmodPrimeDef E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem ((primeZmodPrimeDef E).coeff 0) * CombinatoricsGraphNs1056.mvpoly_poly_lin_indep_le_lem (q p r) := CombinatoricsGraphNs1056.has_sum_eq_lem_32 _ _
      _ ≤ (2 * IsArtinGaloisExistsPred490) ^ k * K ^ (artin_galois_le_lem_2990 k b - 1) := mul_le_mul hπ polynomial_rings_eq_lem_774 (CombinatoricsGraphNs1056.log_height_le_lem_84 _) hp
      _ ≤ max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) ^ artin_galois_le_lem_2990 k b * max 1 K ^ artin_galois_le_lem_2990 k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) h_ne_zero_hyp_1368
      _ = (max 1 ((2 * IsArtinGaloisExistsPred490) ^ k) * max 1 K) ^ artin_galois_le_lem_2990 k b := (mul_pow _ _ _).symm

theorem matrix_linear_eq_of_matrix_lem_380 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) * toF Q = c • toF (polynomialRingsDef_2 E b)) :
    CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h z b) = polynomialRingsDef_682 h E z b := by
  have diff_det_eq_of_matrix_lem_6 := MatrixLinearNs1208.matrix_det_ne_zero_lem_70 E h₀ b
  replace hQ : (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) * toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) = c • toF (polynomialRingsDef_2 E b) := hQ
  unfold polynomialRingsDef_682
  rw [artin_galois_eq_lem_2170, PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_eq_of_matrix_det_lem_8 diff_det_eq_of_matrix_lem_6, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  have hPb : (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) * toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, MatrixLinearNs1208.matrix_linear_eq_lem_216 (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6)).symm

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
