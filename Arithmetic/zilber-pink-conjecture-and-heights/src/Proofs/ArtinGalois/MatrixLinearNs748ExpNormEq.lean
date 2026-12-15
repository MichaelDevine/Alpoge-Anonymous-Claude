import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisNs2550
import Proofs.CoreArithmetic.MatrixLinearNs790TensorLiouvilleEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs790CoreArithmeticEqPart3
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs790TensorLiouvilleEq
import Proofs.MatrixLinear.MatrixLinearNs790CardExists42
import Proofs.CombinatoricsGraph.DCombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs zmodZmodDef)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem exp_norm_eq_lem_42 (t : ℝ) : ‖MatrixLinearNs790.complexAnalyticDef_42 t‖ = 1 := by simp [MatrixLinearNs790.complexAnalyticDef_42, norm_exp]
theorem tensor_liouville_ne_zero_lem_10 (t : ℝ) : MatrixLinearNs790.complexAnalyticDef_42 t ≠ 0 := exp_ne_zero _
theorem exp_norm_eq_lem_52 : MatrixLinearNs790.complexAnalyticDef_42 0 = 1 := by simp [MatrixLinearNs790.complexAnalyticDef_42]
theorem core_arithmetic_eq_of_matrix_lem_796 (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : SchemesCurvesNs116 E y (SchemesCurvesNs116 E z f) = MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E z y / 2) • SchemesCurvesNs116 E (y + z) f :=
  (MatrixLinearNs790.matrix_linear_le_lem_136 ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem artin_galois_lt_lem_932 (N : ℕ) (x y : ι → ℤ) : matrix_linear_exists_lem N (x + y) = matrix_linear_exists_lem N x + matrix_linear_exists_lem N y := funext fun i => by simp [matrix_linear_exists_lem, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_ne_lem_118 {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : matrix_linear_exists_lem (N * M) (N • x) = matrix_linear_exists_lem M x := funext fun i => by
  simp [matrix_linear_exists_lem, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_ne_zero_lem_858 (x : ι → ℤ) : matrix_linear_exists_lem 1 x = artinGaloisDef_98 x := funext fun i => by simp [matrix_linear_exists_lem, artinGaloisDef_98]
omit [Fintype ι] [DecidableEq ι] in
theorem artin_galois_eq_lem_4228 {N : ℕ} (h : 0 < N) (x : ι → ℤ) : matrix_linear_exists_lem N (N • x) = artinGaloisDef_98 x := by rw [← matrix_linear_ne_zero_lem_858, ← matrix_linear_ne_lem_118 h 1, mul_one]
omit [DecidableEq ι] in
theorem artin_galois_eq_lem_4760 {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : IsMatrixExistsPred38 E θ N σ u w c) (a b : ι → ℤ) :
    σ (MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2)) = MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (u *ᵥ a)) (matrix_linear_exists_lem N (u *ᵥ b)) / 2) := by
  simpa only [OptimalSubvarieties.complexAnalyticDef_42, MatrixLinearNs790.complexAnalyticDef_42, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem sum_mem_lem_46 (y : ι → ℝ) (s : ℂ) : SchemesCurvesNs116 E y (s • θ) = s • SchemesCurvesNs116 E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_3244 (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [artinGaloisDef_26, matrix_linear_exists_lem, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, MatrixLinearNs790.complexAnalyticDef_42]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem artin_galois_eq_lem_6888 {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : zmodZmodDef N a = zmodZmodDef N a') (hb : zmodZmodDef N b = zmodZmodDef N b') :
    MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2) = MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a') (matrix_linear_exists_lem N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [matrix_linear_eq_lem_3244, matrix_linear_eq_lem_3244, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = zmodZmodDef N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem matrix_linear_eq_lem_3218 (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ = z • SchemesCurvesNs116 E (matrix_linear_exists_lem N (a + N • l)) θ := by
  have p := MatrixLinearNs790.D.combinatorics_graph_eq_of_matrix_lem_136 E one_pos h l a
  have e := core_arithmetic_eq_of_matrix_lem_796 (E := E) (matrix_linear_exists_lem N a) (artinGaloisDef_98 l) θ
  rw [artin_galois_lt_lem_932, artin_galois_eq_lem_4228 h]
  rw [one_mul, matrix_linear_ne_zero_lem_858] at p
  obtain t | t := T.convex_measure_exists_lem_240 l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, sum_mem_lem_46]; simp⟩

theorem artin_galois_exists_lem_640 (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ p = z * core_arithmetic_eq_lem_154 E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, matrix_linear_mem_lem_1776, e⟩ := matrix_linear_eq_lem_3218 T h a m
  exact ⟨z, c, matrix_linear_mem_lem_1776, fun p => by rw [e, core_arithmetic_eq_lem_154, ← funext hc]; rfl⟩

theorem artin_galois_eq_lem_6438 (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : zmodZmodDef N a = zmodZmodDef N a') :
    SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ = SchemesCurvesNs116 E (matrix_linear_exists_lem N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : SchemesCurvesNs116 E (artinGaloisDef_98 (N • m)) (SchemesCurvesNs116 E (artinGaloisDef_98 (N • m)) θ) = θ := by
    obtain t | t := T.convex_measure_exists_lem_240 (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, sum_mem_lem_46, t]; simp]
  have e1 : artinGaloisDef_98 (N • m) = matrix_linear_exists_lem N (N • N • m) := by rw [← matrix_linear_ne_zero_lem_858, ← matrix_linear_ne_lem_118 h, mul_one]
  have r : ∀ b, MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (N • N • m + N • N • m)) (matrix_linear_exists_lem N b) / 2) = 1 := fun b => by
    rw [artin_galois_eq_lem_6888 h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      matrix_linear_eq_lem_3244, zero_dotProduct, zpow_zero]
  have s : artinGaloisDef_26 E (artinGaloisDef_98 (N • m)) (artinGaloisDef_98 (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [artinGaloisDef_26, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [core_arithmetic_eq_of_matrix_lem_796, s, zero_div, exp_norm_eq_lem_52, one_smul, e1, ← artin_galois_lt_lem_932] at e0
  conv_lhs => rw [← e0, core_arithmetic_eq_of_matrix_lem_796, r, one_smul, ← artin_galois_lt_lem_932]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem artin_galois_eq_lem_6886 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem artin_galois_le_of_sum_lem_10 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, matrix_linear_mem_lem_1776, e⟩ := h i
  rw [e, map_mul, artin_galois_eq_lem_6886 ν n0 matrix_linear_mem_lem_1776, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem artin_galois_ne_zero_lem_50 {κ : Type} [Fintype κ] {x : κ → ℂ} (h : WittSubspaceNs1056 x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ PolynomialRingsNs410 (s • x) := by
  obtain ⟨t, K, _, y, s, s0, sumDef_200, e, -⟩ := h
  refine ⟨fun h => sumDef_200 (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem finrank_card_le_of_galois_lem (k K : AlgClosureLoc10) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end OptimalSubvarieties.MatrixLinearNs748
