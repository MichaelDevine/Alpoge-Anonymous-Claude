import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.LinearRecurrence.CoreArithmeticNs1734CoreArithmeticEq
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.K
open Matrix PolynomialRingsNs280 Filter
open L (matrix_eq_lem_940 matrix_linear_eq_lem_8980 matrix_eq_lem_1670)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {p d d' M n : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {a b k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {q : primeDef_186 p}
theorem artin_galois_iff_lem_806 {α : CoreArithmeticNs1920 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem complex_analytic_iff_lem_66 : ArtinGaloisNs3002 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, matrixMatrixDef_106 A = (d : ℚ) • α) ∧
    ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨artin_galois_iff_lem_806.2 h4 i j, artin_galois_iff_lem_806.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, artin_galois_iff_lem_806.1 fun i j => (h4 i j).1, artin_galois_iff_lem_806.1 fun i j => (h4 j i).2⟩
theorem core_arithmetic_eq_lem_13728 (h : ArtinGaloisNs3002 D D d α) : α * α⁻¹ = 1 := (complex_analytic_iff_lem_66.1 h).2.1
theorem core_arithmetic_eq_lem_21856 (h : ArtinGaloisNs3002 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (core_arithmetic_eq_lem_13728 h)
theorem core_arithmetic_eq_lem_25606 (h : ArtinGaloisNs3002 D D d α) : ArtinGaloisNs3002 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := complex_analytic_iff_lem_66.1 h
  exact ⟨h0, h3, _, h2, h1, core_arithmetic_eq_lem_21856 h, fun i j => ⟨artin_galois_iff_lem_806.2 h5 i j, artin_galois_iff_lem_806.2 h4 j i⟩⟩
theorem complex_analytic_prop_lem_10 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) : ArtinGaloisNs3002 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204, ⟨A', artin_galois_eq_lem_10278⟩, B', artin_galois_eq_lem_1364⟩ := complex_analytic_iff_lem_66.1 h'
  rw [complex_analytic_iff_lem_66, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 matrixLinearDef_936, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], sum_mem_lem_286 h2 g2, sum_mem_lem_286 coreArithmeticDef_2204 h3,
    ⟨A * A', by rw [matrix_eq_lem_1324, h4, artin_galois_eq_lem_10278, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [matrix_eq_lem_1324, h5, artin_galois_eq_lem_1364, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem matrix_iff_lem_14 (h : 0 < d) : ArtinGaloisNs3002 D D d 1 := ⟨h, coeff_eq_zero_lem_218, 1, coeff_eq_zero_lem_218, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem core_arithmetic_iff_lem_334 {γ : matrixLinearDef_768 D.n} : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ MatrixLinearNs774 M γ.1 1 := (L.card_abs_eq_lem_4 D M).1 γ
theorem core_arithmetic_eq_lem_18252 (γ δ : matrixLinearDef_768 n) : submoduleDef_162 (γ * δ) = submoduleDef_162 γ * submoduleDef_162 δ := matrix_eq_lem_940 γ δ
theorem core_arithmetic_eq_lem_376 (γ : matrixLinearDef_768 n) : (submoduleDef_162 γ)⁻¹ = submoduleDef_162 γ⁻¹ := inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1
theorem core_arithmetic_eq_lem_4192 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_eq_lem_2290 (γ : matrixLinearDef_768 n) : coeff_deg_sum_mem_lem (submoduleDef_162 γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem matrix_linear_mem_lem_924 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ArtinGaloisNs3002 D D 1 (submoduleDef_162 γ) := by
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.Hom D (submoduleDef_162 γ) := fun γ h => ((L.card_abs_eq_lem_4 D M).2 γ (core_arithmetic_iff_lem_334.1 h).1).2.2
  rw [complex_analytic_iff_lem_66, core_arithmetic_eq_lem_376, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (matrix_linear_eq_lem_8980 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem core_arithmetic_le_lem_6248 {M' : ℕ} (h : M ∣ M') : D.core_arithmetic_eq_of_matrix_lem_476 M' ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := fun _ u =>
  core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((core_arithmetic_iff_lem_334.1 u).2 i j)⟩
theorem matrix_eq_lem_362 : Function.Injective (matrixMatrixDef_106 : CoreArithmeticNs1920 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrix_eq_lem_350 : matrixMatrixDef_106 (1 : CoreArithmeticNs1920 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem artin_galois_eq_lem_3544 (h : ArtinGaloisNs3002 D D d α) {A B : CoreArithmeticNs1920 D.n ℤ} (e : matrixMatrixDef_106 A = α) (e' : matrixMatrixDef_106 B = α⁻¹) : ∃ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 h
  have i : A * B = 1 := matrix_eq_lem_362 (by rw [matrix_eq_lem_1324, e, e', h1, matrix_eq_lem_350])
  let γ : matrixLinearDef_768 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction γ y = mvpoly_poly_eq_lem_4 α y := fun y => e ▸ (core_arithmetic_eq_lem_4192 γ y).symm
  have z : ∀ x, matrixMatrixDef_106 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) := fun x => by
    ext i j; simp [matrixMatrixDef_106, ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => matrix_eq_lem_362 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((core_arithmetic_eq_lem_9512 _ _ y).symm.trans (by rw [h1, matrix_linear_ne_zero_lem_240]))⟩⟩, rfl⟩
  rw [matrix_eq_lem_1324, matrix_eq_lem_1324, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem core_arithmetic_exists_lem_1384 (h : ArtinGaloisNs3002 D D d α) {δ : matrixLinearDef_768 D.n} (u : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ = α⁻¹ * submoduleDef_162 δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := complex_analytic_iff_lem_66.1 h
  have k : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2), ∃ Z : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (1 + (M : ℤ) • Z) = α⁻¹ * submoduleDef_162 δ * α := fun δ u => by
    choose Z IsConvexMeasureExistsPred82 using (core_arithmetic_iff_lem_334.1 u).2
    have e : submoduleDef_162 δ = 1 + ((M : ℚ) * d ^ 2) • matrixMatrixDef_106 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
      rw [← matrix_eq_lem_350]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submoduleDef_162, matrixMatrixDef_106, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, core_arithmetic_eq_lem_21856 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (matrixMatrixDef_106 B * matrixMatrixDef_106 (of Z) * matrixMatrixDef_106 A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := artin_galois_eq_lem_3544 (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 h) (matrix_linear_mem_lem_924 u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, core_arithmetic_eq_lem_376, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, core_arithmetic_iff_lem_334.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg matrixMatrixDef_106 g2).trans e⟩
theorem core_arithmetic_eq_lem_19198 (h : ArtinGaloisNs3002 D D d α) : matrix_linear_prop_lem_860 p α * matrix_linear_prop_lem_860 p α⁻¹ = 1 := by rw [← matrix_eq_lem_1392, core_arithmetic_eq_lem_13728 h, convex_measure_eq_lem_3208]
theorem core_arithmetic_eq_lem_19636 (h : ArtinGaloisNs3002 D D d α) : matrix_linear_prop_lem_860 p α⁻¹ * matrix_linear_prop_lem_860 p α = 1 := mul_eq_one_comm.1 (core_arithmetic_eq_lem_19198 h)
theorem norm_lt_lem_98 (h : ArtinGaloisNs3002 D D d α) : (matrix_linear_prop_lem_860 p α)⁻¹ = matrix_linear_prop_lem_860 p α⁻¹ := inv_eq_right_inv (core_arithmetic_eq_lem_19198 h)
theorem core_arithmetic_lt_lem_222 (q : primeDef_186 p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem norm_eq_lem_102 (h : ArtinGaloisNs3002 D D d α) : CoreArithmeticNs816 q ‖(d : ℚ_[q.1.1])‖⁻¹ (matrix_linear_prop_lem_860 p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := complex_analytic_iff_lem_66.1 h
  have := core_arithmetic_eq_lem_18032 (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (core_arithmetic_lt_lem_222 q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem core_arithmetic_iff_lem_468 : IsNormLePred52 1 a 0 ↔ ∀ q, CoreArithmeticNs816 q 1 a := by simp only [norm_le_lem_270, sub_zero, Nat.cast_one, norm_one]
theorem core_arithmetic_prop_lem_1190 {a' b' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {r : ℝ} (h : CoreArithmeticNs816 q r (a - b)) (abelianHeightsDef_526 : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : CoreArithmeticNs816 q 1 a') (i' : CoreArithmeticNs816 q 1 b') : CoreArithmeticNs816 q r (a' - b') := by
  have := (i.mul h.symm one_pos.le abelianHeightsDef_526).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem matrix_eq_of_prime_lem_30 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hp : p.Prime) : IsNormLePred52 M (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) 1 := by
  choose Z IsConvexMeasureExistsPred82 using (core_arithmetic_iff_lem_334.1 h).2
  rw [← convex_measure_eq_lem_3208, ← matrix_eq_lem_350]
  exact core_arithmetic_eq_of_prime_lem_62 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, submoduleDef_162, matrixMatrixDef_106, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem core_arithmetic_eq_of_prime_lem_4 (hp : p.Prime) (q : primeDef_186 p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem convexMeasureDef_2 (hp : p.Prime) (u : ℕ → CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → IsNormLePred52 M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → IsNormLePred52 M (u M) a := by
  have k : ∀ i j (q : primeDef_186 p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (core_arithmetic_eq_of_prime_lem_4 hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (core_arithmetic_lt_lem_222 q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (core_arithmetic_eq_of_prime_lem_4 hp q m)
    exact (norm_le_lem_270.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((norm_le_lem_270.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem poly_tot_deg_mem_of_mvpoly_lem (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : primeDef_186 p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, polynomial_rings_exists_of_coeff_lem_6 hp, one_pow, one_mul]⟩

variable (D p) in
def ConvexMeasureGenNs : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsNormLePred52 M (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) k}
theorem core_arithmetic_mem_lem_976 (γ : matrixLinearDef_768 n) : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) := core_arithmetic_eq_lem_18032 γ.1
theorem matrix_linear_mem_of_mvpoly_poly_lem_196 (h : k ∈ ConvexMeasureGenNs D p) : CoreArithmeticNs816 q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (norm_le_lem_270.1 e q).symm.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 1) (core_arithmetic_mem_lem_976 γ)
theorem core_arithmetic_mem_lem_1154 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : matrix_linear_prop_lem_860 p (submoduleDef_162 γ) ∈ ConvexMeasureGenNs D p := fun _ _ _ =>
  ⟨γ, h, norm_le_lem_270.2 fun _ => core_arithmetic_le_lem_1774 (norm_nonneg _)⟩
theorem matrix_linear_exists_lem_464 : 1 ∈ ConvexMeasureGenNs D p := by simpa only [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from matrix_eq_lem_1670, convex_measure_eq_lem_3208] using core_arithmetic_mem_lem_1154 (p := p) (D.core_arithmetic_eq_of_matrix_lem_476 3).one_mem
theorem matrix_eq_lem_864 (h : a ∈ ConvexMeasureGenNs D p) (h' : b ∈ ConvexMeasureGenNs D p) : a * b ∈ ConvexMeasureGenNs D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, norm_le_lem_270.2 fun q => by
    rw [core_arithmetic_eq_lem_18252, matrix_eq_lem_1392]; exact (norm_le_lem_270.1 e q).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 e' q) (norm_nonneg _) (core_arithmetic_mem_lem_976 γ) (matrix_linear_mem_of_mvpoly_poly_lem_196 h')⟩
theorem core_arithmetic_mem_lem_922 (h : k ∈ ConvexMeasureGenNs D p) : k ∈ MatrixLinearNs806 D p := ⟨1, 1, k, complex_analytic_ne_zero_lem_18, by rw [convex_measure_eq_lem_3208, one_mul], h⟩
theorem prime_mem_lem_40 (h : ArtinGaloisNs3002 D D d α) : matrix_linear_prop_lem_860 p α ∈ MatrixLinearNs806 D p := ⟨d, α, 1, h, (mul_one _).symm, matrix_linear_exists_lem_464⟩
variable [Fact p.Prime]
theorem combinatorics_graph_prop_lem_2 : p.Prime := Fact.out
theorem artin_galois_mem_of_mvpoly_poly_lem_82 (h : ArtinGaloisNs3002 D D d α) (u : k ∈ ConvexMeasureGenNs D p) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ k' ∈ ConvexMeasureGenNs D p, k * matrix_linear_prop_lem_860 p α = matrix_linear_prop_lem_860 p (submoduleDef_162 γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, f γ.1 = r ∧ IsNormLePred52 M (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) k := by
    by_contra! z
    choose m m0 polynomial_rings_eq_of_matrix_lem_166 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => polynomial_rings_eq_of_matrix_lem_166 r)
    exact z _ γ v rfl (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 e q).mono (ideal_dvd_lem_2 q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, supp_coeff_eq_lem_16, -, deriv_norm_integral_le_lem_2⟩ := poly_tot_deg_mem_of_mvpoly_lem (p := p) combinatorics_graph_prop_lem_2 h.1
  refine ⟨γ, v, matrix_linear_prop_lem_860 p α⁻¹ * (matrix_linear_prop_lem_860 p (submoduleDef_162 γ⁻¹) * k) * matrix_linear_prop_lem_860 p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392, mul_assoc _ α, core_arithmetic_eq_lem_13728 h, mul_one, ← core_arithmetic_eq_lem_376, core_arithmetic_eq_lem_13728 (matrix_linear_mem_lem_924 v), convex_measure_eq_lem_3208,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (supp_coeff_eq_lem_16.pow_left 2))
  obtain ⟨γ', v', g⟩ := core_arithmetic_exists_lem_1384 h (M := 3) (δ := γ⁻¹ * δ) (core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', norm_le_lem_270.2 fun q => ?_⟩
  rw [g, matrix_eq_lem_1392, matrix_eq_lem_1392, core_arithmetic_eq_lem_18252, matrix_eq_lem_1392, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (core_arithmetic_lt_lem_222 q h.1).ne'
  exact (((norm_eq_lem_102 (core_arithmetic_eq_lem_25606 h)).mul ((core_arithmetic_mem_lem_976 γ⁻¹).mul (norm_le_lem_270.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (norm_eq_lem_102 h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, deriv_norm_integral_le_lem_2]; field_simp))
theorem core_arithmetic_mem_lem_1212 (h : a ∈ MatrixLinearNs806 D p) (h' : b ∈ MatrixLinearNs806 D p) : a * b ∈ MatrixLinearNs806 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := artin_galois_mem_of_mvpoly_poly_lem_82 g1 h2
  exact ⟨_, _, _, complex_analytic_prop_lem_10 h1 (complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 v) g1), by rw [mul_assoc, ← mul_assoc k, e, matrix_eq_lem_1392 α, mul_assoc, mul_assoc], matrix_eq_lem_864 w g2⟩
theorem core_arithmetic_mem_lem_518 (h : k ∈ matrix_linear_exists_lem_1216 D p M) : CoreArithmeticNs816 q 1 k := (norm_le_lem_270.1 h.2.1 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q M) matrix_linear_mem_lem_1998
theorem core_arithmetic_mem_lem_1244 : 1 ∈ matrix_linear_exists_lem_1216 D p M := ⟨core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, norm_le_lem_270.2 fun _ => core_arithmetic_le_lem_1774 (norm_nonneg _), core_arithmetic_iff_lem_468.2 fun _ => by
  rw [_root_.inv_one]; exact matrix_linear_mem_lem_1998⟩
theorem matrix_mem_lem_130 (h : a ∈ matrix_linear_exists_lem_1216 D p M) (h' : b ∈ matrix_linear_exists_lem_1216 D p M) : a * b ∈ matrix_linear_exists_lem_1216 D p M :=
  ⟨core_arithmetic_mem_lem_1212 h.1 h'.1, norm_le_lem_270.2 fun q => by
    simpa only [mul_one] using (norm_le_lem_270.1 h.2.1 q).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 h'.2.1 q) (norm_nonneg _) (core_arithmetic_mem_lem_518 h) matrix_linear_mem_lem_1998,
    core_arithmetic_iff_lem_468.2 fun q => by rw [Matrix.mul_inv_rev]; exact (core_arithmetic_iff_lem_468.1 h'.2.2 q).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_iff_lem_468.1 h.2.2 q)⟩
theorem coprime_lt_lem_4 {j : ℕ} (h : ArtinGaloisNs3002 D D (p ^ j) β) (e : CoreArithmeticNs3762.Eqv p 3 β 1) : matrix_linear_prop_lem_860 p β ∈ matrix_linear_exists_lem_1216 D p 3 :=
  ⟨prime_mem_lem_40 h, by rw [← convex_measure_eq_lem_3208]; exact core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 e, core_arithmetic_iff_lem_468.2 fun q => by
    rw [norm_lt_lem_98 h]; exact (norm_eq_lem_102 (core_arithmetic_eq_lem_25606 h)).mono (by rw [Nat.cast_pow, norm_pow, polynomial_rings_exists_of_coeff_lem_6 combinatorics_graph_prop_lem_2, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem matrix_linear_eq_lem_12938 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three combinatorics_graph_prop_lem_2).2 h3.ne
theorem core_arithmetic_exists_lem_890 (h : k ∈ ConvexMeasureGenNs D p) : ∃ k' ∈ ConvexMeasureGenNs D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : matrixLinearDef_768 D.n, matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * matrix_linear_prop_lem_860 p (submoduleDef_162 γ⁻¹) = 1 := fun γ => by
    rw [← matrix_eq_lem_1392, show submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1, convex_measure_eq_lem_3208]
  obtain ⟨k', e'⟩ := convexMeasureDef_2 combinatorics_graph_prop_lem_2 (fun M => matrix_linear_prop_lem_860 p (submoduleDef_162 (γ M)⁻¹)) fun M M' m c l => norm_le_lem_270.2 fun q =>
    core_arithmetic_prop_lem_1190 ((norm_le_lem_270.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((norm_le_lem_270.1 (e M' m c) q).symm.mono
      (ideal_dvd_lem_2 q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (core_arithmetic_mem_lem_976 _) (core_arithmetic_mem_lem_976 _)
  have w : k' ∈ ConvexMeasureGenNs D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => norm_le_lem_270.2 fun q => i (γ M) ▸ (norm_le_lem_270.1 (e M l.1 l.2.2) q).matrix_det_eq_zero_lem_2
    (norm_le_lem_270.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (core_arithmetic_mem_lem_976 _) (matrix_linear_mem_of_mvpoly_poly_lem_196 w)).symm⟩
theorem core_arithmetic_mem_lem_744 (h : k ∈ ConvexMeasureGenNs D p) : k ∈ matrix_linear_exists_lem_1216 D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (matrix_linear_eq_lem_12938 h3); let ⟨_, w, i⟩ := core_arithmetic_exists_lem_890 h3 h
  ⟨core_arithmetic_mem_lem_922 h, norm_le_lem_270.2 fun q => (norm_le_lem_270.1 e q).symm.trans (norm_le_lem_270.1 (matrix_eq_of_prime_lem_30 u combinatorics_graph_prop_lem_2) q), core_arithmetic_iff_lem_468.2 fun _ => inv_eq_right_inv i ▸ matrix_linear_mem_of_mvpoly_poly_lem_196 w⟩
theorem core_arithmetic_mem_lem_938 (h : a ∈ MatrixLinearNs806 D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ MatrixLinearNs806 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := core_arithmetic_exists_lem_890 h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, norm_lt_lem_98 h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, core_arithmetic_eq_lem_19198 h1], core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_922 w) (prime_mem_lem_40 (core_arithmetic_eq_lem_25606 h1))⟩
theorem core_arithmetic_mem_lem_406 (h : a ∈ MatrixLinearNs806 D p) : a * a⁻¹ = 1 := (core_arithmetic_mem_lem_938 h3 h).1
theorem core_arithmetic_mem_lem_1310 (h : a ∈ MatrixLinearNs806 D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (core_arithmetic_mem_lem_406 h3 h)
theorem coprime_exists_lem_14 (h : k ∈ matrix_linear_exists_lem_1216 D p M) : k⁻¹ ∈ matrix_linear_exists_lem_1216 D p M :=
  ⟨(core_arithmetic_mem_lem_938 h3 h.1).2, norm_le_lem_270.2 fun q => core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 h.2.1 q) (norm_nonneg _) (core_arithmetic_mem_lem_1310 h3 h.1) (mul_one 1) (core_arithmetic_iff_lem_468.1 h.2.2 q) matrix_linear_mem_lem_1998,
    core_arithmetic_iff_lem_468.2 fun _ => (inv_eq_left_inv (core_arithmetic_mem_lem_406 h3 h.1)).symm ▸ core_arithmetic_mem_lem_518 h⟩
theorem sum_exists_of_lin_indep_lem (v : IsCoprimeExistsPred10 D p) (h : a ∈ MatrixLinearNs806 D p) : ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ matrix_linear_prop_lem_860 p α * a ∈ matrix_linear_exists_lem_1216 D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, coreArithmeticDef_2204, rfl⟩ := v d α h1
  exact ⟨d', _, c, core_arithmetic_eq_lem_25606 g1, by
    rw [matrix_eq_lem_1392, ← mul_assoc, ← mul_assoc, core_arithmetic_eq_lem_19636 g1, one_mul]; exact matrix_mem_lem_130 (coprime_lt_lem_4 g2 coreArithmeticDef_2204) (core_arithmetic_mem_lem_744 h3 h2)⟩
omit h3 in
theorem artin_galois_le_lem_2804 (h : ArtinGaloisNs3002 D D d α) (c : d.Coprime p) (m : 0 < M) (polynomial_rings_eq_of_matrix_lem_166 : M.Coprime p) (u : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p M) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = submoduleDef_162 γ := by
  have k : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∃ A, matrixMatrixDef_106 A = (d : ℚ) • α) → (∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) → ∃ A, matrixMatrixDef_106 A = α := fun α e i => by
    have := artin_galois_iff_lem_806 (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact norm_lt_lem_68 (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => core_arithmetic_mem_lem_518 u
  obtain ⟨B, e'⟩ := k _ h5 fun q => norm_lt_lem_98 (p := p) h ▸ core_arithmetic_iff_lem_468.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := artin_galois_eq_lem_3544 h e e'
  exact ⟨γ, core_arithmetic_iff_lem_334.2 ⟨g, combinatorics_graph_eq_of_coprime_lem_2 m polynomial_rings_eq_of_matrix_lem_166 (by rw [e, matrix_eq_lem_350, convex_measure_eq_lem_3208]; exact u.2.1)⟩, e.symm⟩

end PureShimura.CoreArithmeticNs1734.K
