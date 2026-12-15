import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PolynomialRingsNs280
open L (matrix_eq_lem_940 matrix_linear_eq_lem_8980 matrix_eq_lem_1670)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {d d' M n : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ}
theorem matrix_eq_lem_1324 (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem core_arithmetic_eq_lem_9512 (α β : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D' := D) (α * β) y = mvpoly_poly_eq_lem_4 (D := D) α (mvpoly_poly_eq_lem_4 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_ne_zero_lem_240 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem coeff_eq_zero_lem_218 : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (matrix_linear_ne_zero_lem_240 y)).mpr hy⟩
theorem sum_mem_lem_286 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (core_arithmetic_eq_lem_9512 α β y)).mpr (h.2 _ (h'.2 y m))⟩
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
theorem core_arithmetic_eq_lem_18252 (γ δ : matrixLinearDef_768 n) : matrixMatrixDef_106 (γ * δ).1 = matrixMatrixDef_106 γ.1 * matrixMatrixDef_106 δ.1 := matrix_eq_lem_940 γ δ
theorem core_arithmetic_eq_lem_376 (γ : matrixLinearDef_768 n) : (matrixMatrixDef_106 γ.1)⁻¹ = matrixMatrixDef_106 γ⁻¹.1 := inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1
theorem core_arithmetic_eq_lem_4192 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (matrixMatrixDef_106 γ.1) y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_eq_lem_2290 (γ : matrixLinearDef_768 n) : coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem matrix_linear_mem_lem_924 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 γ.1) := by
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.Hom D (matrixMatrixDef_106 γ.1) := fun γ h => ((L.card_abs_eq_lem_4 D M).2 γ (core_arithmetic_iff_lem_334.1 h).1).2.2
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
theorem core_arithmetic_exists_lem_1384 (h : ArtinGaloisNs3002 D D d α) {δ : matrixLinearDef_768 D.n} (u : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ.1 = α⁻¹ * matrixMatrixDef_106 δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := complex_analytic_iff_lem_66.1 h
  have k : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2), ∃ Z : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (1 + (M : ℤ) • Z) = α⁻¹ * matrixMatrixDef_106 δ.1 * α := fun δ u => by
    choose Z IsConvexMeasureExistsPred82 using (core_arithmetic_iff_lem_334.1 u).2
    have e : matrixMatrixDef_106 δ.1 = 1 + ((M : ℚ) * d ^ 2) • matrixMatrixDef_106 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
      rw [← matrix_eq_lem_350]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, matrixMatrixDef_106, map_apply, of_apply, smul_eq_mul] at this ⊢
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

theorem complex_analytic_ne_zero_lem_18 : ArtinGaloisNs3002 D D 1 1 := matrix_iff_lem_14 one_pos
theorem core_arithmetic_mem_lem_966 (h : ArtinGaloisNs3002 D D d α) {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) : mvpoly_poly_eq_lem_4 α y ∈ D.X := h.2.1.2 y m
theorem polynomial_rings_mem_lem_578 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := core_arithmetic_eq_lem_4192 γ y ▸ core_arithmetic_mem_lem_966 (matrix_linear_mem_lem_924 h) m
theorem core_arithmetic_eq_lem_24950 (γ δ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) := by rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, core_arithmetic_eq_lem_18252, core_arithmetic_eq_lem_9512]
theorem core_arithmetic_eq_lem_248 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction 1 y = y := by rw [← core_arithmetic_eq_lem_4192, Units.val_one, matrix_eq_lem_350, matrix_linear_ne_zero_lem_240]
theorem core_arithmetic_exists_lem_264 (h : ArtinGaloisNs3002 D D d α) {δ : matrixLinearDef_768 D.n} (u : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α * matrixMatrixDef_106 δ.1 = matrixMatrixDef_106 γ.1 * α := by
  obtain ⟨γ, m, e⟩ := core_arithmetic_exists_lem_1384 (core_arithmetic_eq_lem_25606 h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (core_arithmetic_eq_lem_13728 h), mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one]⟩
section
variable {A B E : CoreArithmeticNs1920 n ℤ}
theorem artin_galois_eq_lem_6518 : MatrixLinearNs774 M A A := fun _ _ => by simp
theorem matrix_eq_lem_450 (h : MatrixLinearNs774 M A B) : MatrixLinearNs774 M B A := fun i j => by simpa using (h i j).neg_right
theorem core_arithmetic_dvd_lem_168 (h : MatrixLinearNs774 M A B) (h' : MatrixLinearNs774 M B E) : MatrixLinearNs774 M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem core_arithmetic_eq_lem_21510 {M' : ℕ} (l : M' ∣ M) (h : MatrixLinearNs774 M A B) : MatrixLinearNs774 M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem artin_galois_prop_lem_720 {A' B' : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M A B) (h' : MatrixLinearNs774 M A' B') : MatrixLinearNs774 M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem core_arithmetic_mem_lem_414 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) : C.SchemesCurvesNs244 (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => artin_galois_eq_lem_6518⟩
theorem core_arithmetic_mem_lem_16 (h : C.SchemesCurvesNs244 σ y y' u) {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : C.SchemesCurvesNs244 σ y (arithmeticAction γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (core_arithmetic_mem_lem_414 m (C.wf _ _ _ _ h).2.1)
theorem core_arithmetic_exists_lem_1150 {γ : matrixLinearDef_768 D.n} (h : C.SchemesCurvesNs244 σ (arithmeticAction γ y) y' u) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (k : y ∈ D.X) : C.SchemesCurvesNs244 σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (core_arithmetic_mem_lem_414 m k) h
theorem core_arithmetic_exists_lem_518 {y'' u'} (h : C.SchemesCurvesNs244 σ y y' u) (h' : C.SchemesCurvesNs244 σ y y'' u') :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y'' = arithmeticAction γ y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => core_arithmetic_dvd_lem_168 (by simpa only [mul_one, mul_assoc] using artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := u' N)) (matrix_eq_lem_450 (b N n)))
    (artin_galois_prop_lem_720 (c N n) artin_galois_eq_lem_6518)⟩
theorem core_arithmetic_exists_lem_286 (h : C.SchemesCurvesNs244 σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : IsPolynomialRingsEqPred490 D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.SchemesCurvesNs244 σ x x' w ∧ MatrixLinearNs774 M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem core_arithmetic_eq_lem_17568 (h : C.SchemesCurvesNs244 σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : MatrixLinearNs774 M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end PureShimura.PolynomialRingsNs526
