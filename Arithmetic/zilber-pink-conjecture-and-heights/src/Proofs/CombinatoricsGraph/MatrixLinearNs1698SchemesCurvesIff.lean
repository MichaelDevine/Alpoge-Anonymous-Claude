import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq200
import Proofs.MatrixLinear.ArtinGaloisNs1838AbsMem412
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
variable {g r : ℕ}

section matrix_linear_le_lem_2338
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem schemes_curves_iff_lem_200 : CoreArithmeticNs3798 X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ MatrixLinearNs1146 X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem CoreArithmeticNs3798.mono (h : CoreArithmeticNs3798 X α) (hX : X ≤ Y) : CoreArithmeticNs3798 Y α :=
  let ⟨D, a, b, c⟩ := schemes_curves_iff_lem_200.1 h; schemes_curves_iff_lem_200.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem CoreArithmeticNs3798.nat_deg_exists_lem_2 (h : CoreArithmeticNs3798 X α) : 0 < X := let ⟨_, a, b, _⟩ := schemes_curves_iff_lem_200.1 h; a.trans_le b
theorem combinatorics_graph_eq_lem_4240 (h : MatrixLinearNs1146 X α) (hX : 0 < X) : CoreArithmeticNs3798 X α := schemes_curves_iff_lem_200.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem combinatorics_graph_le_lem_1200 (c : ℕ) {f : ℕ → ℕ} (h : ArtinGaloisNs1838.Poly f) : ArtinGaloisNs1838.Poly fun N => F c (f N) := (ArtinGaloisNs1838.Poly.const _).mul (h.mul h)
theorem abs_eq_lem_1510 (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem CoreArithmeticNs3798.up (c : ℕ) (h : CoreArithmeticNs3798 X α) : CoreArithmeticNs3798 (F c X) α := h.mono (abs_eq_lem_1510 c X)
theorem CoreArithmeticNs3798.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : CoreArithmeticNs3798 X α) (h' : CoreArithmeticNs3798 X β) :
    CoreArithmeticNs3798 (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := schemes_curves_iff_lem_200.1 h
  obtain ⟨D', a', b', e'⟩ := schemes_curves_iff_lem_200.1 h'
  refine schemes_curves_iff_lem_200.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs3798 X α) : CoreArithmeticNs3798 X (-α) := let ⟨D, a, b, c⟩ := schemes_curves_iff_lem_200.1 h; schemes_curves_iff_lem_200.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.mvpoly_poly_eq_lem_14⟩
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_4 (h : CoreArithmeticNs3798 X α) : CoreArithmeticNs3798 X αᵀ := let ⟨D, a, b, c⟩ := schemes_curves_iff_lem_200.1 h; schemes_curves_iff_lem_200.2 ⟨D, a, b, c.mvpoly_poly_eq_lem_4⟩
theorem CoreArithmeticNs3798.add (c : ℕ) (h : CoreArithmeticNs3798 X α) (h' : CoreArithmeticNs3798 X β) : CoreArithmeticNs3798 (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := schemes_curves_iff_lem_200.1 h
  obtain ⟨D', a', b', e'⟩ := schemes_curves_iff_lem_200.1 h'
  refine schemes_curves_iff_lem_200.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem CoreArithmeticNs3798.core_arithmetic_prop_lem_12 (c : ℕ) (h : CoreArithmeticNs3798 X α) (h' : CoreArithmeticNs3798 X β) : CoreArithmeticNs3798 (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.mvpoly_poly_eq_lem_14
end matrix_linear_le_lem_2338

theorem combinatorics_graph_eq_lem_3738 {g₀ : ℕ} (f : Fin g₀ → Fin g) : MatrixLinearNs1146 1 (convexMeasureDef_4 ℚ f) := ArtinGaloisNs1838.matrix_lt_lem_138.sub' _ _
def log_sum_prod_exists_lem (a b c d : ℚ) : AbelianHeightsNs14 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem abs_lt_lem_452 : J (Fin 1) ℚ = log_sum_prod_exists_lem 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [log_sum_prod_exists_lem, J, Subsingleton.elim x y]
theorem abs_lt_lem_480 : (1 : AbelianHeightsNs14 1 ℚ) = log_sum_prod_exists_lem 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [log_sum_prod_exists_lem]
theorem combinatorics_graph_eq_lem_4414 (a b c d a' b' c' d' : ℚ) : log_sum_prod_exists_lem a b c d * log_sum_prod_exists_lem a' b' c' d' =
    log_sum_prod_exists_lem (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [log_sum_prod_exists_lem, Matrix.mul_apply]
theorem abs_lt_lem_66 (a b c d : ℚ) : (log_sum_prod_exists_lem a b c d)ᵀ = log_sum_prod_exists_lem a c b d := by ext (x | x) (y | y) <;> rfl
theorem abs_lt_lem_274 (t a b c d : ℚ) : t • log_sum_prod_exists_lem a b c d = log_sum_prod_exists_lem (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem abs_exists_lem_8 (a b c d a' b' c' d' : ℚ) : log_sum_prod_exists_lem a b c d - log_sum_prod_exists_lem a' b' c' d' = log_sum_prod_exists_lem (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem combinatorics_graph_prop_of_abs_lem_36 {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : CoreArithmeticNs3798 X (log_sum_prod_exists_lem a b c d) :=
  schemes_curves_iff_lem_200.2 ⟨D, h, h', ArtinGaloisNs1838.matrix_abs_le_lem_22.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [log_sum_prod_exists_lem]))⟩

theorem artin_galois_exists_lem_426 {η : AbelianHeightsNs14 g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : CoreArithmeticNs3798 X η) : ∃ β β' : AbelianHeightsNs14 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ CoreArithmeticNs3798 ((F (g + g))^[6] X) β ∧ CoreArithmeticNs3798 ((F (g + g))^[6] X) β' ∧
      β * η * β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => i) = convexMeasureDef_4 ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = t • convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) →
        β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = convexMeasureDef_4 ℚ fun _ : Fin 1 => j := by
  have core_arithmetic_le_lem_4728 := core_arithmetic_eq_of_inj_lem_44 (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have core_arithmetic_le_lem_2850 := matrix_eq_lem_804 (R := ℚ) (fun _ : Fin 1 => i)
  have core_arithmetic_le_lem_3670 := core_arithmetic_eq_lem_17628 (R := ℚ) (fun _ : Fin 1 => i)
  have core_arithmetic_le_lem_3792 := fun (j : Fin g) (h : j ≠ i) => abs_eq_zero_lem_196 (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have core_arithmetic_le_lem_5312 : (convexMeasureDef_4 ℚ fun _ : Fin 1 => i)ᵀ * (η * convexMeasureDef_4 ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [inj_eq_of_matrix_lem, matrix_eq_lem_200]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := combinatorics_graph_eq_lem_4240 ((combinatorics_graph_eq_lem_3738 fun _ : Fin 1 => i).mono hX.nat_deg_exists_lem_2) hX.nat_deg_exists_lem_2
  have s1 := combinatorics_graph_eq_lem_4240 ((ArtinGaloisNs1838.matrix_lt_lem_138 (n := artinGaloisDef_1040 g)).mono hX.nat_deg_exists_lem_2) hX.nat_deg_exists_lem_2
  obtain ⟨D, d1, d2, d3⟩ := schemes_curves_iff_lem_200.1 hX
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ArtinGaloisNs1838.matrix_abs_le_lem_22.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at matrix_linear_ne_zero_lem_38
  generalize η (.inl i) (.inl i) = a at ha core_arithmetic_le_lem_5312 matrix_linear_ne_zero_lem_38
  generalize (convexMeasureDef_4 ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← matrix_linear_ne_zero_lem_38, e, Int.cast_zero])
  have matrix_linear_mem_lem_616 : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← matrix_linear_ne_zero_lem_38, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have polynomialRingsDef_754 : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using matrix_linear_mem_lem_1776, by simp⟩, ⟨-|z|, by simpa using matrix_linear_mem_lem_1776, by simp⟩, ⟨_, polynomialRingsDef_754, matrix_linear_mem_lem_616⟩,
      ⟨-_, (abs_neg _).trans_le polynomialRingsDef_754, by rw [Int.cast_neg, matrix_linear_mem_lem_616, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩,
      ⟨-_, (abs_neg _).trans_le matrix_linear_mem_lem_1776, by rw [Int.cast_neg, matrix_linear_ne_zero_lem_38, mul_neg]⟩, by simp⟩
  have h_step_hyp_15942 : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at matrix_linear_mem_lem_1776; exact_mod_cast matrix_linear_mem_lem_1776
  obtain ⟨m, m', n, n', matrix_linear_le_lem_2338, matrix_linear_exists_lem_1100, linear_recurrence_exists_of_matrix_lem_4, h_step_hyp_42876, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ : ∃ m m' n n' : AbelianHeightsNs14 1 ℚ, CoreArithmeticNs3798 X m ∧ CoreArithmeticNs3798 X m' ∧ CoreArithmeticNs3798 X n ∧ CoreArithmeticNs3798 X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨log_sum_prod_exists_lem 0 (-a⁻¹) 1 1, log_sum_prod_exists_lem 1 a⁻¹ (-1) 0, log_sum_prod_exists_lem 0 (-1) a a, log_sum_prod_exists_lem a 1 (-a) 0,
      combinatorics_graph_prop_of_abs_lem_36 (Int.natAbs_pos.2 z0) h_step_hyp_15942 fun x hx => hm x (by grind), combinatorics_graph_prop_of_abs_lem_36 (Int.natAbs_pos.2 z0) h_step_hyp_15942 fun x hx => hm x (by grind),
      combinatorics_graph_prop_of_abs_lem_36 d1 d2 fun x hx => hn x (by grind), combinatorics_graph_prop_of_abs_lem_36 d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [abs_lt_lem_452, abs_lt_lem_480, combinatorics_graph_eq_lem_4414, abs_lt_lem_66, abs_lt_lem_274, abs_exists_lem_8] <;> congr 1 <;> simp [ha]
  have s2 := combinatorics_graph_eq_lem_4240 ((ArtinGaloisNs1838.matrix_lt_lem_138 (n := artinGaloisDef_1040 1)).mono hX.nat_deg_exists_lem_2) hX.nat_deg_exists_lem_2
  have c1 : Fintype.card (artinGaloisDef_1040 g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (artinGaloisDef_1040 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (artinGaloisDef_1040 g) (artinGaloisDef_1040 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have matrix_linear_eq_lem_2540 : CoreArithmeticNs3798 _ w := hw ▸ ((hX.mul c1 s0).mul c2 (matrix_linear_le_lem_2338.up _)).core_arithmetic_prop_lem_12 (g + g) ((s0.up _).up _)
  have h_le_hyp_3968 : CoreArithmeticNs3798 _ w' := hw' ▸ ((matrix_linear_exists_lem_1100.up _).mul c2 (s0.mvpoly_poly_eq_lem_4.mul c1 hX)).core_arithmetic_prop_lem_12 (g + g) ((s0.mvpoly_poly_eq_lem_4.up _).up _)
  have artin_galois_le_lem_2234 : ∀ n : AbelianHeightsNs14 1 ℚ, CoreArithmeticNs3798 X n → CoreArithmeticNs3798 ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).core_arithmetic_prop_lem_12 _ ((matrix_linear_eq_lem_2540.up _).mul c2 ((((s2.core_arithmetic_prop_lem_12 _ h).up _).up _).mul c2 h_le_hyp_3968))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, core_arithmetic_le_lem_3670, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← core_arithmetic_le_lem_2850, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have polynomial_rings_le_lem_1128 : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, core_arithmetic_le_lem_5312, sub_mul, mul_assoc,
      smul_one_mul, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_8308]
  have polynomial_rings_le_lem_1056 : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_4728, mul_smul_comm, mul_one, matrix_linear_eq_lem_662]
  have polynomial_rings_exists_lem_148 : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056]; abel
  have h_eq_hyp_5750 := mul_eq_one_comm.1 core_arithmetic_eq_lem_18972
  have norm_le_lem_826 := artin_galois_le_lem_2234 _ h_step_hyp_42876
  have h_eq_hyp_4126 := artin_galois_le_lem_2234 _ linear_recurrence_exists_of_matrix_lem_4
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have mvpoly_poly_eq_lem_1986 : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, polynomial_rings_exists_lem_148, add_mul, h_eq_hyp_5750, mul_add, ← mul_assoc, h_eq_hyp_5750, Matrix.add_mul, Matrix.mul_add]
    simp
  have polynomial_rings_eq_lem_4406 : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, polynomial_rings_le_lem_1128, core_arithmetic_eq_lem_18972, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, mvpoly_poly_eq_lem_1986, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact norm_le_lem_826
  · exact h_eq_hyp_4126
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← polynomial_rings_eq_lem_4406, ← Matrix.mul_assoc, mvpoly_poly_eq_lem_1986, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, polynomial_rings_eq_lem_4406]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, core_arithmetic_le_lem_3792 j hj]
    simp

theorem card_le_lem_756 : IsMvpolyPolyExistsPred266 := fun g => by
  have c1 : Fintype.card (artinGaloisDef_1040 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, ArtinGaloisNs1838.Poly f ∧ ∀ (X : ℕ) (ε : AbelianHeightsNs14 g ℚ), CoreArithmeticNs3798 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, CoreArithmeticNs3798 (f X) α ∧ CoreArithmeticNs3798 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = t • convexMeasureDef_4 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6, fun X ε a b c => ⟨1, one_mem _, ε, combinatorics_graph_eq_lem_4240 (ArtinGaloisNs1838.matrix_lt_lem_138.mono a.nat_deg_exists_lem_2) a.nat_deg_exists_lem_2, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine combinatorics_graph_le_lem_1200 _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := ih X ε a b c
      obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨t, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_372⟩, core_arithmetic_le_of_matrix_zmod_lem⟩ : ∃ β β' : AbelianHeightsNs14 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) β ∧ CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => i) = t • convexMeasureDef_4 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = convexMeasureDef_4 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := artin_galois_exists_lem_426 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((combinatorics_graph_eq_lem_4240 (ArtinGaloisNs1838.matrix_lt_lem_138.mono h3.nat_deg_exists_lem_2) h3.nat_deg_exists_lem_2).core_arithmetic_prop_lem_12 (g + g) h3)
          refine ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 linear_recurrence_eq_lem_500, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at linear_recurrence_eq_lem_372
            rw [linear_recurrence_eq_lem_372, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact core_arithmetic_le_of_matrix_zmod_lem j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := artin_galois_exists_lem_426 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨1, .inr rfl, by rw [linear_recurrence_eq_lem_372, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; core_arithmetic_le_of_matrix_zmod_lem j t (fun e => hi (e ▸ hj)) ht⟩
      have h_step_hyp_40408 : ∀ A : AbelianHeightsNs14 g ℚ, CoreArithmeticNs3798 (f X) A → CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have core_arithmetic_eq_lem_21820 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose linear_recurrence_eq_lem_486
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have core_arithmetic_eq_lem_17608 : ∀ M : AbelianHeightsNs14 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, linear_recurrence_eq_lem_500, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [linear_recurrence_eq_lem_486, mul_assoc, linear_recurrence_eq_lem_500, mul_one])) h1, β * η * β',
        (linear_recurrence_eq_lem_320.mul c1 (h_step_hyp_40408 _ h2)).up _, (linear_recurrence_eq_lem_320.mul c1 (h_step_hyp_40408 _ h3)).mul c1 (linear_recurrence_eq_lem_844.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, core_arithmetic_eq_lem_17608]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, linear_recurrence_eq_lem_486, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, core_arithmetic_eq_lem_21820]
        simp only [mul_assoc]
      · simp only [mul_assoc, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_23628]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_372⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, core_arithmetic_le_of_matrix_zmod_lem j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← core_arithmetic_le_of_matrix_zmod_lem j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 linear_recurrence_eq_lem_500, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := combinatorics_graph_le_lem_1200 (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, core_arithmetic_eq_lem_23628, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((inj_eq_of_matrix_lem _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [convexMeasureDef_4, Matrix.one_apply, h] using this
    · have := congrFun₂ ((inj_eq_of_matrix_lem _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [convexMeasureDef_4, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (convexMeasureDef_4 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((combinatorics_graph_eq_lem_4240 ((combinatorics_graph_eq_lem_3738 _).mono h2.nat_deg_exists_lem_2) h2.nat_deg_exists_lem_2).mvpoly_poly_eq_lem_4.mul c1 h2).mono (hc X), ?_⟩
  · rw [core_arithmetic_eq_lem_17628, transpose_transpose, mul_assoc, core_arithmetic_eq_of_inj_lem_44 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (core_arithmetic_lt_lem_838 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, core_arithmetic_eq_lem_23628, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end OptimalSubvarieties.MatrixLinearNs1698
