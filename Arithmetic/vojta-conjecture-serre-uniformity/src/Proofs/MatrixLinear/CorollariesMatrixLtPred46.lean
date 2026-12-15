module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

def IsMatrixLtPred46 (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def IsMatrixIffPred6 (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem matrix_linear_iff_lem_740 {M : ℕ} {x : ℕ × ℕ} :
    x ∈ IsMatrixLtPred46 M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [IsMatrixLtPred46, Nat.mem_divisors, and_assoc]

theorem det_eq_lem_314 {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ IsMatrixLtPred46 M) : (IsMatrixIffPred6 M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := matrix_linear_iff_lem_740.mp hx
  rw [IsMatrixIffPred6, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem matrix_linear_eq_of_matrix_det_lem_64 {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (IsConvexMeasureExistsPred82 : Z.det = M) :
    ∃ x ∈ IsMatrixLtPred46 M, ∃ γ : SL(2, ℤ), Z = IsMatrixIffPred6 M x * γ.1 := by
  have diff_det_eq_of_matrix_lem_6 : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← IsConvexMeasureExistsPred82, Matrix.det_fin_two]
  have h_step_hyp_22856 := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at h_step_hyp_22856 hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at h_step_hyp_22856
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at h_step_hyp_22856
  have h_eq_hyp_900 : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← diff_det_eq_of_matrix_lem_6, hc', hd']
    ring
  have h_lt_hyp_2154 : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_eq_hyp_900
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize h_step_hyp_7092 : Z 0 0 * d' - Z 0 1 * c' = a at h_eq_hyp_900 ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at h_step_hyp_22856; linear_combination -h_step_hyp_22856
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have h_eq_hyp_5350 : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_eq_hyp_900]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ IsMatrixLtPred46 M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_eq_hyp_900]
      exact_mod_cast this.symm
    refine matrix_linear_iff_lem_740.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : IsMatrixIffPred6 M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [IsMatrixIffPred6]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, h_eq_hyp_5350]
  have hZS : Z * S.1 = IsMatrixIffPred6 M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination h_step_hyp_7092
    · linear_combination -hb + k * h_step_hyp_7092 + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -h_step_hyp_22856 + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem matrix_linear_eq_lem_9724 {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ IsMatrixLtPred46 M) (hy : y ∈ IsMatrixLtPred46 M)
    (γ : SL(2, ℤ)) (h : IsMatrixIffPred6 M x * γ.1 = IsMatrixIffPred6 M y) : x = y := by
  obtain ⟨hxd, prop_fld_1538, h_step_hyp_60332, h_step_hyp_5422⟩ := matrix_linear_iff_lem_740.mp hx
  obtain ⟨h_step_hyp_37684, -, h_step_hyp_42996, h_le_hyp_7596⟩ := matrix_linear_iff_lem_740.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero prop_fld_1538) hxd) (by omega)
  have h_step_hyp_43492 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero prop_fld_1538) h_step_hyp_37684) (by omega)
  have diff_det_eq_of_matrix_lem_6 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun h 0) 1
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun h 1) 0
  have h_eq_hyp_3380 := congrFun (congrFun h 1) 1
  simp only [IsMatrixIffPred6, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 artin_galois_ne_zero_lem_828 h_eq_hyp_3380
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have h_lt_hyp_1956 : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast h_step_hyp_43492
  have hr : γ.1 1 0 = 0 := artin_galois_ne_zero_lem_828.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at diff_det_eq_of_matrix_lem_6
  rw [hr, mul_zero, add_zero] at matrix_linear_eq_lem_8896
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at matrix_linear_eq_lem_8896
  rw [hs1, mul_one] at h_eq_hyp_6922
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast h_step_hyp_5422
  have h_step_hyp_37952 : (y.2 : ℤ) < y.1 := by exact_mod_cast h_le_hyp_7596
  have h_le_hyp_3280 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have h_le_hyp_5294 : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at h_eq_hyp_6922
  exact Prod.ext (by exact_mod_cast matrix_linear_eq_lem_8896) (by exact_mod_cast h_eq_hyp_6922)

private noncomputable def IsMatrixDetMatrixExistsPred2 (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ IsMatrixLtPred46 M ∧ ∃ γ : SL(2, ℤ), Z = IsMatrixIffPred6 M x * γ.1

private theorem matrix_linear_eq_of_matrix_det_lem_108 {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (IsConvexMeasureExistsPred82 : Z.det = M) :
    IsMatrixDetMatrixExistsPred2 M Z ∈ IsMatrixLtPred46 M ∧ ∃ γ : SL(2, ℤ), Z = IsMatrixIffPred6 M (IsMatrixDetMatrixExistsPred2 M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := matrix_linear_eq_of_matrix_det_lem_64 hM Z IsConvexMeasureExistsPred82
  exact Classical.epsilon_spec (p := fun x => x ∈ IsMatrixLtPred46 M ∧ ∃ γ : SL(2, ℤ),
    Z = IsMatrixIffPred6 M x * γ.1) ⟨x, hx, γ, h⟩

private theorem matrix_linear_eq_lem_6402 {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ IsMatrixLtPred46 M) :
    IsMatrixDetMatrixExistsPred2 M (g⁻¹.1 * IsMatrixIffPred6 M (IsMatrixDetMatrixExistsPred2 M (g.1 * IsMatrixIffPred6 M x))) = x := by
  obtain ⟨hy, h_mem_hyp_2934, h1⟩ := matrix_linear_eq_of_matrix_det_lem_108 hM (Z := g.1 * IsMatrixIffPred6 M x)
    (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_314 hx])
  generalize IsMatrixDetMatrixExistsPred2 M (g.1 * IsMatrixIffPred6 M x) = y at hy h1 ⊢
  obtain ⟨hz, h_step_hyp_49720, h2⟩ := matrix_linear_eq_of_matrix_det_lem_108 hM (Z := g⁻¹.1 * IsMatrixIffPred6 M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_eq_lem_314 hy])
  generalize IsMatrixDetMatrixExistsPred2 M (g⁻¹.1 * IsMatrixIffPred6 M y) = z at hz h2 ⊢
  apply matrix_linear_eq_lem_9724 hz hx (h_step_hyp_49720 * h_mem_hyp_2934)
  calc IsMatrixIffPred6 M z * (h_step_hyp_49720 * h_mem_hyp_2934).1 = IsMatrixIffPred6 M z * h_step_hyp_49720.1 * h_mem_hyp_2934.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (IsMatrixIffPred6 M y * h_mem_hyp_2934.1) := by rw [← h2, Matrix.mul_assoc]
    _ = IsMatrixIffPred6 M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem sum_mem_of_matrix_det_lem_8 {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ IsMatrixLtPred46 M, Φ (g.1 * IsMatrixIffPred6 M x) = ∑ x ∈ IsMatrixLtPred46 M, Φ (IsMatrixIffPred6 M x) := by
  refine Finset.sum_nbij' (fun x => IsMatrixDetMatrixExistsPred2 M (g.1 * IsMatrixIffPred6 M x))
    (fun y => IsMatrixDetMatrixExistsPred2 M (g⁻¹.1 * IsMatrixIffPred6 M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (matrix_linear_eq_of_matrix_det_lem_108 hM (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_314 hx])).1
  · intro y hy
    exact (matrix_linear_eq_of_matrix_det_lem_108 hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_eq_lem_314 hy])).1
  · intro x hx
    exact matrix_linear_eq_lem_6402 hM g hx
  · intro y hy
    have := matrix_linear_eq_lem_6402 hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := matrix_linear_eq_of_matrix_det_lem_108 hM (Z := g.1 * IsMatrixIffPred6 M x)
      (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_314 hx])
    exact (congrArg Φ h).trans (hΦ _ (det_eq_lem_314 hy) γ)

noncomputable def matrixDef_838 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem matrix_linear_ne_zero_lem_560 {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at core_arithmetic_eq_of_has_deriv_lem_2
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast core_arithmetic_eq_of_has_deriv_lem_2
  rcases h with h | h <;> contradiction

private theorem matrix_linear_ne_zero_of_matrix_det_lem_8 {Z : Matrix (Fin 2) (Fin 2) ℤ} (IsConvexMeasureExistsPred82 : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply IsConvexMeasureExistsPred82
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := matrix_linear_ne_zero_lem_560 h τ
  push_cast at this
  convert this using 1
  ring

private theorem det_eq_of_matrix_lem_94 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem matrix_linear_eq_of_matrix_det_lem_128 {Z : Matrix (Fin 2) (Fin 2) ℤ} (IsConvexMeasureExistsPred82 : 0 < Z.det) (τ : ℍ) :
    (matrixDef_838 Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have core_arithmetic_eq_of_has_deriv_lem : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [det_eq_of_matrix_lem_94]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast IsConvexMeasureExistsPred82
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (matrix_linear_ne_zero_of_matrix_det_lem_8 IsConvexMeasureExistsPred82.ne' τ))
  rw [matrixDef_838, ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]

private theorem matrix_linear_eq_lem_1448 (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem matrix_linear_eq_lem_4642 (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem matrix_linear_eq_of_matrix_det_lem_154 {Z : Matrix (Fin 2) (Fin 2) ℤ} (IsConvexMeasureExistsPred82 : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    matrixDef_838 (Z * γ.1) τ = γ⁻¹ • matrixDef_838 Z τ := by
  have diff_det_eq_of_matrix_lem_6 : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact IsConvexMeasureExistsPred82
  apply UpperHalfPlane.ext
  rw [matrix_linear_eq_of_matrix_det_lem_128 diff_det_eq_of_matrix_lem_6, coe_specialLinearGroup_apply, matrix_linear_eq_of_matrix_det_lem_128 IsConvexMeasureExistsPred82,
    matrix_linear_eq_lem_1448 _ _ _ _ _ _ (matrix_linear_ne_zero_of_matrix_det_lem_8 IsConvexMeasureExistsPred82.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem matrix_linear_eq_of_matrix_det_lem_100 {Z : Matrix (Fin 2) (Fin 2) ℤ} (IsConvexMeasureExistsPred82 : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    matrixDef_838 (g.1 * Z) (g • τ) = matrixDef_838 Z τ := by
  have diff_det_eq_of_matrix_lem_6 : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact IsConvexMeasureExistsPred82
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine matrix_linear_ne_zero_lem_560 ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [matrix_linear_eq_of_matrix_det_lem_128 diff_det_eq_of_matrix_lem_6, coe_specialLinearGroup_apply, matrix_linear_eq_of_matrix_det_lem_128 IsConvexMeasureExistsPred82]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [matrix_linear_eq_lem_4642 _ _ _ _ _ _ hD]
  have h_poly_hyp_80 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * h_poly_hyp_80
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * h_poly_hyp_80

end Corollaries
