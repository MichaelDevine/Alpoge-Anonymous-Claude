import Mathlib
import Proofs.MatrixLinear.JMatrixLinearNs120
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

open UpperHalfPlane
open scoped MatrixGroups

abbrev CoreArithmeticNs180 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem matrix_linear_eq_lem_2472 {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : CoreArithmeticNs180) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem matrix_dvd_lem_20 {A : CoreArithmeticNs180} (B : CoreArithmeticNs180) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem matrix_dvd_lem_4 {A : CoreArithmeticNs180} (B : CoreArithmeticNs180) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem matrix_linear_eq_lem_3892 (γ : SL(2, ℤ)) {A : CoreArithmeticNs180} (h : MatrixLinearNs120 A) : MatrixLinearNs120 ((γ : CoreArithmeticNs180) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : CoreArithmeticNs180) * ((γ : CoreArithmeticNs180) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact matrix_dvd_lem_20 _ hk

theorem matrix_linear_eq_lem_3574 (γ : SL(2, ℤ)) {A : CoreArithmeticNs180} (h : MatrixLinearNs120 A) : MatrixLinearNs120 (A * (γ : CoreArithmeticNs180)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : CoreArithmeticNs180)) * ((γ⁻¹ : SL(2, ℤ)) : CoreArithmeticNs180) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact matrix_dvd_lem_4 _ hk

theorem coprime_exists_lem (N : ℤ) : MatrixLinearNs120 (matrix_linear_le_lem_12 N) := fun k h => isUnit_of_dvd_one (by simpa [matrix_linear_le_lem_12] using h 1 1)

theorem coprime_prop_lem_10 (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have core_arithmetic_le_lem_1142 : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨core_arithmetic_le_lem_1142.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have core_arithmetic_prop_lem_3428 : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast core_arithmetic_le_lem_1142.ne'))
  have h_coprime_hyp_22 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact core_arithmetic_prop_lem_3428.add_mul_left_left _
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ h_coprime_hyp_22)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val core_arithmetic_eq_lem_15176
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have h_step_hyp_42908 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := h_step_hyp_42908
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

open UpperHalfPlane
open scoped MatrixGroups

theorem det_exists_lem_14 (A : CoreArithmeticNs180) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : CoreArithmeticNs180) = A := ⟨⟨A, h⟩, rfl⟩

theorem det_eq_lem_362 (g : CoreArithmeticNs180) (hg : MatrixLinearNs120 g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : CoreArithmeticNs180) * matrix_linear_le_lem_12 g.det * (γ : CoreArithmeticNs180) := by
  set N := g.det with h_step_hyp_57466
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [h_step_hyp_57466, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨h_det_ne_zero_hyp_26, h_le_hyp_8336⟩ := det_exists_lem_14 !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨h_step_hyp_41932, h_step_hyp_25872⟩ := det_exists_lem_14 !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (h_det_ne_zero_hyp_26 : CoreArithmeticNs180) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [h_le_hyp_8336, Matrix.mul_fin_two]
    exact matrix_linear_eq_lem_2472 (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have h_tot_deg_le_hyp_6 : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, h_det_ne_zero_hyp_26.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [h_step_hyp_57466, h]; ring
  have core_arithmetic_exists_lem_828 : 0 < d := by
    rw [h_tot_deg_le_hyp_6] at hN; exact pos_of_mul_pos_right hN he0.le
  have h_step_hyp_15192 : MatrixLinearNs120 (!![e, b; 0, d] : CoreArithmeticNs180) := hA ▸ matrix_linear_eq_lem_3892 h_det_ne_zero_hyp_26 hg
  obtain ⟨x, hx⟩ := coprime_prop_lem_10 e b d core_arithmetic_exists_lem_828 he0 (fun k h1 h2 h3 => h_step_hyp_15192 k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨h_mem_hyp_2934, h_coeff_hyp_50⟩ := det_exists_lem_14 !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_step_hyp_47360, h_step_hyp_11642⟩ := det_exists_lem_14 !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_step_hyp_49720, h_step_hyp_56298⟩ := det_exists_lem_14 !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨CoreArithmeticNs3798, h_step_hyp_57186⟩ := det_exists_lem_14 !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨coreArithmeticDef_2402, h_card_hyp_122⟩ := det_exists_lem_14 !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := det_exists_lem_14 !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (h_step_hyp_41932 : CoreArithmeticNs180) * (h_det_ne_zero_hyp_26 : CoreArithmeticNs180) = 1 := by
    rw [h_step_hyp_25872, h_le_hyp_8336, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_linear_eq_lem_2472 (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (h_mem_hyp_2934 : CoreArithmeticNs180) * (h_step_hyp_47360 : CoreArithmeticNs180) = 1 := by
    rw [h_coeff_hyp_50, h_step_hyp_11642, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_linear_eq_lem_2472 (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : CoreArithmeticNs180) * (h_mem_hyp_2934 : CoreArithmeticNs180) =
      (h_step_hyp_49720 : CoreArithmeticNs180) * ((CoreArithmeticNs3798 : CoreArithmeticNs180) * matrix_linear_le_lem_12 N * (coreArithmeticDef_2402 : CoreArithmeticNs180) * (T' : CoreArithmeticNs180)) := by
    rw [h_coeff_hyp_50, h_step_hyp_56298, h_step_hyp_57186, h_card_hyp_122, hT', matrix_linear_le_lem_12]
    simp only [Matrix.mul_fin_two]
    exact matrix_linear_eq_lem_2472 (by ring) (by linear_combination e * hus + s' * h_tot_deg_le_hyp_6) (by ring)
      (by linear_combination (-u) * h_tot_deg_le_hyp_6)
  refine ⟨coreArithmeticDef_2402 * T' * h_step_hyp_47360, h_step_hyp_41932 * h_step_hyp_49720 * CoreArithmeticNs3798, ?_⟩
  calc g = ((h_step_hyp_41932 : CoreArithmeticNs180) * (h_det_ne_zero_hyp_26 : CoreArithmeticNs180)) * g * ((h_mem_hyp_2934 : CoreArithmeticNs180) * (h_step_hyp_47360 : CoreArithmeticNs180)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (h_step_hyp_41932 : CoreArithmeticNs180) * (((h_det_ne_zero_hyp_26 : CoreArithmeticNs180) * g) * (h_mem_hyp_2934 : CoreArithmeticNs180)) * (h_step_hyp_47360 : CoreArithmeticNs180) := by
        simp only [Matrix.mul_assoc]
    _ = (h_step_hyp_41932 : CoreArithmeticNs180) * ((h_step_hyp_49720 : CoreArithmeticNs180) * ((CoreArithmeticNs3798 : CoreArithmeticNs180) * matrix_linear_le_lem_12 N * (coreArithmeticDef_2402 : CoreArithmeticNs180) * (T' : CoreArithmeticNs180))) * (h_step_hyp_47360 : CoreArithmeticNs180) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

theorem matrix_linear_lt_lem_366 {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have core_arithmetic_eq_of_has_deriv_lem : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [core_arithmetic_eq_of_has_deriv_lem]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem matrix_linear_eq_lem_12858 : PolynomialRingsNs360.J.IsDetAbsNeZeroPred := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := matrix_linear_lt_lem_366 hτ ha hq
  have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_lem_234 a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (matrixDef_806 a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (matrixDef_806 a b c κ).det ∧
      (matrixDef_806 a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, diff_det_eq_of_matrix_lem_6]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [matrixDef_806, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h_step_hyp_49946 := hd 0 0; have matrix_linear_le_lem_662 := hd 0 1; have h_step_hyp_48100 := hd 1 0; have h_step_hyp_13094 := hd 1 1
    simp only [matrixDef_806, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100 h_step_hyp_13094
    refine hprim d h_step_hyp_48100 ?_ (dvd_neg.mp matrix_linear_le_lem_662)
    have := dvd_sub h_step_hyp_13094 h_step_hyp_49946; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (matrixDef_806 a b c κ).det * 4)

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

open UpperHalfPlane
open scoped MatrixGroups

theorem matrix_det_eq_lem_106 {g h : CoreArithmeticNs180} {z w u : ℂ} (h1 : IsDetMatrixLtPred g z w) (h2 : IsDetMatrixLtPred h w u) : IsDetMatrixLtPred (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem matrix_linear_ne_zero_of_det_lem_2 {g : CoreArithmeticNs180} {z : ℂ} (hz : 0 < z.im) (diff_det_eq_of_matrix_lem_6 : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at diff_det_eq_of_matrix_lem_6; simp at diff_det_eq_of_matrix_lem_6

theorem artin_galois_ne_zero_of_matrix_det_lem {g : CoreArithmeticNs180} {z w : ℂ} (hz : 0 < z.im) (h : IsDetMatrixLtPred g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := matrix_linear_ne_zero_of_det_lem_2 hz h.1.ne'

theorem matrix_linear_eq_lem_13294 {g : CoreArithmeticNs180} {z w w' : ℂ} (hz : 0 < z.im) (h : IsDetMatrixLtPred g z w) (h' : IsDetMatrixLtPred g z w') :
    w = w' := by
  have hd := artin_galois_ne_zero_of_matrix_det_lem hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem matrix_linear_ne_zero_lem_184 (γ : SL(2, ℤ)) (τ : ℍ) : IsDetMatrixLtPred (γ : CoreArithmeticNs180) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : CoreArithmeticNs180) 1 0 : ℂ) * τ + ((γ : CoreArithmeticNs180) 1 1 : ℂ) ≠ 0 :=
    matrix_linear_ne_zero_of_det_lem_2 τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem matrix_linear_mem_lem_1174 (N : ℕ) (hN : 0 < N) (τ : ℂ) : IsDetMatrixLtPred (matrix_linear_le_lem_12 N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [matrix_det_eq_lem_134]; exact_mod_cast hN, ?_⟩
  simp [matrix_linear_le_lem_12]

theorem matrix_linear_eq_lem_11022 {z : ℂ} (hz : z ∈ MatrixLinearNs4) : artinGaloisDef_834 z = discrDef_12 ⟨z, hz⟩ := by
  unfold artinGaloisDef_834; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem matrix_linear_eq_lem_10140 (γ : SL(2, ℤ)) (τ : ℍ) : discrDef_12 (γ • τ) = discrDef_12 τ := (CoreArithmeticNs3272.discr_matrix_eq_lem γ τ).1

theorem matrix_linear_dvd_lem_90 {g : CoreArithmeticNs180} (h : MatrixLinearNs120 g) : cont_eq_lem g = 1 := by
  have hd : ∀ i j, (cont_eq_lem g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem matrix_linear_eq_lem_7224 : PolynomialRingsNs360.J.IsMatrixDetMemPred4 := by
  intro g z w hz hM
  set c0 := cont_eq_lem g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have h_lt_hyp_1930 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set matrixLinearDef_936 : CoreArithmeticNs180 := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * matrixLinearDef_936 i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have diff_det_eq_of_matrix_lem_6 : g.det = (c0 : ℤ) ^ 2 * matrixLinearDef_936.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have h_ne_zero_hyp_152 : (c0 : ℤ) ≠ 0 := by exact_mod_cast h_lt_hyp_1930.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = matrixLinearDef_936.det := by
    rw [diff_det_eq_of_matrix_lem_6, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 h_ne_zero_hyp_152)]
  have hpos : 0 < matrixLinearDef_936.det := by
    have := hM.1; rw [diff_det_eq_of_matrix_lem_6] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : MatrixLinearNs120 matrixLinearDef_936 := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold cont_eq_lem
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd h_lt_hyp_1930 h2
      have core_arithmetic_exists_lem_758 : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero core_arithmetic_exists_lem_758]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have prop_fld_1538 : IsDetMatrixLtPred matrixLinearDef_936 z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_1930.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := PolynomialRingsNs360.J.MatrixLinearNs1378.det_eq_lem_362 matrixLinearDef_936 hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < matrixLinearDef_936.det.toNat := by omega
  set τ' : ℍ := ⟨(matrixLinearDef_936.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : IsDetMatrixLtPred (γ : CoreArithmeticNs180) z τ := matrix_linear_ne_zero_lem_184 γ ⟨z, hz⟩
  have h2 : IsDetMatrixLtPred (matrix_linear_le_lem_12 matrixLinearDef_936.det) (τ : ℂ) τ' := by
    have := matrix_linear_mem_lem_1174 _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := matrix_det_eq_lem_106 (matrix_det_eq_lem_106 h1 h2) (matrix_linear_ne_zero_lem_184 γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := matrix_linear_eq_lem_13294 hz prop_fld_1538 h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_11022 hz, matrix_linear_eq_lem_10140]
  · rw [hw, norm_iff_lem_6, matrix_linear_eq_lem_10140]

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

open UpperHalfPlane
open scoped MatrixGroups

theorem abs_lt_lem_402 {N : ℕ} {x y : ℂ} (h : IsPolynomialRingsExistsPred266 N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 x y)
  · exact h0

theorem matrix_linear_eq_lem_6910 (γ : SL(2, ℤ)) (τ : ℍ) : IsDetMatrixLtPred ((γ⁻¹ : SL(2, ℤ)) : CoreArithmeticNs180) ((γ • τ : ℍ) : ℂ) τ := by
  have := matrix_linear_ne_zero_lem_184 γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem matrix_linear_eq_lem_11354 (h_step_hyp_19020 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) : PolynomialRingsNs360.J.IsMatrixDetExistsPred30 := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := abs_lt_lem_402 ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨h_mem_hyp_2934, h1⟩ := h_step_hyp_19020 τ ⟨z, hz⟩ (by rw [← hx, matrix_linear_eq_lem_11022 hz])
  obtain ⟨h_step_hyp_49720, h2⟩ := h_step_hyp_19020 τ' ⟨w, hw⟩ (by rw [← hy, matrix_linear_eq_lem_11022 hw])
  refine ⟨(h_step_hyp_49720 : CoreArithmeticNs180) * (matrix_linear_le_lem_12 N * ((h_mem_hyp_2934⁻¹ : SL(2, ℤ)) : CoreArithmeticNs180)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact matrix_linear_eq_lem_3574 _ (matrix_linear_eq_lem_3892 _ (coprime_exists_lem _))
  · rw [Matrix.det_mul, Matrix.det_mul, h_step_hyp_49720.prop, (h_mem_hyp_2934⁻¹).prop, matrix_det_eq_lem_134]; ring
  · have a1 := matrix_linear_eq_lem_6910 h_mem_hyp_2934 τ
    rw [← h1] at a1
    have a2 := matrix_linear_mem_lem_1174 N hN τ; rw [← hτ'] at a2
    have a3 := matrix_linear_ne_zero_lem_184 h_step_hyp_49720 τ'; rw [← h2] at a3
    exact matrix_det_eq_lem_106 (matrix_det_eq_lem_106 a1 a2) a3

theorem matrix_linear_eq_lem_5226 : PolynomialRingsNs360.J.IsMatrixLinearEqPred898 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := abs_lt_lem_402 ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, matrix_linear_eq_lem_10140]
  · rw [hx, matrix_linear_eq_lem_10140]

theorem matrix_linear_eq_lem_5342 (h_step_hyp_19020 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) : PolynomialRingsNs360.J.IsMatrixLinearExistsPred260 := by
  intro N M x y w ⟨τ, h_le_hyp_8912, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := abs_lt_lem_402 ⟨τ, h_le_hyp_8912, h1, hx, hy⟩
  have hM := abs_lt_lem_402 ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := h_step_hyp_19020 h_le_hyp_8912 σ (by rw [← hy, ← hy'])
  have a1 := matrix_linear_mem_lem_1174 N hN τ; rw [← h1] at a1
  have a2 := matrix_linear_ne_zero_lem_184 γ h_le_hyp_8912; rw [← hγ] at a2
  have a3 := matrix_linear_mem_lem_1174 M hM σ; rw [← h2] at a3
  have := matrix_linear_eq_lem_7224 _ _ _ τ.im_pos (matrix_det_eq_lem_106 (matrix_det_eq_lem_106 a1 a2) a3)
  rw [norm_iff_lem_6, norm_iff_lem_6, ← hx, ← hw] at this
  exact ⟨_, this⟩

def CoreArithmeticNs2110 (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem matrix_linear_eq_lem_3838 {g : CoreArithmeticNs180} {σ τ : ℂ} (hτ : 0 < τ.im) (h : IsDetMatrixLtPred g σ τ) (hq : CoreArithmeticNs2110 σ) : CoreArithmeticNs2110 τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have diff_det_eq_of_matrix_lem_6 : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have core_arithmetic_le_lem_4728 := congrArg Complex.im hE; simp at core_arithmetic_le_lem_4728
  have hB : B = 0 := by
    rcases core_arithmetic_le_lem_4728 with core_arithmetic_le_lem_4728 | core_arithmetic_le_lem_4728
    · exact_mod_cast core_arithmetic_le_lem_4728
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at diff_det_eq_of_matrix_lem_6
  have h0 : g.det ^ 2 * a = 0 := by simpa using diff_det_eq_of_matrix_lem_6
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem matrix_linear_eq_lem_11774 (x : ℂ) : IsCM x ↔ ∃ τ : ℍ, CoreArithmeticNs2110 τ ∧ x = discrDef_12 τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem matrix_linear_eq_lem_9534 (h_step_hyp_19020 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) {σ τ : ℍ} (h : discrDef_12 σ = discrDef_12 τ) (hq : CoreArithmeticNs2110 σ) : CoreArithmeticNs2110 τ := by
  obtain ⟨γ, hγ⟩ := h_step_hyp_19020 σ τ h
  have := matrix_linear_ne_zero_lem_184 γ σ; rw [← hγ] at this
  exact matrix_linear_eq_lem_3838 τ.im_pos this hq

theorem matrix_linear_eq_lem_632 (h_step_hyp_19020 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) : PolynomialRingsNs360.J.IsMatrixLinearIffPred114 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := abs_lt_lem_402 ⟨τ, τ', hτ', hx, hy⟩
  rw [matrix_linear_eq_lem_11774, matrix_linear_eq_lem_11774]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have witt_subspace_eq_lem_336 := matrix_linear_eq_lem_9534 h_step_hyp_19020 (hσ.symm.trans hx) hq
    have a1 := matrix_linear_mem_lem_1174 N hN τ; rw [← hτ'] at a1
    exact ⟨τ', matrix_linear_eq_lem_3838 τ'.im_pos a1 witt_subspace_eq_lem_336, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have witt_subspace_eq_lem_336 := matrix_linear_eq_lem_9534 h_step_hyp_19020 (hσ.symm.trans hy) hq
    have a1 : IsDetMatrixLtPred (!![1, 0; 0, (N : ℤ)] : CoreArithmeticNs180) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, matrix_linear_eq_lem_3838 τ.im_pos a1 witt_subspace_eq_lem_336, hx⟩

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J.MatrixLinearNs1378

open UpperHalfPlane
open scoped MatrixGroups

theorem matrix_linear_eq_lem_198 {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have core_arithmetic_exists_lem_758 : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero core_arithmetic_exists_lem_758]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem matrix_linear_dvd_lem_86 {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact matrix_linear_eq_lem_198 hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem matrix_linear_eq_lem_13764 (h_step_hyp_19020 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) : PolynomialRingsNs360.J.IsMatrixLinearIffPred146 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := matrix_linear_dvd_lem_86 (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := matrix_linear_eq_lem_12858 τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := matrix_linear_eq_lem_7224 _ _ _ τ.im_pos h1
    rw [matrix_linear_dvd_lem_90 h2, Nat.cast_one, one_pow, Int.ediv_one, norm_iff_lem_6, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((matrixDef_806 a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have core_arithmetic_eq_lem_23628 : (2 : ℤ) ≤ (matrixDef_806 a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := h_step_hyp_19020 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := matrix_linear_mem_lem_1174 N hN τ; rw [← hτ'] at a1
    have a2 := matrix_linear_ne_zero_lem_184 γ τ'; rw [← hγ] at a2
    have a3 := matrix_det_eq_lem_106 a1 a2
    have hP : MatrixLinearNs120 ((γ : CoreArithmeticNs180) * matrix_linear_le_lem_12 N) := matrix_linear_eq_lem_3892 _ (coprime_exists_lem _)
    have diff_det_eq_of_matrix_lem_6 : ((γ : CoreArithmeticNs180) * matrix_linear_le_lem_12 N).det = N := by rw [Matrix.det_mul, γ.prop, matrix_det_eq_lem_134, one_mul]
    set hm := (γ : CoreArithmeticNs180) * matrix_linear_le_lem_12 N
    have e := a3.2
    rw [matrix_linear_eq_lem_11774]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have core_arithmetic_le_lem_4728 := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at core_arithmetic_le_lem_4728
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp core_arithmetic_le_lem_4728 with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at diff_det_eq_of_matrix_lem_6
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at diff_det_eq_of_matrix_lem_6 <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem lin_indep_eq_lem_46 {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem matrix_linear_eq_lem_2100 {L L' : PeriodPair} (h : L.lattice = L'.lattice) : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230 PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem matrix_linear_eq_lem_2136 (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem matrix_linear_ne_zero_lem_44 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem matrix_linear_ne_zero_lem_224 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (matrix_linear_ne_zero_lem_44 L)]; simp)
  norm_num at this

theorem matrix_linear_exists_lem_820 (h_step_hyp_14808 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred34) : PolynomialRingsNs360.J.IsMatrixLinearIffPred60 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, lin_indep_eq_lem_46 τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [h_step_hyp_14808.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, norm_iff_lem_6, hx]
    · rintro ⟨n, hn⟩
      have core_arithmetic_le_lem_4728 := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at core_arithmetic_le_lem_4728
      rcases mul_eq_zero.mp core_arithmetic_le_lem_4728.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', h_step_hyp_7594, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_2136 L
        refine ⟨L', matrix_linear_eq_lem_9940, matrix_linear_eq_lem_2100 matrix_linear_eq_lem_9940, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => matrix_linear_ne_zero_lem_224 L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (matrix_linear_ne_zero_lem_224 L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := matrix_linear_ne_zero_lem_44 L'
    have h_step_hyp_19594 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (h_step_hyp_7594 ▸ L'.ω₁_mem_lattice); rw [← h_step_hyp_7594] at m1
    have log_sum_prod_exists_lem := hmul _ (h_step_hyp_7594 ▸ L'.ω₂_mem_lattice); rw [← h_step_hyp_7594] at log_sum_prod_exists_lem
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp log_sum_prod_exists_lem
    set τ := L'.ω₂ / L'.ω₁
    rw [h_step_hyp_19594] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, h_step_hyp_14808.1 L' hpos]; rfl

end PolynomialRingsNs360.J.MatrixLinearNs1378

namespace PolynomialRingsNs360.J

theorem matrix_linear_eq_lem_3622 : IsMatrixDetExistsPred18 := MatrixLinearNs1378.det_eq_lem_362
theorem matrix_linear_eq_lem_7974 : IsMatrixDetMemPred4 := MatrixLinearNs1378.matrix_linear_eq_lem_7224
theorem matrix_linear_eq_lem_4496 : IsMatrixDetExistsPred30 := MatrixLinearNs1378.matrix_linear_eq_lem_11354 matrix_linear_eq_lem_12044
theorem matrix_linear_eq_lem_8214 : IsMatrixLinearEqPred152 := ⟨matrix_linear_eq_lem_7974, matrix_linear_eq_lem_4496⟩
theorem matrix_linear_eq_lem_10672 : IsMatrixLinearEqPred898 := MatrixLinearNs1378.matrix_linear_eq_lem_5226
theorem matrix_linear_eq_lem_7192 : IsMatrixLinearExistsPred260 := MatrixLinearNs1378.matrix_linear_eq_lem_5342 matrix_linear_eq_lem_12044
theorem matrix_linear_eq_lem_7946 : IsMatrixLinearIffPred114 := MatrixLinearNs1378.matrix_linear_eq_lem_632 matrix_linear_eq_lem_12044
theorem matrix_linear_eq_lem_4758 : IsMatrixLinearEqPred1368 := ⟨matrix_linear_eq_lem_10672, matrix_linear_eq_lem_7192, matrix_linear_eq_lem_7946⟩
theorem matrix_linear_eq_lem_3482 : IsDetAbsNeZeroPred := MatrixLinearNs1378.matrix_linear_eq_lem_12858
theorem matrix_linear_eq_lem_2022 : IsMatrixLinearIffPred146 := MatrixLinearNs1378.matrix_linear_eq_lem_13764 matrix_linear_eq_lem_12044
theorem matrix_linear_eq_lem_5040 : IsMatrixLinearIffPred60 := MatrixLinearNs1378.matrix_linear_exists_lem_820 matrix_linear_eq_lem_10262
theorem matrix_linear_eq_lem_1322 : IsMatrixLinearEqPred882 := ⟨matrix_linear_eq_lem_3482, matrix_linear_eq_lem_2022, matrix_linear_eq_lem_5040⟩
theorem matrix_linear_eq_lem_7202 : IsMatrixLinearEqPred602 := ⟨matrix_linear_eq_lem_3622, matrix_linear_eq_lem_8214, matrix_linear_eq_lem_4758, matrix_linear_eq_lem_1322⟩

end PolynomialRingsNs360.J
