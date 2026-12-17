module

public import Proofs.Polynomial.PolySubmoduleIdealEq2
public import Proofs.MvPolynomial.MvpolyPolySubmodule35
public import Proofs.Complex.AlgHomComplexEq
public import Proofs.Polynomial.PolyComplexTendsto4
public import Proofs.Polynomial.PolyComplexTendsto5
public import Proofs.Polynomial.PolyRingHomComplexEq4
public import Proofs.Matrix.MatrixDetComplexLe13

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem poly_complex_eq_lem_20 (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (aux_sym_9751 m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) := by
  obtain ⟨P₁, hint, h₁⟩ := poly_complex_eq_lem_11 m k
  obtain ⟨P₂, h₂⟩ := poly_alg_hom_eq_lem_13 m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := eq_of_poly_complex_lem_7 fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := eq_of_complex_lem_393 (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, h_step_1237⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [h_step_1237, h₁]⟩

def polyDef_26 (m k : ℕ) : ℤ[X] :=
  (poly_complex_eq_lem_20 m k).choose

theorem complex_coeff_lem (m k : ℕ) (τ : ℍ) :
    (aux_sym_9751 m τ).coeff k =
      ((polyDef_26 m k).map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) :=
  (poly_complex_eq_lem_20 m k).choose_spec τ

def polyFinsetCardDef_5 (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((aux_sym_6642 m).card + 1), X ^ k * polyDef_26 m k

theorem aux_sym_2636 (m : ℕ) (τ : ℍ) :
    ((polyFinsetCardDef_5 m).map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) =
      ∏ x ∈ aux_sym_6642 m, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ)) := by
  have aux_sym_8200 : ∏ x ∈ aux_sym_6642 m, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ)) =
      (aux_sym_9751 m τ).eval (aux_sym_7873 τ) := by
    simp [aux_sym_9751, Polynomial.eval_prod]
  rw [aux_sym_8200, Polynomial.eval_eq_sum_range (p := aux_sym_9751 m τ), poly_card_eq_lem_4]
  simp only [polyFinsetCardDef_5, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complex_coeff_lem, mul_comm]

theorem aux_lem_11962 {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (polyFinsetCardDef_5 m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := complex_norm_eq_lem_52 hm hsq
  obtain ⟨aux_sym_8921, hcoeff⟩ := poly_coeff_le_of_complex_lem_4
    (P := (polyFinsetCardDef_5 m).map (Int.castRingHom ℂ))
    (fun τ ↦ (aux_sym_2636 m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have h_step_39227 : ((polyFinsetCardDef_5 m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm aux_sym_8921 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at h_step_39227
  have hlc : (((polyFinsetCardDef_5 m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, h_step_39227, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((polyFinsetCardDef_5 m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(polyFinsetCardDef_5 m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem aux_sym_9935 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (aux_sym_7873 τ) := by
  classical
  have aux_sym_6395 : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have aux_sym_8919 := congrArg Complex.re hτ
  have aux_sym_6739 := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at aux_sym_8919 aux_sym_6739
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have h_step_39290 : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [h_step_39290] at aux_sym_8919 aux_sym_6739
    have aux_sym_5150 : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination aux_sym_8919 - τ.re * aux_sym_5150
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [aux_sym_6395, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast aux_sym_5150
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [aux_sym_6395]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination aux_sym_8919 - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have h_step_36473 : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have h_step_45463 : (m : ℤ) = A.det := Int.toNat_of_nonneg h_step_36473.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← h_step_45463, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := det_complex_eq_of_matrix_lem_6 A h_step_36473
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • aux_sym_5569 x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have h_step_34372 : aux_sym_7873 τ = aux_sym_7873 (aux_sym_5569 x τ) := by
    calc aux_sym_7873 τ = aux_sym_7873 (γ • aux_sym_5569 x τ) := by rw [hfix]
      _ = aux_sym_7873 (aux_sym_5569 x τ) := aux_sym_3420 γ _
  have aux_sym_5102 : ((polyFinsetCardDef_5 m).map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) = 0 := by
    rw [aux_sym_2636]
    exact Finset.prod_eq_zero hxm (by rw [h_step_34372, sub_self])
  obtain ⟨u, hu⟩ := aux_lem_11962 hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * polyFinsetCardDef_5 m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, aux_sym_5102,
      mul_zero]

end aux_sym_3002
