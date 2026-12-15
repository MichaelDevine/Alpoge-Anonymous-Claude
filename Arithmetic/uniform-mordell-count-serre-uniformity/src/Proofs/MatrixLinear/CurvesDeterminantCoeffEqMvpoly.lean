module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace MatrixLinearDeterminantNs
open Finset PowerSeries

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_eq_of_mvpoly_poly_lem_32 (δ : R → R) (f : R) (m : ℕ) :
    coeff m (mvpolyPolyDef_18 δ f) = ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1 := by
  simp [mvpolyPolyDef_18, coeff_mk]

theorem polynomial_rings_eq_lem_54 (δ : Derivation ℚ R R) (f g : R) (m : ℕ) :
    (fun h => δ h + (f + g) * h)^[m] 1 = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal m,
      (m.choose mvpolyPolyAbsDef_78.1 : R) * ((fun h => δ h + f * h)^[mvpolyPolyAbsDef_78.1] 1 * (fun h => δ h + g * h)^[mvpolyPolyAbsDef_78.2] 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => (fun h => δ h + f * h)^[i] 1 *
      (fun h => δ h + g * h)^[j] 1) m, Function.iterate_succ_apply', ih, map_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (m.choose mvpolyPolyAbsDef_78.2 : R) = m.choose mvpolyPolyAbsDef_78.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hδ : δ ((m.choose mvpolyPolyAbsDef_78.1 : R) * ((fun h => δ h + f * h)^[mvpolyPolyAbsDef_78.1] 1 * (fun h => δ h + g * h)^[mvpolyPolyAbsDef_78.2] 1)) =
        (m.choose mvpolyPolyAbsDef_78.1 : R) * δ ((fun h => δ h + f * h)^[mvpolyPolyAbsDef_78.1] 1 * (fun h => δ h + g * h)^[mvpolyPolyAbsDef_78.2] 1) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hδ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem polynomial_rings_eq_lem_3172 (δ : Derivation ℚ R R) (f g : R) : mvpolyPolyDef_18 δ (f + g) = mvpolyPolyDef_18 δ f * mvpolyPolyDef_18 δ g := by
  ext m
  rw [coeff_mul, coeff_eq_of_mvpoly_poly_lem_32, polynomial_rings_eq_lem_54, smul_sum]
  refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  subst hij
  obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
  rw [coeff_eq_of_mvpoly_poly_lem_32, coeff_eq_of_mvpoly_poly_lem_32, smul_mul_smul_comm]
  rw [show ((i + j).choose i : R) * _ = (((i + j).choose i : ℕ) : ℚ) • _ by rw [Algebra.smul_def, map_natCast],
    smul_smul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [← h]
  push_cast
  field_simp

theorem matrix_linear_eq_lem_3542 (δ : Derivation ℚ R R) (f : R) (hf : δ f = 0) : mvpolyPolyDef_18 δ f = matrixLinearDef_1572 f := by
  have key : ∀ m, (fun g => δ g + f * g)^[m] 1 = f ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz_pow, hf]
      simp [pow_succ']
  ext m
  rw [coeff_eq_of_mvpoly_poly_lem_32, key, matrixLinearDef_1572, coeff_mk]

theorem matrix_linear_eq_lem_11452 (δ : Derivation ℚ R R) (f z : R) (hz : δ z = f * z) (m : ℕ) :
    z * (fun g => δ g + f * g)^[m] 1 = δ^[m] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Derivation.leibniz, hz, smul_eq_mul,
      smul_eq_mul]
    ring

section Determinant

variable {R₀ : Type} [CommRing R₀] [Algebra ℚ R₀]

def mvpolyPolyDef_888 (δ₀ : Derivation ℚ R₀ R₀) : Derivation ℚ R₀⟦X⟧ R₀⟦X⟧ :=
  Derivation.mk'
    { toFun := fun p => mk fun n => δ₀ (coeff n p)
      map_add' := fun p q => by ext n; simp
      map_smul' := fun c p => by ext n; simp }
    (fun p q => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, coeff_mk]
      rw [map_add, mul_comm q, coeff_mul, coeff_mul, coeff_mul, map_sum, ← sum_add_distrib]
      refine sum_congr rfl fun mvpolyPolyAbsDef_78 _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_mk, coeff_mk]
      ring)

theorem coeff_eq_of_mvpoly_poly_lem_48 (δ₀ : Derivation ℚ R₀ R₀) (p : R₀⟦X⟧) (n : ℕ) :
    coeff n (mvpolyPolyDef_888 δ₀ p) = δ₀ (coeff n p) := by
  simp [mvpolyPolyDef_888, coeff_mk]

def sumDef_252 (δ₀ : Derivation ℚ R₀ R₀) : Derivation ℚ R₀⟦X⟧ R₀⟦X⟧ :=
  (derivative (R := R₀)).restrictScalars ℚ - mvpolyPolyDef_888 δ₀

theorem coeff_eq_lem_430 (δ₀ : Derivation ℚ R₀ R₀) (p : R₀⟦X⟧) (n : ℕ) :
    coeff n (sumDef_252 δ₀ p) = coeff (n + 1) p * ((n : R₀) + 1) - δ₀ (coeff n p) := by
  simp [sumDef_252, coeff_derivative, coeff_eq_of_mvpoly_poly_lem_48]

theorem matrix_linear_eq_lem_11634 (x : R₀) (n : ℕ) :
    (((n + 1).factorial : ℚ)⁻¹ • x) * ((n : R₀) + 1) = ((n.factorial : ℚ)⁻¹) • x := by
  rw [show ((n : R₀) + 1) = algebraMap ℚ R₀ ((n : ℚ) + 1) by simp, mul_comm, ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem matrix_linear_eq_lem_10576 {x y : R₀} {n : ℕ} (h : x * ((n : R₀) + 1) = y * ((n : R₀) + 1)) : x = y := by
  have hu : ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ = 1 := by
    rw [show ((n : R₀) + 1) = algebraMap ℚ R₀ ((n : ℚ) + 1) by simp, ← map_mul,
      mul_inv_cancel₀ (by positivity), map_one]
  calc x = x * ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ := by rw [mul_assoc, hu, mul_one]
    _ = y * ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ := by rw [h]
    _ = y := by rw [mul_assoc, hu, mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_coeff_eq_lem_24 (δ : Derivation ℚ R R) (δ₀ : Derivation ℚ R₀ R₀) (Φ : R →+* Matrix ι ι R₀)
    (hΦ : ∀ g, Φ (δ g) = (Φ g).map δ₀) (f : R) :
    (Matrix.of fun a b => mk fun m => Φ (coeff m (mvpolyPolyDef_18 δ f)) a b).map (sumDef_252 δ₀) =
      (Φ f).map C * Matrix.of fun a b => mk fun m => Φ (coeff m (mvpolyPolyDef_18 δ f)) a b := by
  ext a b n
  rw [Matrix.map_apply, Matrix.of_apply, coeff_eq_lem_430, Matrix.mul_apply, map_sum]
  simp only [Matrix.map_apply, Matrix.of_apply, coeff_C_mul, coeff_mk]
  rw [← Matrix.mul_apply, ← map_mul]
  simp only [coeff_eq_of_mvpoly_poly_lem_32, Function.iterate_succ_apply', map_rat_smul, Matrix.smul_apply, map_add, hΦ, map_mul,
    Matrix.add_apply, Matrix.map_apply, mul_smul_comm, δ₀.map_smul]
  rw [matrix_linear_eq_lem_11634, smul_add, add_sub_cancel_left]

theorem matrix_det_coeff_eq_lem (hD : MatrixLinearNs2888) (δ : Derivation ℚ R R) (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀) (hΦ : ∀ g, Φ (δ g) = (Φ g).map δ₀) (f : R) :
    (Matrix.of fun a b => mk fun m => Φ (coeff m (mvpolyPolyDef_18 δ f)) a b).det = mvpolyPolyDef_18 δ₀ (Φ f).trace := by
  set Ψ : Matrix ι ι R₀⟦X⟧ := Matrix.of fun a b => mk fun m => Φ (coeff m (mvpolyPolyDef_18 δ f)) a b with hΨ
  have h_mem_hyp_1350 := hD R₀⟦X⟧ (sumDef_252 δ₀) ι ((Φ f).map C) Ψ (matrix_coeff_eq_lem_24 δ δ₀ Φ hΦ f)
  have matrix_linear_mem_lem_1702 : ((Φ f).map C).trace = C (Φ f).trace := by simp [Matrix.trace, map_sum]
  rw [matrix_linear_mem_lem_1702] at h_mem_hyp_1350
  have h0 : coeff 0 Ψ.det = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, RingHom.map_det]
    have : (constantCoeff (R := R₀)).mapMatrix Ψ = 1 := by
      ext a b
      simp [hΨ, coeff_eq_of_mvpoly_poly_lem_32]
    rw [this, Matrix.det_one]
  have key : ∀ n, coeff n Ψ.det = ((n.factorial : ℚ)⁻¹) • (fun g => δ₀ g + (Φ f).trace * g)^[n] 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hn := congrArg (coeff n) h_mem_hyp_1350
      rw [coeff_eq_lem_430, coeff_C_mul, ih, sub_eq_iff_eq_add] at hn
      apply matrix_linear_eq_lem_10576 (n := n)
      rw [hn, matrix_linear_eq_lem_11634, Function.iterate_succ_apply', smul_add, δ₀.map_smul, mul_smul_comm]
      abel
  ext n
  rw [key, coeff_eq_of_mvpoly_poly_lem_32]

end Determinant

end MatrixLinearDeterminantNs

open MatrixLinearDeterminantNs in
theorem matrix_linear_eq_lem_12288 : MatrixLinearDeterminantNs := by
  intro hD R _ _ δ
  refine ⟨polynomial_rings_eq_lem_3172 δ, matrix_linear_eq_lem_3542 δ, fun f z m hz => ?_,
    fun R₀ ι _ _ _ _ δ₀ Φ hΦ f => matrix_det_coeff_eq_lem hD δ δ₀ Φ hΦ f⟩
  rw [coeff_eq_of_mvpoly_poly_lem_32, mul_smul_comm, matrix_linear_eq_lem_11452 δ f z hz]
end Corollaries.Curves
