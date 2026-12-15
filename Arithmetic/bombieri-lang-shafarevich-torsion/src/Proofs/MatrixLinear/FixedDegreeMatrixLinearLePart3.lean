import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace MatrixLinearNs1550
variable {s r : ℕ} {φ γ F : Type}

theorem matrix_linear_le_lem_1712 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsPolynomialRingsLePred192 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold IsPolynomialRingsLePred192
  split_ifs <;> simp [abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_8032 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (deriv_norm_eventually_lem a) = z.u a := by
  simp [deriv_norm_eventually_lem, abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_9652 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (core_arithmetic_eq_lem_15176 : z.v false = 1) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (size a) = z.v a := by
  cases a <;> simp [size, abelianHeightsDef_36, wittCoeffDef_12, core_arithmetic_eq_lem_15176]

theorem matrix_linear_eq_lem_6602 [CommRing F] (c : γ → F) (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef_106 P j f i) = z.y j f (none, i) := by
  unfold polynomialRingsDef_106
  split_ifs with hk
  · simp [abelianHeightsDef_36, wittCoeffDef_12]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_eq_lem_286 [Fintype φ] {R : Type} [CommMonoid R] (E : PolynomialRingsStruct460 s r φ → R)
    (a : PolynomialRingsStruct460 s r φ) : ∏ i, E i ^ matrix_linear_eq_lem_138 a 1 i = E a := by
  simp [matrix_linear_eq_lem_138, pow_ite]

theorem prod_eq_lem_346 [Fintype φ] {R : Type} [CommMonoid R] (P : WittSubspaceNs422 s r φ)
    (E : PolynomialRingsStruct460 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ sumDef_512 P j f i = E (polynomialRingsDef_966 (P.shape f).real) * ∏ k, E (polynomialRingsDef_1048 j f k) := by
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_eq_lem_286, Finset.prod_comm]
  simp only [prod_eq_lem_286]

theorem matrix_linear_le_lem_106 [Fintype φ] (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (i : PolynomialRingsStruct460 s r φ) :
    sumDef_512 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 a 1 b ≤ 1 := fun a b => by
    unfold matrix_linear_eq_lem_138; split_ifs <;> omega
  calc sumDef_512 P j f i
      = matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) 1 i + ∑ k, matrix_linear_eq_lem_138 (polynomialRingsDef_1048 j f k) 1 i := by
        simp [sumDef_512, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end MatrixLinearNs1550

open MatrixLinearNs1550 in
theorem matrix_linear_ne_zero_lem_110 : MatrixLinearNs1550 := by
  intro hF h_step_hyp_39358 matrix_eq_zero_lem_168 hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_eq_hyp_5914 hU h_step_hyp_5298 ev δ j f l i
  have hδ : δ ≠ 0 := hD h_step_hyp_39358 matrix_eq_zero_lem_168 s r D W T θ e t g φ P 𝓛 hS F c z hU h_step_hyp_5298
  obtain ⟨core_arithmetic_eq_lem_15176, h_step_hyp_20162⟩ := h_eq_hyp_5914
  obtain ⟨-, -, hj⟩ := h_step_hyp_20162 f
  obtain ⟨h_integral_hyp_2, h_eq_hyp_6180, hfr, -⟩ := hj j
  obtain ⟨-, h_eq_hyp_734, h_eq_hyp_1366⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let MatrixLinearNs540 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let MatrixLinearNs298 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_step_hyp_39358 s r φ 𝓛.γ F P c (wittCoeffDef_12 z) z fun l k => by
    simp [coreArithmeticDef_2130, abelianHeightsDef_36, wittCoeffDef_12]).1 j
  have hM : (matrixDef_350 P 𝓛 j f).map ev = MatrixLinearNs298 * MatrixLinearNs540 := by
    ext l k
    simp only [Matrix.map_apply, matrixDef_350, map_mul, map_pow, matrix_linear_eq_lem_8032, matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176,
      hframe, Matrix.mul_apply, Matrix.of_apply, MatrixLinearNs298, MatrixLinearNs540, ev]
    exact hfr l k
  have hB : (matrixDef_558 𝓛 j f).map ev = MatrixLinearNs540 := by
    ext i k
    simp only [Matrix.map_apply, matrixDef_558, Matrix.of_apply, ev, matrix_linear_le_lem_1712, MatrixLinearNs540]
    split_ifs with hik
    · rfl
    · exact (h_eq_hyp_6180 (i, k) (lt_of_not_ge hik)).symm
  have diff_det_eq_of_matrix_lem_6 : MatrixLinearNs540.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => h_eq_hyp_6180 (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixDef_558 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate).map ev = MatrixLinearNs540.det • MatrixLinearNs298 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (prodDef_72 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [prodDef_72, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      matrix_linear_eq_lem_6602 c P z j f i (h_integral_hyp_2 · i), matrix_linear_le_lem_1712, le_refl, ite_true]
    simp only [Matrix.smul_apply, MatrixLinearNs298, Matrix.of_apply, diff_det_eq_of_matrix_lem_6, smul_eq_mul]
    ring
  have hN : ∀ k, sumDef_512 P j f k ≤ combinatoricsGraphDef_18 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := matrix_linear_le_lem_106 P j f k
    unfold combinatoricsGraphDef_18
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (IsAbsLtPred12 P 𝓛 k) ^ combinatoricsGraphDef_18 g = 1 := by
    have h_step_hyp_19730 : δ = ∏ k, ev (IsAbsLtPred12 P 𝓛 k) ^ combinatoricsGraphDef_18 g := by
      simp only [δ, ev, mvpolyPolyDerivDef_4, map_prod, map_pow]
    rw [← h_step_hyp_19730]
    exact inv_mul_cancel₀ hδ
  have h_eq_hyp_7502 := hF F _ (fun k => ev (IsAbsLtPred12 P 𝓛 k)) (combinatoricsGraphDef_18 g) (sumDef_512 P j f) δ⁻¹
    (ev (prodDef_72 P 𝓛 j f l i)) hN hinv
  rw [prod_eq_lem_346, hnum] at h_eq_hyp_7502
  have hdiag : ∀ k, ev (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_1048 j f k)) = z.b j f (k, k) := fun k => by
    simp [IsAbsLtPred12, polynomialRingsDef_1048, ev, matrix_linear_le_lem_1712]
  have hunif : ev (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_966 (P.shape f).real)) = u := by
    simp [IsAbsLtPred12, polynomialRingsDef_966, ev, matrix_linear_eq_lem_8032, u, κ]
  simp only [hdiag, hunif] at h_eq_hyp_7502
  have coeff_ne_zero_of_val_lem : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (h_eq_hyp_734 _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_eq_hyp_1366 j).2 f k)
  show ev (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) / δ = _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) =
      ev (prodDef_72 P 𝓛 j f l i) * ∏ k, ev (IsAbsLtPred12 P 𝓛 k) ^ (combinatoricsGraphDef_18 g - sumDef_512 P j f k) := by
    simp [polynomialRingsDef, ev]
  rw [div_eq_inv_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, hnum]
  apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
  linear_combination h_eq_hyp_7502

end Arithmetic2.FixedDegree
