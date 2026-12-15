import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V PolynomialRingsValuesNs4

namespace MatrixLinearNs1504

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_eq_lem_286 {α : Type} [CommMonoid α] (F : PolynomialRingsStruct460 s r φ → α) (a : PolynomialRingsStruct460 s r φ)
    (n : ℕ) : ∏ x, F x ^ matrix_linear_eq_lem_138 a n x = F a ^ n := by
  simp [matrix_linear_eq_lem_138, pow_ite]

theorem prod_eq_lem_346 {α : Type} [CommMonoid α] (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : PolynomialRingsStruct460 s r φ → α) :
    ∏ x, F x ^ sumDef_512 P j f x = F (polynomialRingsDef_966 (P.shape f).real) * ∏ i, F (polynomialRingsDef_1048 j f i) := by
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_eq_lem_286]
  rw [Finset.prod_comm]
  simp only [prod_eq_lem_286, pow_one]

omit [Fintype φ] in
theorem matrix_linear_le_lem_106 (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (x : PolynomialRingsStruct460 s r φ) :
    sumDef_512 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 a 1 x ≤ 1 := fun a => by
    unfold matrix_linear_eq_lem_138; split_ifs <;> simp
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end MatrixLinearNs1504

open MatrixLinearNs1504 in
theorem matrix_linear_ne_lem_102 : MatrixLinearNs1504 := by
  intro h_step_hyp_16372 h_step_hyp_39358 s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) = 0
    simp [polynomialRingsDef, polynomialRingsDef_106, hk']
  · show abelianHeightsDef_36 c x (IsPolynomialRingsLePred192 j f q) = 0
    simp [IsPolynomialRingsLePred192, not_le.mpr hq]
  set F : PolynomialRingsStruct460 s r φ → R := fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)
  have hE : E * ∏ i, F i ^ combinatoricsGraphDef_18 g = 1 := by
    rw [← hden, mul_comm]
    simp [mvpolyPolyDerivDef_4, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_closed_hyp_32; omega
  have hk : ∀ i, sumDef_512 P j f i ≤ combinatoricsGraphDef_18 g := fun i =>
    (matrix_linear_le_lem_106 P j f i).trans (by unfold combinatoricsGraphDef_18; nlinarith)
  have hfr : ∀ (k : PolynomialRingsStruct460 s r φ → ℕ) a,
      abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g k a) = abelianHeightsDef_36 c x a * ∏ i, F i ^ (combinatoricsGraphDef_18 g - k i) := by
    intro k a
    simp only [polynomialRingsDef, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixDef_558 𝓛 j f).map (abelianHeightsDef_36 c x)
  set M := (matrixDef_350 P 𝓛 j f).map (abelianHeightsDef_36 c x)
  have diff_det_eq_of_matrix_lem_6 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show abelianHeightsDef_36 c x (IsPolynomialRingsLePred192 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [IsPolynomialRingsLePred192, hki']
  have h_le_hyp_9414 : ∏ i, F i ^ sumDef_512 P j f i = abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * B.det := by
    rw [prod_eq_lem_346, diff_det_eq_of_matrix_lem_6]; rfl
  set w := E * ∏ i, F i ^ (combinatoricsGraphDef_18 g - sumDef_512 P j f i) with hw
  have hwu : w * (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * B.det) = 1 := by
    have := h_step_hyp_16372 R (PolynomialRingsStruct460 s r φ) F (combinatoricsGraphDef_18 g) (sumDef_512 P j f) E 1 hk hE
    rwa [one_mul, h_le_hyp_9414] at this
  have h_mem_hyp_444 : (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate).map (abelianHeightsDef_36 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (abelianHeightsDef_36 c x) _
  have hcol : ∀ i, abelianHeightsDef_36 c x (prodDef_72 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B.det := by
    intro i
    rw [prodDef_72, map_sub, map_mul, map_mul, map_intCast, map_prod, diff_det_eq_of_matrix_lem_6, ← h_mem_hyp_444]
    rfl
  have hY : ∀ i, E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) =
      w * abelianHeightsDef_36 c x (prodDef_72 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_integral_hyp_2 : ∀ i, E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) =
      abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) := by
    intro i
    have := h_step_hyp_16372 R (PolynomialRingsStruct460 s r φ) F (combinatoricsGraphDef_18 g) 0 E (abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_step_hyp_50976 : M l k = abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * abelianHeightsDef_36 c x (size (P.shape f).real) ^
      P.σ j k * P.matrixDef_10 (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) j l k := by
    show abelianHeightsDef_36 c x (matrixDef_350 P 𝓛 j f l k) = _
    simp only [matrixDef_350, map_mul, map_pow]
    rw [(h_step_hyp_39358 s r φ 𝓛.γ R P c x (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.σ j k *
      P.matrixDef_10 (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) *
      (E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)))) * B i k
  simp only [hY, h_integral_hyp_2, hcol, ← h_step_hyp_50976]
  have key : ∀ i, (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B.det)) +
      ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i)) * B i k =
      abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end Arithmetic2.FixedDegree
