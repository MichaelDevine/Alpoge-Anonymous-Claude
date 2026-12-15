module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_38 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (mvpolyPolyMvpolyDef_204 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [mvpolyPolyMvpolyDef_204, coeff_map, h0]

private theorem weighted_homog_deriv_prop_lem {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homog_prop_lem_36 {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {δ : ℕ} (c : CoreArithmeticNs2718 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem weighted_homog_prop_of_mvpoly_poly_lem_20 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (CoreArithmeticNs2920 p l m Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w := by
  have h0 := weighted_homog_deriv_prop_lem (weighted_homog_prop_of_mvpoly_poly_lem_38 (p := p) hΦ) 0
  have h1 := weighted_homog_deriv_prop_lem (weighted_homog_prop_of_mvpoly_poly_lem_38 (p := p) hΦ) 1
  have e0 : Arithmetic2.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic2.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (weighted_homog_prop_lem_36 _ h0).add (weighted_homog_prop_lem_36 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : CoreArithmeticNs2920 p 0 m Φ = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by simp [CoreArithmeticNs2920]
      rw [this]
      exact weighted_homog_prop_lem_36 _ h1
    · refine ⟨δ - a, ?_⟩
      have : CoreArithmeticNs2920 p l 0 Φ = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := by simp [CoreArithmeticNs2920]
      rw [this]
      exact weighted_homog_prop_lem_36 _ h0

private theorem deriv_zmod_eq_of_mvpoly_poly_lem_2 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    CoreArithmeticNs2920 p l m Φ ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) ^ p +
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) ^ p := by
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p)).injective p
  rw [CoreArithmeticNs2920, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (CoreArithmeticNs2718 p)),
    ← map_pow (algebraMap (ZMod p) (CoreArithmeticNs2718 p)), ZMod.pow_card, ZMod.pow_card]

theorem polynomial_rings_eq_lem_7324 (h_step_hyp_7112 : IsMvpolyPolyWeightedHomogExistsPred32) : IsMvpolyPolyWeightedHomogEqZeroPred4 := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (MatrixLinearNs1918 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
  obtain ⟨w, hw⟩ := weighted_homog_prop_of_mvpoly_poly_lem_20 (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (h_step_hyp_7112 p a b δ Φ).2 hΦ l m
  refine ⟨CoreArithmeticNs2920 p l m Φ ^ p,
    C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [deriv_zmod_eq_of_mvpoly_poly_lem_2, polyZmodMvpolyDef, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end Arithmetic2.Roth.WittSubspaceNs1056
