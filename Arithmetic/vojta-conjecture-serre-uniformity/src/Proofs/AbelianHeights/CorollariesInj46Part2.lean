module
public import Proofs.AbelianHeights.CorollariesMatrixDetPrimePart2

@[expose] public section

namespace Corollaries

open Matrix
open scoped MatrixGroups

open Classical in
private theorem inj_prop_lem_46 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (schemesCurvesDef_452 W σ) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := W)
    (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

open Classical in
private theorem matrix_det_exists_of_zmod_lem {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

open Classical in
private theorem matrix_det_ne_zero_of_prime_lem {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he : IsInjZmodEqZeroPred W p e) (he₀ : IsInjZmodEqZeroPred W p e₀) :
    ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod p), Q.det ≠ 0 ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  have hmem : ∀ v, ∃ w, e₀ w = e v := fun v =>
    AddMonoidHom.mem_range.mp (he₀.2 _ (by rw [← map_nsmul, matrix_det_exists_of_zmod_lem, map_zero]))
  choose B hB using hmem
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := B
      map_zero' := he₀.1 (by rw [hB, map_zero, map_zero])
      map_add' := fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB]) }
  set Q := LinearMap.toMatrix' (B'.toZModLinearMap p) with h_step_hyp_55996
  have hQ : ∀ v, e v = e₀ (Q *ᵥ v) := fun v => by
    rw [h_step_hyp_55996, LinearMap.toMatrix'_mulVec]
    exact (hB v).symm
  refine ⟨Q, ?_, hQ⟩
  have hinj : Function.Injective Q.mulVec := fun v w hvw => he.1 (by rw [hQ v, hQ w, hvw])
  exact ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

open Classical in
theorem abelian_heights_prop_of_prime_zmod_lem_4
    (h : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime],
      W.Δ ≠ 0 → 3 ≤ p → ∃ (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (ζ : AlgebraicClosure F),
        IsInjZmodEqZeroPred W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ ∀ a, schemesCurvesDef_452 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) :
    MatrixDetPrimeStruct := by
  intro F _ _ W p _ hΔ e he ζ hζ σ M hM
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h_inj_hyp_104 : Function.Injective M.mulVec := fun v w hvw =>
    he.1 (inj_prop_lem_46 W σ (by rw [hM, hM, hvw]))
  rcases lt_or_ge p 3 with hp3 | hp3
  · obtain rfl : p = 2 := by have := hp.two_le; omega
    have diff_det_eq_of_matrix_lem_6 : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp h_inj_hyp_104)
    have h1 : M.det.val = 1 := by
      have hlt := ZMod.val_lt M.det
      have h0 : M.det.val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]
        exact diff_det_eq_of_matrix_lem_6.ne_zero
      omega
    rw [h1, pow_one, hζ.eq_neg_one_of_two_right, map_neg, map_one]
  · obtain ⟨e₀, h_step_hyp_11688, he₀, h_norm_hyp_150, hact⟩ := h F W p hΔ hp3
    obtain ⟨t, g, h_step_hyp_28446, hσ⟩ := hact σ
    obtain ⟨Q, hQ, h_step_hyp_368⟩ := matrix_det_ne_zero_of_prime_lem he he₀
    have h_eq_hyp_8270 : Q * M = g.1ᵀ * diagonal ![1, t] * Q := by
      refine Matrix.ext_iff_mulVec.mpr fun v => he₀.1 ?_
      rw [← Matrix.mulVec_mulVec, ← h_step_hyp_368, ← hM, h_step_hyp_368, hσ, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
      congr 2
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    have diff_det_eq_of_matrix_lem_6 : M.det = t := by
      have hd := congrArg Matrix.det h_eq_hyp_8270
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe,
        Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at hd
      exact mul_left_cancel₀ hQ (hd.trans (mul_comm _ _))
    obtain ⟨k, -, rfl⟩ := h_norm_hyp_150.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [diff_det_eq_of_matrix_lem_6, map_pow, h_step_hyp_28446, ← pow_mul, ← pow_mul, mul_comm]

end Corollaries
