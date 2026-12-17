module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix10

@[expose] public section

namespace AuxNs3019

open Matrix
open scoped MatrixGroups

open Classical in
private theorem aux_sym_2254 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (aux_sym_5431 W σ) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := W)
    (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

open Classical in
private theorem eq_zero_of_zmod_lem_16 {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

open Classical in
private theorem matrix_det_ne_zero_of_weierstrass_lem_2 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he : weierstrassZmodDef_3 W p e) (he₀ : weierstrassZmodDef_3 W p e₀) :
    ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod p), Q.det ≠ 0 ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  have hmem : ∀ v, ∃ w, e₀ w = e v := fun v =>
    AddMonoidHom.mem_range.mp (he₀.2 _ (by rw [← map_nsmul, eq_zero_of_zmod_lem_16, map_zero]))
  choose B hB using hmem
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := B
      map_zero' := he₀.1 (by rw [hB, map_zero, map_zero])
      map_add' := fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB]) }
  set Q := LinearMap.toMatrix' (B'.toZModLinearMap p) with h_step_49587
  have hQ : ∀ v, e v = e₀ (Q *ᵥ v) := fun v => by
    rw [h_step_49587, LinearMap.toMatrix'_mulVec]
    exact (hB v).symm
  refine ⟨Q, ?_, hQ⟩
  have hinj : Function.Injective Q.mulVec := fun v w hvw => he.1 (by rw [hQ v, hQ w, hvw])
  exact ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

open Classical in
theorem of_weierstrass_number_field_lem_5
    (h : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime],
      W.Δ ≠ 0 → 3 ≤ p → ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (ζ : AlgebraicClosure F),
        weierstrassZmodDef_3 W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ ∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) :
    weierstrassNumberFieldMatrixDef_13 := by
  intro F _ _ W p _ hΔ e he ζ hζ σ M hM
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h_step_16985 : Function.Injective M.mulVec := fun v w hvw =>
    he.1 (aux_sym_2254 W σ (by rw [hM, hM, hvw]))
  rcases lt_or_ge p 3 with hp3 | hp3
  · obtain rfl : p = 2 := by have := hp.two_le; omega
    have aux_sym_6395 : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp h_step_16985)
    have h1 : M.det.val = 1 := by
      have hlt := ZMod.val_lt M.det
      have h0 : M.det.val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]
        exact aux_sym_6395.ne_zero
      omega
    rw [h1, pow_one, hζ.eq_neg_one_of_two_right, map_neg, map_one]
  · obtain ⟨e₀, h_step_10285, he₀, h_step_48321, hact⟩ := h F W p hΔ hp3
    obtain ⟨t, g, h_step_25150, hσ⟩ := hact σ
    obtain ⟨Q, hQ, h_step_284⟩ := matrix_det_ne_zero_of_weierstrass_lem_2 he he₀
    have h_step_47478 : Q * M = g.1ᵀ * diagonal ![1, t] * Q := by
      refine Matrix.ext_iff_mulVec.mpr fun v => he₀.1 ?_
      rw [← Matrix.mulVec_mulVec, ← h_step_284, ← hM, h_step_284, hσ, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
      congr 2
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    have aux_sym_6395 : M.det = t := by
      have hd := congrArg Matrix.det h_step_47478
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe,
        Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at hd
      exact mul_left_cancel₀ hQ (hd.trans (mul_comm _ _))
    obtain ⟨k, -, rfl⟩ := h_step_48321.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [aux_sym_6395, map_pow, h_step_25150, ← pow_mul, ← pow_mul, mul_comm]

end AuxNs3019
