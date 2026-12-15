module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem ideal_zmod_iff_lem_4 (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private theorem norm_le_lem_398 (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  set X : ℤ_[p] := ⟨x, hx⟩
  have hX : x = X := rfl
  by_contra! hy
  have hc : ‖((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ < ‖y‖ := (PadicInt.norm_le_one _).trans_lt hy
  have matrix_linear_le_lem_250 : ‖y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ = ‖y‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne', max_eq_left hc.le]
  have hr : y * (y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])) =
      ((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p]) := by
    rw [Affine.equation_iff, hX] at h
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at h
    push_cast
    linear_combination h
  have hb : ‖((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p])‖ ≤ 1 :=
    PadicInt.norm_le_one _
  have := congrArg norm hr
  rw [norm_mul, matrix_linear_le_lem_250] at this
  nlinarith

private theorem abelian_heights_dvd_lem_48 (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hs : IsNormIffPred W x y) :
    (p : ℤ_[p]) ∣ W.Δ := by
  obtain ⟨hx, h_lt_hyp_644, h_ne_zero_hyp_1302⟩ := hs
  set X : ℤ_[p] := ⟨x, hx⟩
  set Y : ℤ_[p] := ⟨y, norm_le_lem_398 W h hx⟩
  have hX : x = algebraMap ℤ_[p] ℚ_[p] X := rfl
  have hY : y = algebraMap ℤ_[p] ℚ_[p] Y := rfl
  rw [hX, hY, baseChange, Affine.map_equation _ (FaithfulSMul.algebraMap_injective _ _)] at h
  have h_zmod_hyp_18 : PadicInt.toZMod (2 * Y + W.a₁ * X + W.a₃) = 0 := by
    rw [ideal_zmod_iff_lem_4, PadicInt.norm_def]
    push_cast
    exact h_lt_hyp_644
  have h_has_sum_hyp_2 : PadicInt.toZMod (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) = 0 := by
    rw [ideal_zmod_iff_lem_4, PadicInt.norm_def]
    push_cast
    exact h_ne_zero_hyp_1302
  by_contra hΔ
  have h_step_hyp_55418 : (W.map PadicInt.toZMod).Δ ≠ 0 := by
    rw [map_Δ, Ne, ideal_zmod_iff_lem_4, PadicInt.norm_lt_one_iff_dvd]
    exact hΔ
  have hns := ((W.map PadicInt.toZMod).toAffine.equation_iff_nonsingular_of_Δ_ne_zero h_step_hyp_55418).1
    (h.map PadicInt.toZMod)
  rw [Affine.nonsingular_iff'] at hns
  simp only [map_a₁, map_a₂, map_a₃, map_a₄] at hns
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h_zmod_hyp_18 h_has_sum_hyp_2
  exact hns.2.elim (· h_has_sum_hyp_2) (· h_zmod_hyp_18)

open Classical in
theorem abelian_heights_eq_lem_328 : IsPrimeDvdPred30 := by
  intro p _ W hΔ
  have huniv : nonsingularPoints W = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ h hP ↦ fun hs ↦ hΔ (abelian_heights_dvd_lem_48 W h.1 hs)
  rw [localIndex, huniv, AddSubgroup.closure_univ, AddSubgroup.index_top]

end Corollaries
