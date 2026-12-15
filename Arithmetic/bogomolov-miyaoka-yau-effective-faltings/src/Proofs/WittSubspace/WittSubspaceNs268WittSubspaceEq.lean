module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs268
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.MatrixLinearNs1664

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem witt_subspace_eq_of_inf_place_lem_16 (v : InfinitePlace F) : ¬ IsNonarchimedean v.1 := by
  intro h
  have h2 := h 1 1
  have e2 : v.1 ((1 : F) + 1) = 2 := by
    have h2' := v.map_natCast 2
    rw [Nat.cast_ofNat] at h2'
    rw [one_add_one_eq_two]
    exact h2'
  have e1 : v.1 (1 : F) = 1 := map_one v.1
  rw [e2, e1, max_self] at h2
  norm_num at h2

private theorem fin_place_le_lem_16 (v : FinitePlace F) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

private theorem mvpoly_poly_fin_place_le_lem (v : FinitePlace F) (n : ℕ) : v.1 (n : F) ≤ 1 :=
  (fin_place_le_lem_16 v).apply_natCast_le_one (by simp) (map_one v.1)

private theorem inf_place_fin_place_lt_lem (v : FinitePlace F) {n : ℕ} (hn : n ≠ 0) : 0 < v.1 (n : F) :=
  v.1.pos (Nat.cast_ne_zero.mpr hn)
def absDef_466 : Place F → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr v => v.1

def tensorLiouvilleDef_6 (g : ℕ) : Place F → ℚ
  | .inl _ => (g.factorial : ℚ)⁻¹
  | .inr _ => g.factorial

theorem matrix_linear_eq_lem_3682 (g : ℕ) (w : Place F) : tensorLiouvilleDef_6 g w = g.factorial ∨ tensorLiouvilleDef_6 g w = (g.factorial : ℚ)⁻¹ := by
  cases w with
  | inl _ => exact Or.inr rfl
  | inr _ => exact Or.inl rfl

theorem witt_subspace_le_lem_592 (w : Place F) (g : ℕ) (x : F) (hx : w.norm x ≤ w.bound (factorial_2 g)) :
    absDef_466 w (x * (tensorLiouvilleDef_6 g w : F)) ≤ 1 := by
  have hpos : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  cases w with
  | inl v =>
    have hn : v.1 (g.factorial : F) = g.factorial := v.map_natCast _
    simp only [Place.norm, Place.bound, Arithmetic2.CompleteVarieties.factorial_2, PNat.mk_coe] at hx
    change v.1 x ^ v.mult ≤ max (v.1 (g.factorial : F) ^ v.mult) (v.1 (g.factorial : F) ^ v.mult)⁻¹ at hx
    rw [hn] at hx
    have h1 : (1 : ℝ) ≤ (g.factorial : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast g.factorial_pos)
    have hmax : max ((g.factorial : ℝ) ^ v.mult) ((g.factorial : ℝ) ^ v.mult)⁻¹ = (g.factorial : ℝ) ^ v.mult :=
      max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)
    rw [hmax, pow_le_pow_iff_left₀ (v.1.nonneg x) hpos.le InfinitePlace.mult_ne_zero] at hx
    change v.1 (x * (((g.factorial : ℚ)⁻¹ : ℚ) : F)) ≤ 1
    rw [map_mul, Rat.cast_inv, Rat.cast_natCast, map_inv₀, hn, mul_inv_le_iff₀ hpos, one_mul]
    exact hx
  | inr v =>
    simp only [Place.norm, Place.bound, Arithmetic2.CompleteVarieties.factorial_2, PNat.mk_coe] at hx
    change v.1 x ≤ max (v.1 (g.factorial : F)) (v.1 (g.factorial : F))⁻¹ at hx
    have hle := mvpoly_poly_fin_place_le_lem v g.factorial
    have hp := inf_place_fin_place_lt_lem v g.factorial_ne_zero
    rw [max_eq_right (hle.trans (one_le_inv₀ hp |>.mpr hle))] at hx
    change v.1 (x * (((g.factorial : ℚ)) : F)) ≤ 1
    rw [map_mul, Rat.cast_natCast]
    calc v.1 x * v.1 (g.factorial : F) ≤ (v.1 (g.factorial : F))⁻¹ * v.1 (g.factorial : F) :=
          mul_le_mul_of_nonneg_right hx hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'

theorem witt_subspace_le_lem_1012 (w : Place F) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (x : F)
    (h : absDef_466 w (N : F) ≤ matrixLinearDef_886 (absDef_466 w) M * absDef_466 w x) :
    1 ≤ w.bound (factorial_2 M) * w.norm x := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_15454 : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases w with
  | inl v =>
    change v.1 (N : F) ≤ matrixLinearDef_886 v.1 M * v.1 x at h
    have h_step_hyp_38658 : v.1 (N : F) = N := v.map_natCast N
    simp only [matrixLinearDef_886, witt_subspace_eq_of_inf_place_lem_16 v, ↓reduceIte, h_step_hyp_38658] at h
    simp only [Place.norm, Place.bound, Arithmetic2.CompleteVarieties.factorial_2, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F) ^ v.mult) (v.1 (M.factorial : F) ^ v.mult)⁻¹ * v.1 x ^ v.mult
    have h_step_hyp_61964 : v.1 (M.factorial : F) = M.factorial := v.map_natCast _
    rw [h_step_hyp_61964]
    have hM : (M : ℝ) ≤ M.factorial := by exact_mod_cast Nat.self_le_factorial M
    have prop_fld_1538 : (0 : ℝ) ≤ M := by positivity
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) ≤ ((M : ℝ) * v.1 x) ^ v.mult := one_le_pow₀ (hN1.trans h)
      _ = (M : ℝ) ^ v.mult * v.1 x ^ v.mult := mul_pow _ _ _
      _ ≤ (M.factorial : ℝ) ^ v.mult * v.1 x ^ v.mult :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ prop_fld_1538 hM _) (pow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _)
  | inr v =>
    change v.1 (N : F) ≤ matrixLinearDef_886 v.1 M * v.1 x at h
    simp only [matrixLinearDef_886, fin_place_le_lem_16 v, ↓reduceIte, one_mul] at h
    simp only [Place.norm, Place.bound, Arithmetic2.CompleteVarieties.factorial_2, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F)) (v.1 (M.factorial : F))⁻¹ * v.1 x
    have hp := inf_place_fin_place_lt_lem v M.factorial_ne_zero
    have log_height_le_lem_26 : v.1 (M.factorial : F) ≤ v.1 (N : F) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.1.nonneg _) (mvpoly_poly_fin_place_le_lem v k)
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) = (v.1 (M.factorial : F))⁻¹ * v.1 (M.factorial : F) := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (v.1 (M.factorial : F))⁻¹ * v.1 x :=
          mul_le_mul_of_nonneg_left (log_height_le_lem_26.trans h) (inv_nonneg.mpr hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end Arithmetic2.CompleteVarieties.WittSubspaceNs268
