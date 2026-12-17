module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1730
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_6479

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem of_place_lem_5 (v : InfinitePlace F) : ¬ IsNonarchimedean v.1 := by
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

private theorem of_place_lem_12 (v : FinitePlace F) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

private theorem aux_sym_5597 (v : FinitePlace F) (n : ℕ) : v.1 (n : F) ≤ 1 :=
  (of_place_lem_12 v).apply_natCast_le_one (by simp) (map_one v.1)

private theorem lt_of_place_lem_22 (v : FinitePlace F) {n : ℕ} (hn : n ≠ 0) : 0 < v.1 (n : F) :=
  v.1.pos (Nat.cast_ne_zero.mpr hn)
def auxDef_11163 : aux_sym_9762 F → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr v => v.1

def aux_sym_226 (g : ℕ) : aux_sym_9762 F → ℚ
  | .inl _ => (g.factorial : ℚ)⁻¹
  | .inr _ => g.factorial

theorem aux_sym_3075 (g : ℕ) (w : aux_sym_9762 F) : aux_sym_226 g w = g.factorial ∨ aux_sym_226 g w = (g.factorial : ℚ)⁻¹ := by
  cases w with
  | inl _ => exact Or.inr rfl
  | inr _ => exact Or.inl rfl

theorem le_of_norm_lem_8 (w : aux_sym_9762 F) (g : ℕ) (x : F) (hx : w.norm x ≤ w.bound (aux_decl_18 g)) :
    auxDef_11163 w (x * (aux_sym_226 g w : F)) ≤ 1 := by
  have hpos : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  cases w with
  | inl v =>
    have hn : v.1 (g.factorial : F) = g.factorial := v.map_natCast _
    simp only [aux_sym_9762.norm, aux_sym_9762.bound, aux_sym_5167.AuxNs416.aux_decl_18, PNat.mk_coe] at hx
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
    simp only [aux_sym_9762.norm, aux_sym_9762.bound, aux_sym_5167.AuxNs416.aux_decl_18, PNat.mk_coe] at hx
    change v.1 x ≤ max (v.1 (g.factorial : F)) (v.1 (g.factorial : F))⁻¹ at hx
    have hle := aux_sym_5597 v g.factorial
    have hp := lt_of_place_lem_22 v g.factorial_ne_zero
    rw [max_eq_right (hle.trans (one_le_inv₀ hp |>.mpr hle))] at hx
    change v.1 (x * (((g.factorial : ℚ)) : F)) ≤ 1
    rw [map_mul, Rat.cast_natCast]
    calc v.1 x * v.1 (g.factorial : F) ≤ (v.1 (g.factorial : F))⁻¹ * v.1 (g.factorial : F) :=
          mul_le_mul_of_nonneg_right hx hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'

theorem norm_le_lem_236 (w : aux_sym_9762 F) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (x : F)
    (h : auxDef_11163 w (N : F) ≤ aux_decl_754 (auxDef_11163 w) M * auxDef_11163 w x) :
    1 ≤ w.bound (aux_decl_18 M) * w.norm x := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_56173 : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases w with
  | inl v =>
    change v.1 (N : F) ≤ aux_decl_754 v.1 M * v.1 x at h
    have h_step_34140 : v.1 (N : F) = N := v.map_natCast N
    simp only [aux_decl_754, of_place_lem_5 v, ↓reduceIte, h_step_34140] at h
    simp only [aux_sym_9762.norm, aux_sym_9762.bound, aux_sym_5167.AuxNs416.aux_decl_18, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F) ^ v.mult) (v.1 (M.factorial : F) ^ v.mult)⁻¹ * v.1 x ^ v.mult
    have h_step_54861 : v.1 (M.factorial : F) = M.factorial := v.map_natCast _
    rw [h_step_54861]
    have hM : (M : ℝ) ≤ M.factorial := by exact_mod_cast Nat.self_le_factorial M
    have aux_sym_7333 : (0 : ℝ) ≤ M := by positivity
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) ≤ ((M : ℝ) * v.1 x) ^ v.mult := one_le_pow₀ (hN1.trans h)
      _ = (M : ℝ) ^ v.mult * v.1 x ^ v.mult := mul_pow _ _ _
      _ ≤ (M.factorial : ℝ) ^ v.mult * v.1 x ^ v.mult :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ aux_sym_7333 hM _) (pow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _)
  | inr v =>
    change v.1 (N : F) ≤ aux_decl_754 v.1 M * v.1 x at h
    simp only [aux_decl_754, of_place_lem_12 v, ↓reduceIte, one_mul] at h
    simp only [aux_sym_9762.norm, aux_sym_9762.bound, aux_sym_5167.AuxNs416.aux_decl_18, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F)) (v.1 (M.factorial : F))⁻¹ * v.1 x
    have hp := lt_of_place_lem_22 v M.factorial_ne_zero
    have aux_sym_2075 : v.1 (M.factorial : F) ≤ v.1 (N : F) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.1.nonneg _) (aux_sym_5597 v k)
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) = (v.1 (M.factorial : F))⁻¹ * v.1 (M.factorial : F) := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (v.1 (M.factorial : F))⁻¹ * v.1 x :=
          mul_le_mul_of_nonneg_left (aux_sym_2075.trans h) (inv_nonneg.mpr hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end aux_sym_5167.AuxNs416.AuxNs1730
