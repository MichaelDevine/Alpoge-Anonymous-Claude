module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

private theorem eval_of_poly_lem_6 (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem finset_card_eq_of_poly_lem (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = aux_sym_6625 f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (eval_of_poly_lem_6 f n), aux_sym_6625,
    Nat.count_eq_card_filter_range]

private theorem eq_of_poly_lem_204 (f : ℤ[X]) (n X : ℕ) :
    polyFinsetCardDef_15 f n (X + n) = polyFinsetCardDef_15 f n X + aux_sym_6625 f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [polyFinsetCardDef_15, polyFinsetCardDef_15, hI, hI, ← finset_card_eq_of_poly_lem f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem eq_of_poly_lem_197 (f : ℤ[X]) (n Q R : ℕ) :
    polyFinsetCardDef_15 f n (n * Q + R) = Q * aux_sym_6625 f n + polyFinsetCardDef_15 f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, eq_of_poly_lem_204, ih]
    ring

private theorem le_of_poly_lem_67 (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : polyFinsetCardDef_15 f n X ≤ aux_sym_6625 f n := by
  have h := eq_of_poly_lem_197 f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : polyFinsetCardDef_15 f n 0 = 0 := by simp [polyFinsetCardDef_15]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem aux_lem_12102 : polyDef_98 := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := le_of_poly_lem_67 f n R hR
  have hc : polyFinsetCardDef_15 f n X = Q * aux_sym_6625 f n + polyFinsetCardDef_15 f n R := by
    rw [hX]; exact eq_of_poly_lem_197 f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_55049 : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * aux_sym_6625 f n / n = Q * aux_sym_6625 f n + R * aux_sym_6625 f n / n := by
    rw [h_step_55049]; field_simp
  have hρ : (0 : ℝ) ≤ aux_sym_6625 f n := by positivity
  have h_step_11261 : (R : ℝ) * aux_sym_6625 f n / n ≤ aux_sym_6625 f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have h_step_12408 : (0 : ℝ) ≤ R * aux_sym_6625 f n / n := by positivity
  have hD' : (polyFinsetCardDef_15 f n R : ℝ) ≤ aux_sym_6625 f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (polyFinsetCardDef_15 f n R) : (0 : ℝ) ≤ _)]

end aux_sym_5167.AuxNs6011
