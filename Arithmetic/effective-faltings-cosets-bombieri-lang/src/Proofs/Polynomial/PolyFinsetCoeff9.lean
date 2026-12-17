module

public import Proofs.NumberField.NumberFieldPolyFinrank25
import Proofs.Polynomial.PolyFinset3

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_5167.V.aux_sym_7037

private noncomputable def polyFinsetProdDef_8 (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem aux_eq_lem_7796 (J : ℕ) :
    (polyFinsetProdDef_8 J).map (Int.castRingHom ℚ) = polyFinsetProdDef_9 J := by
  simp [polyFinsetProdDef_8, polyFinsetProdDef_9, Polynomial.map_prod]

private theorem poly_eq_lem_137 (J : ℕ) : (polyFinsetProdDef_8 J).natDegree = J := by
  rw [polyFinsetProdDef_8, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem coeff_le_of_poly_lem_18 {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem coeff_le_lem_23 (J k : ℕ) :
    |(polyFinsetProdDef_8 J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [polyFinsetProdDef_8, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [polyFinsetProdDef_8, Finset.prod_range_succ, ← polyFinsetProdDef_8, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := coeff_le_of_poly_lem_18 (by positivity) ih k
    calc |(polyFinsetProdDef_8 J * X).coeff k - (J : ℤ) * (polyFinsetProdDef_8 J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem aux_lem_31740 {g J : ℕ} (aux_sym_5952 : J ≤ g) :
    AuxNs4962 (max g ((g + 1) ^ g)) (polyFinsetProdDef_8 J) := by
  refine ⟨(poly_eq_lem_137 J).le.trans (aux_sym_5952.trans (le_max_left _ _)), fun k => ?_⟩
  refine (coeff_le_lem_23 J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) aux_sym_5952)
  exact_mod_cast this.trans (le_max_right _ _)

theorem aux_lem_17841 : auxDef_7368 := by
  intro G G' hL hS g d J hd aux_sym_5952 F _ _ hF x hx
  have h_step_48755 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (h_step_48755.aux_sym_582 1 g) (le_trans ?_ (h_step_48755.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (h_step_48755.aux_le_lem_6 hg₁) (by norm_num)
  have aux_sym_5060 := aux_eq_lem_7796 J
  have h := hS _ d (polyFinsetProdDef_8 J) (hd.trans (le_max_left _ _)) (aux_lem_31740 aux_sym_5952)
    (aux_sym_5060 ▸ (aux_lem_1452 J).1) F hF x (by rwa [aux_sym_5060])
  rw [aux_sym_5060] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := aux_sym_6339 x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end AuxNs3019.AuxNs1893
