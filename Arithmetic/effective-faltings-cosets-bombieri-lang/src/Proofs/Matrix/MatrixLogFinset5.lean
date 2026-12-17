module

public import Proofs.Matrix.MatrixNormLogEq
import Proofs.Matrix.MatrixLogFinsetIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {y z : A.M.F} {R₀ R₁ e : ℕ}

def aux_decl_172 (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def aux_sym_226 (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem aux_lem_2053 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : matrixDef_16 (aux_decl_172 x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, aux_decl_172, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem aux_le_lem_1019 (hy : aux_sym_10033.AuxNs2652 y R₀) (x : ℚ) (j : ℕ) : (aux_decl_4 y R₀ e).map (aux_decl_172 x R₀ e j) ≤ auxDef_3996 y R₀ := by
  refine le_of_matrix_lem_173 fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem aux_lem_4956 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    aux_decl_174 a c q e j i = aux_sym_226 c (c / a) R₀ e j * (matrixDef_321 (c / a) R₀ * aux_decl_172 (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [aux_eq_lem_258 h, mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [aux_decl_172, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    aux_decl_172, of_apply, ite_eq_left rfl, matrixDef_321, aux_sym_226]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem log_lem_59 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (aux_sym_226 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [aux_sym_226]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : AuxNs273 A) {Γ : A.M.Sub (Fin e)}

theorem log_sum_le_lem_9 {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.AuxNs457 Γ) (aux_sym_10730 : A.AuxNs1526 y)
    (hy : aux_sym_10033.AuxNs2652 y R₀) (aux_sym_403 : A.AuxNs1526 z) (le : Γ ≤ aux_decl_4 y R₀ e)
    (top : Γ.map (aux_decl_174 (a : ℚ) c (2 * R₁) e) ⊔ aux_sym_10033.aux_sym_640 z R₁ = ⊤) {m : ℝ}
    (h_step_27921 : d.matrixLogDef_4 (auxDef_3996 y R₀) (matrixDef_321 (c / a) R₀) ≤ y.aux_sym_181 * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.matrixLogDef_4 (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) (fromCols (aux_decl_174 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_640 z R₁) * Real.log q ≤
      ∑ j, auxDef_3518 z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.aux_sym_181) * Real.log (c / a)) -
        d.aux_sym_8246 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * aux_sym_9945 (4 * R₀ + 3)) +
        3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < aux_sym_226 c (c / a) R₀ e j := fun j => by rw [aux_sym_226]; positivity
  have aux_sym_1139 := aux_eq_lem_753 hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := aux_lem_4866 (matrixDef_321 (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := card_sum_le_of_matrix_lem d hΓ (aux_lem_21374 aux_sym_10730 R₀) aux_sym_1139 (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => aux_sym_403.2 _) (q := q) (fun j => (pos j).ne') (fun j => aux_lem_2053 hx j)
    (fun j => (aux_lem_91 _ le).trans (aux_le_lem_1019 hy _ j))
    (aux_lem_4956 (by positivity) (by positivity) he)
    (by rw [matrix_eq_lem_72, eq_of_matrix_lem_555 hq.ne'.isUnit, AuxStruct26.Sub.aux_lem_78]; exact top)
  have aux_sym_6674 := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    log_card_le_lem_6 d (aux_lem_21374 aux_sym_10730 R₀) aux_sym_1139 (aux_sym_403.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.aux_sym_8246 z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.aux_decl_785 (auxDef_3996 y R₀) (matrixDef_321 (c / a) R₀)
      (z.step (R₁ - j)) - (1 - auxDef_3518 z R₁ j) * (y.aux_sym_181 * Real.log (c / a))) := by
    rw [AuxNs273.aux_sym_8246, finset_sum_eq_lem_166 R₁ fun i => d.aux_decl_785 (auxDef_3996 y R₀) (matrixDef_321 (c / a) R₀) (z.step i) -
      aux_sym_3844.aux_sym_6360 (z.step i) * (y.aux_sym_181 * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [auxDef_3518, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon aux_sym_6674
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at aux_sym_6674
  have count : 2 * R₁ * (m + 3 * aux_sym_9945 (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * aux_sym_9945 (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [aux_sym_10033.aux_sym_640, aux_sym_10033.sum_eq_lem_866, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (aux_sym_6674.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [log_lem_59 ha hc, auxDef_3518]
  linarith

end AuxNs2728
end aux_sym_4249
