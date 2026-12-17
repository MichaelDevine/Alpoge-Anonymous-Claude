import Proofs.General.AuxLemmas937
import Proofs.General.AuxLeLemmas65
import Proofs.General.AuxDefs34
import Proofs.NumberField.NumberFieldFinrankLog19

namespace aux_sym_5167.Flat.One
open E.AuxNs6786 aux_sym_5167.aux_sym_10058.AuxNs21 AuxNs477 AuxNs477.AuxNs306
open AuxNs258 (aux_lem_22129)
open AuxStruct14 (aux_lem_6451)

def auxDef_4539 (t : ℕ) : ℕ :=
  auxDef_13794 (auxDef_4753 (order (t + 1)) (7 * aux_decl_297 (t + 1))) (aux_sym_327 (t + 1)) + auxDef_1331 t

theorem le_of_coeff_lem_2 (coeff : AuxNs6109) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    auxDef_5922 (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ AuxNs1162 0 (36 * l + 754) 10 (auxDef_4539 t) := by
  have aux_sym_4847 : auxDef_10092 3 = 61 := rfl
  have el : auxDef_3824 61 3 (t + 1) = l := by rw [auxDef_3824, ← hl]; ring
  have hr₂ : 2 * auxDef_4097 3 (t + 1) ≤ l := by rw [auxDef_4097]; omega
  have hy : 20 ≤ l := by omega
  have D : AuxNs1162 0 (36 * l + 754) 0 (auxDef_1331 t) :=
    aux_lem_13695 ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [auxDef_4539, auxDef_13794, aux_decl_297, aux_sym_327, order, aux_decl_250, aux_sym_5647, aux_sym_4847, el]
  clear hl el
  generalize auxDef_4097 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @aux_lem_2205 0 l hy
  have n₁ := @aux_lem_2205 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, AuxNs1162 0 l c x → c ≤ 60 → AuxNs1162 0 (2 * l + 60) 0 x := fun h hc => aux_lem_22129 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : AuxNs1162 0 l 0 l := aux_lem_13695 Nat.lt_two_pow_self.le
  have R : AuxNs1162 0 l 0 r := L.aux_sym_224 hr
  have m0 : 2 * auxDef_9730 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [auxDef_9730, auxDef_716, pow_succ]
    omega
  have M : AuxNs1162 0 l 11 (auxDef_9730 3 l + 1) := (aux_lem_13695 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * auxDef_9730 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : AuxNs1162 0 (2 * l + 60) 0 (auxDef_9187 3 l) := aux_lem_22129 (aux_lem_6451
    ((((n₀ 2).mul (T.mul (L.add (n₀ (auxDef_8804 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : AuxNs1162 0 l 22 (auxDef_12073 61 l (auxDef_9730 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : AuxNs1162 0 (2 * l + 60) 20 (aux_sym_5667 (20 * r ^ 2 * auxDef_12073 61 l (auxDef_9730 3 l) + auxDef_9187 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : auxDef_9730 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (auxDef_9730 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := aux_lem_22129 (aux_lem_27272 (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((aux_lem_22129 Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @aux_lem_2205 0 (36 * l + 754) (by omega)
  exact ⟨(aux_le_lem_8012 (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (aux_lem_22129 Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem of_coeff_lem_4 (coeff : AuxNs6109)
    (h : SlopeOneWithInternal auxDef_1331 auxDef_4539 fun t => auxDef_5922 (order (t + 1))) : SlopeOneExplicit2 := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := le_of_coeff_lem_2 coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have aux_sym_8326 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : auxDef_4539 t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) aux_sym_8326))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem aux_lem_10555 (h : SlopeOneExplicit2) : aux_sym_10058.aux_sym_388.InequalityFixedDegreeInternal := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end aux_sym_5167.Flat.One
