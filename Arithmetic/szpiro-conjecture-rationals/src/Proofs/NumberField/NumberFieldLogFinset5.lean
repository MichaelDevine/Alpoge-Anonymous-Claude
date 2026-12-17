import Proofs.Computability.ExpComputableProd
import Proofs.Computability.Computable51

namespace aux_sym_5167.D.AuxNs2861

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def AuxNs4489 (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.aux_sym_60 (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.aux_lem_16339 (h : Poly y e a) : AuxNs4489 y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.aux_sym_10904 (h : Poly y e a) : AuxNs4489 y e a := Nat.lt_two_pow_self.le.trans h.aux_lem_16339
theorem AuxNs4489.mono (h : AuxNs4489 y e a) (he : e ≤ e') : AuxNs4489 y e' a := h.trans (Poly.aux_lem_16339 (Poly.mono le_rfl he))
theorem AuxNs4489.mul (h : AuxNs4489 y e a) (h' : AuxNs4489 y e' b) : AuxNs4489 y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).aux_lem_16339
theorem AuxNs4489.add (h : AuxNs4489 y e a) (h' : AuxNs4489 y e' b) : AuxNs4489 y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (AuxNs4489.mul (y := y) le_rfl le_rfl)
theorem AuxNs4489.aux_sym_60 (h : AuxNs4489 y e a) : AuxNs4489 y e (a - b) := (Nat.sub_le _ _).trans h
theorem AuxNs4489.pow (h : AuxNs4489 y e a) (h' : Poly y e' b) : AuxNs4489 y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').aux_lem_16339
theorem AuxNs4489.aux_decl_18 (h : Poly y e a) : AuxNs4489 y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.aux_sym_10904.pow h)

theorem aux_le_lem_2545 (a N d : ℕ) :
    aux_sym_3344 aux_sym_319.auxDef_26 aux_sym_10515 (auxDef_13742 auxDef_4872) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have aux_sym_10896 := ha.aux_sym_10904
  have aux_sym_2971 := hN.aux_sym_10904
  have aux_sym_7311 := hd.aux_sym_10904
  generalize a + N + d = y at ha hN hd aux_sym_10896 aux_sym_2971 aux_sym_7311 ⊢
  have h : Poly y 190 (aux_sym_10515 (aux_sym_825 a N d)) ∧ AuxNs4489 y 100 (auxDef_13742 auxDef_4872 a N d) := by
    delta aux_sym_10515 auxDef_4974 aux_decl_541 aux_sym_1105 aux_sym_825 aux_sym_1615 auxDef_13742 auxDef_4765 auxDef_7748 auxDef_14258 auxDef_9253 auxDef_10309 auxDef_6623 auxDef_10293
      auxDef_8448 auxDef_4872 auxDef_9252 auxDef_13512 auxDef_10432 auxDef_8193 auxDef_5863 auxDef_12128
      aux_decl_457 aux_sym_4230
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply AuxNs4489.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.aux_sym_60 | apply Poly.pow | apply AuxNs4489.add
          | apply AuxNs4489.mul | apply AuxNs4489.aux_sym_60 | apply AuxNs4489.pow | apply AuxNs4489.aux_decl_18 | apply Poly.aux_sym_10904
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : AuxNs4489 y _ (aux_sym_319.auxDef_26 (aux_sym_10515 (aux_sym_825 a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.aux_lem_16339
  have one : AuxNs4489 y 1 1 := (Poly.const 1 one_le_two).aux_sym_10904
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.aux_sym_10904)).add one)).mono (by norm_num)

end aux_sym_5167.D.AuxNs2861

namespace aux_sym_5167.D

theorem aux_lem_32707 : aux_sym_2011 fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (aux_lem_23953 aux_sym_319.aux_lem_16770 aux_lem_2367 (aux_lem_12411 aux_lem_11426) aux_lem_1169 aux_lem_19366 a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (AuxNs2861.aux_le_lem_2545 a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ aux_sym_4157.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ coeffSumDef G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ mvpolyCoeffSumDef lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := aux_sym_349.aux_le_lem_4573 F
        linarith [h₀ α, h₀ β]))

end aux_sym_5167.D
