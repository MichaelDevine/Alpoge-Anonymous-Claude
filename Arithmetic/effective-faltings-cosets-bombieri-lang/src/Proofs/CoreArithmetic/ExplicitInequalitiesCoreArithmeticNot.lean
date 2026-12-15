module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

namespace CoreArithmeticNs1724

private lemma core_arithmetic_not_lem_26 (hR : IsCoprimeExistsPred30) (hT : CoreArithmeticNs1476)
    (K : ℕ → ℕ) (hK : IsCoreArithmeticEqPred1018 K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, h_le_hyp_8708⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY h_le_hyp_8708 hN

end CoreArithmeticNs1724

open CoreArithmeticNs1724 in
theorem core_arithmetic_ne_zero_lem_342 : CoreArithmeticNs1724 := by
  intro h_le_hyp_13582 val_fld_5644 h_step_hyp_53540 hV4 val_fld_2790 val_fld_1524 K κ C hK hC N hN a b a' b' hab hab' heq
  unfold coreArithmeticDef_772 at hN
  have val_fld_4070 : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow val_fld_4070, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff val_fld_4070).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow val_fld_4070, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff val_fld_4070).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow val_fld_4070, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective val_fld_4070 heq⟩
  · subst ha
    rw [zero_pow val_fld_4070, zero_add] at heq
    exact (core_arithmetic_not_lem_26 h_le_hyp_13582 val_fld_5644 K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow val_fld_4070, zero_add] at heq
    exact (core_arithmetic_not_lem_26 h_le_hyp_13582 val_fld_5644 K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective val_fld_4070 (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have h_ne_zero_hyp_1932 : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective val_fld_4070 h_ne_zero_hyp_1932
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      h_step_hyp_53540 N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have h_le_hyp_2876 : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact val_fld_1524 κ C hC N A B A' B' hA hB hA' hB' h_le_hyp_2876 hE (val_fld_2790 N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' h_le_hyp_2876 hAB' hE) (by omega)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
