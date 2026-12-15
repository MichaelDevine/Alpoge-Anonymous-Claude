module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs256

theorem core_arithmetic_prop_lem_1736 {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (matrix_det_le_of_cont_lem : a ≠ d) (h : a + b = c + d) :
    Corollaries.IsSumNeZeroPred34 ![a, b, -c, -d] := by
  intro s coeff_ne_zero_of_val_lem hs
  obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! core_arithmetic_eq_lem_7230
    exact hs (Finset.eq_univ_of_forall core_arithmetic_eq_lem_7230)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have core_arithmetic_prop_lem_2620 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at core_arithmetic_prop_lem_2620 hout ⊢ <;> omega

end CoreArithmeticNs256

open CoreArithmeticNs256 in
theorem core_arithmetic_ne_zero_lem_616 : CoreArithmeticNs256 := by
  intro N A B A' B' hN hA hB hA' hB' h_le_hyp_2876 hAB' heq
  have val_fld_4070 : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective val_fld_4070
  refine core_arithmetic_prop_lem_1736 (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact h_le_hyp_2876 (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
