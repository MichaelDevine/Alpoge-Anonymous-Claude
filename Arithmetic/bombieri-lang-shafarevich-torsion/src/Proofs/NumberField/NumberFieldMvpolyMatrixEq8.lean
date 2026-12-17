import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap
set_option autoImplicit false

attribute [local irreducible] AuxNs3482.aux_sym_8248

namespace AuxNs6005.AuxNs5381
open MvPolynomial Height Matrix
open AuxNs (aux_sym_7787)
noncomputable section

theorem aux_sym_9289 (x : ℚ) : aux_sym_10004.aux_sym_2211 ![1, x] = logHeight₁ x := by
  rw [aux_sym_10004.aux_sym_2211, Module.finrank_self, Nat.cast_one, div_one, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem aux_eq_lem_714 {κ : Type} [Fintype κ] (x : κ → ℚ) : aux_sym_10004.aux_sym_2211 x = logHeight x := by
  rw [aux_sym_10004.aux_sym_2211, Module.finrank_self, Nat.cast_one, div_one]

theorem aux_sym_1276 (n : ℕ) : logHeight₁ (n : ℚ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logHeight₁_zero]
  · haveI : NeZero n := ⟨hn.ne'⟩
    rw [Rat.logHeight₁_natCast]
    exact Real.log_le_self (Nat.cast_nonneg n)

theorem hint (k : ℤ) : logHeight₁ (k : ℚ) ≤ k.natAbs := by
  have e2 : logHeight₁ (k : ℚ) = logHeight₁ |(k : ℚ)| := by
    rcases abs_choice (k : ℚ) with h | h <;> rw [h]
    rw [logHeight₁_neg]
  have aux_sym_7858 : |(k : ℚ)| = ((k.natAbs : ℕ) : ℚ) := by simp
  rw [e2, aux_sym_7858]
  exact aux_sym_1276 _

theorem aux_le_lem_789 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ AuxNs3482.T 6 g := by
  have a0 : AuxNs3482.Le 0 (AuxNs3482.T 0 g) g := AuxNs3482.Le.aux_decl_256 (AuxNs3482.aux_le_lem_4708 0 g)
  have h2 : AuxNs3482.Le 2 (AuxNs3482.T 0 g) (2 + g * g) := (AuxNs3482.Le.aux_sym_373 (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : AuxNs3482.Le 2 (AuxNs3482.T 0 g) (2 ^ g) := (AuxNs3482.Le.aux_sym_373 (j := 0) (a := 2)).pow a0
  exact AuxNs3482.aux_decl_769 3 0 (h2.mul h3)

theorem aux_le_lem_345 (n : ℕ) : 2 * n * n ≤ AuxNs3482.T 10 n := by
  have a0 : AuxNs3482.Le 0 (AuxNs3482.T 0 n) n := AuxNs3482.Le.aux_decl_256 (AuxNs3482.aux_le_lem_4708 0 n)
  have h1 : AuxNs3482.Le 1 (AuxNs3482.T 0 n) (2 * n) := (AuxNs3482.Le.aux_sym_373 (j := 0) (a := 2)).mul a0
  exact AuxNs3482.aux_decl_769 2 0 (h1.mul (a0.mono (k := 1)))

theorem sum_aux_5 {κ : Type} [Fintype κ] (x : κ → ℚ) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → ℚ := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := ℚ) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem aux_sym_5830 (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → ℚ) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g R) (hU : 1 ≤ U) (hc : AuxNs6005.M.aux_sym_9554 U c) :
    aux_sym_10004.aux_sym_2211 ![1, aeval c R] ≤ (AuxNs3482.T 6 g : ℕ) * U := by
  classical
  obtain ⟨aux_sym_8921, hsum⟩ := hR
  have h_step_23455 : (0 : ℝ) ≤ U := by linarith
  have hc' : ∀ i, logHeight₁ (c i) ≤ U := fun i => by rw [← aux_sym_9289]; exact hc i
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have h_step_12338 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : ℚ) * ∏ i, c i ^ a i) ≤
      (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add (hint _) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans aux_sym_8921)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_step_23455)
      _ = g * g * U := by ring
  rw [aux_sym_9289, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one, one_mul]
  have hs := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have aux_sym_5417 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_step_23455
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (AuxNs3482.T 6 g : ℕ) := by exact_mod_cast aux_le_lem_789 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h2U : (2 : ℝ) ^ g * 2 ≤ 2 ^ g * 2 * U := le_mul_of_one_le_right (by positivity) hU
  have hTU := mul_le_mul_of_nonneg_right hT h_step_23455
  nlinarith

theorem ev : AuxNs6005.M.aux_sym_6202 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => aux_sym_5830 γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [aux_sym_9289, aux_sym_9289, aux_sym_9289, div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  · rw [aux_sym_9289]; exact aux_sym_1276 n

end
end AuxNs6005.AuxNs5381
