import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
set_option autoImplicit false

attribute [local irreducible] AuxNs3482.aux_sym_8248

namespace AuxNs6005.AuxNs5381
end AuxNs6005.AuxNs5381
namespace AuxNs3345.AuxNs5381
open AuxNs6005 AuxNs6005.AuxNs5381
variable [AuxNs51]
open MvPolynomial Height Matrix
open AuxNs (aux_sym_7787)
noncomputable section

theorem aux_decl_1007 (a b : auxDef_177) : ((a / b : auxDef_177) : aux_sym_7787) = (a : aux_sym_7787) / (b : aux_sym_7787) := map_div₀ (algebraMap auxDef_177 aux_sym_7787) a b
theorem aux_sym_10958 {a : auxDef_177} (h : a ≠ 0) : (a : aux_sym_7787) ≠ 0 := (map_ne_zero (algebraMap auxDef_177 aux_sym_7787)).2 h
theorem aux_sym_6292 (a : auxDef_177) (x : aux_sym_7787) : a • x = (a : aux_sym_7787) * x := Algebra.smul_def a x
theorem aux_decl_271 : (0 : ℝ) < Module.finrank ℚ auxDef_177 := Nat.cast_pos.2 Module.finrank_pos

theorem aux_sym_9289 (x : auxDef_177) : aux_sym_10004.aux_sym_2211 ![1, x] = logHeight₁ x / Module.finrank ℚ auxDef_177 := by
  rw [aux_sym_10004.aux_sym_2211, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem aux_sym_1276 (n : ℕ) : logHeight₁ (n : auxDef_177) ≤ Module.finrank ℚ auxDef_177 * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : auxDef_177)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) aux_decl_271.le)

theorem hint (k : ℤ) : logHeight₁ (k : auxDef_177) ≤ Module.finrank ℚ auxDef_177 * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact aux_sym_1276 n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact aux_sym_1276 n

theorem aux_sym_2075 {κ : Type} [Fintype κ] (r : κ → auxDef_177) (i j : κ) : aux_sym_10004.aux_sym_2211 ![1, r i / r j] ≤ aux_sym_10004.aux_sym_2211 r := by
  rw [aux_sym_9289, logHeight₁_div_eq_logHeight, aux_sym_10004.aux_sym_2211]
  refine div_le_div_of_nonneg_right ?_ aux_decl_271.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem aux_le_lem_789 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ AuxNs3482.T 6 g := by
  have a0 : AuxNs3482.Le 0 (AuxNs3482.T 0 g) g := AuxNs3482.Le.aux_decl_256 (AuxNs3482.aux_le_lem_4708 0 g)
  have h2 : AuxNs3482.Le 2 (AuxNs3482.T 0 g) (2 + g * g) := (AuxNs3482.Le.aux_sym_373 (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : AuxNs3482.Le 2 (AuxNs3482.T 0 g) (2 ^ g) := (AuxNs3482.Le.aux_sym_373 (j := 0) (a := 2)).pow a0
  exact AuxNs3482.aux_decl_769 3 0 (h2.mul h3)

theorem aux_le_lem_345 (n : ℕ) : 2 * n * n ≤ AuxNs3482.T 10 n := by
  have a0 : AuxNs3482.Le 0 (AuxNs3482.T 0 n) n := AuxNs3482.Le.aux_decl_256 (AuxNs3482.aux_le_lem_4708 0 n)
  have h1 : AuxNs3482.Le 1 (AuxNs3482.T 0 n) (2 * n) := (AuxNs3482.Le.aux_sym_373 (j := 0) (a := 2)).mul a0
  exact AuxNs3482.aux_decl_769 2 0 (h1.mul (a0.mono (k := 1)))

theorem sum_aux_5 {κ : Type} [Fintype κ] (x : κ → auxDef_177) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → auxDef_177 := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := auxDef_177) (x := t) t0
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

theorem aux_sym_5830 (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → auxDef_177) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g R) (hU : 1 ≤ U) (hc : AuxNs3345.M.aux_sym_9554 U c) :
    aux_sym_10004.aux_sym_2211 ![1, aeval c R] ≤ (AuxNs3482.T 6 g : ℕ) * U := by
  classical
  obtain ⟨aux_sym_8921, hsum⟩ := hR
  rw [aux_sym_9289, div_le_iff₀ aux_decl_271, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ auxDef_177 := fun i => (div_le_iff₀ aux_decl_271).1 (aux_sym_9289 (c i) ▸ hc i)
  have hd : (Module.finrank ℚ auxDef_177 : ℝ) ≤ U * Module.finrank ℚ auxDef_177 := le_mul_of_one_le_left aux_decl_271.le hU
  clear hc hU
  generalize U * Module.finrank ℚ auxDef_177 = U at hc' hd ⊢
  have h_step_23455 : (0 : ℝ) ≤ U := aux_decl_271.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have h_step_12338 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : auxDef_177) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans aux_sym_8921)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_step_23455)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have aux_sym_5417 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_step_23455
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (AuxNs3482.T 6 g : ℕ) := by exact_mod_cast aux_le_lem_789 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (aux_sym_5417.trans hA) (Real.log_natCast_nonneg _) h_step_23455
  have h2 := mul_le_mul_of_nonneg_left hS1 h_step_23455
  have hTU := mul_le_mul_of_nonneg_right hT h_step_23455
  linarith

theorem ev : AuxNs3345.M.aux_sym_6202 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => aux_sym_5830 γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [aux_sym_9289, aux_sym_9289, aux_sym_9289, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) aux_decl_271.le
  · rw [aux_sym_9289, div_le_iff₀' aux_decl_271]; exact aux_sym_1276 n

end
end AuxNs3345.AuxNs5381

