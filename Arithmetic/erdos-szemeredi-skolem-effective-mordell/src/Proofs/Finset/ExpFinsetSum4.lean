import Proofs.General.AuxLemmas648

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open AuxNs2202

private lemma exp_lem_21 :
    HasSum (fun n : ℤ => Real.exp (-|(n : ℝ)|))
      ((1 - Real.exp (-1))⁻¹ + Real.exp (-1) * (1 - Real.exp (-1))⁻¹) := by
  have hx0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hx1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hg := hasSum_geometric_of_lt_one hx0 hx1
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  · convert hg.mul_left (Real.exp (-1)) using 1
    funext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
    ring

private lemma exp_sum_le_lem_22 : ∑' n : ℤ, Real.exp (-|(n : ℝ)|) ≤ 3 := by
  rw [exp_lem_21.tsum_eq]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hx0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hpos : 0 < 1 - Real.exp (-1) := by linarith
  have hsum : (1 - Real.exp (-1))⁻¹ + Real.exp (-1) * (1 - Real.exp (-1))⁻¹ =
      (1 + Real.exp (-1)) / (1 - Real.exp (-1)) := by
    field_simp
  rw [hsum, div_le_iff₀ hpos]
  linarith

private lemma exp_prod_lem_4 (g : ℕ) :
    Summable fun m : Fin g → ℤ => ∏ j, Real.exp (-|(m j : ℝ)|) :=
  finset_prod_lem (h := fun n : ℤ => Real.exp (-|(n : ℝ)|))
    exp_lem_21.summable (fun _ => (Real.exp_pos _).le) g

private lemma exp_sum_eq_lem_3 (g : ℕ) :
    expSumProdDef (g + 1) = (∑' n : ℤ, Real.exp (-|(n : ℝ)|)) * expSumProdDef g := by
  let h : ℤ → ℝ := fun n => Real.exp (-|(n : ℝ)|)
  have h0 : ∀ n, 0 ≤ h n := fun _ => (Real.exp_pos _).le
  have hs : Summable h := exp_lem_21.summable
  have hm : Summable fun m : Fin g → ℤ => ∏ j, h (m j) := exp_prod_lem_4 g
  have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ j, h (p.2 j) :=
    Summable.mul_of_nonneg (f := h) (g := fun m : Fin g → ℤ => ∏ j, h (m j)) hs hm
      (fun n => h0 n) fun m => Finset.prod_nonneg fun j _ => h0 (m j)
  have hsplit : ∀ p : ℤ × (Fin g → ℤ),
      ∏ j, h (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ) p j) = h p.1 * ∏ j, h (p.2 j) := by
    rintro ⟨a, m⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hd : ∀ k, expSumProdDef k = ∑' m : Fin k → ℤ, ∏ j, h (m j) := fun _ => rfl
  rw [hd, hd, ← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).tsum_eq, tsum_congr hsplit,
    hs.tsum_mul_tsum hm hp]

theorem aux_lem_15674 : auxDef_9919 := by
  intro g
  induction g with
  | zero => simp [expSumProdDef]
  | succ g ih =>
    rw [exp_sum_eq_lem_3, pow_succ, mul_comm ((3 : ℝ) ^ g)]
    exact mul_le_mul exp_sum_le_lem_22 ih
      (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)

end aux_sym_5167.aux_sym_6953

