module
public import Proofs.NumberField.NumberFieldDerivationMvpoly37

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private lemma le_of_number_field_lem_95 {F : Type} [Field F] [NumberField F] (a b : F) :
    logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv, ← logHeight₁_inv b]
  exact logHeight₁_mul_le a b⁻¹

private lemma finrank_log_le_of_number_field_lem_28 {F : Type} [Field F] [NumberField F] (a : F) :
    logHeight₁ (1 + a) ≤ logHeight₁ a + finrank ℚ F * Real.log 2 := by
  have h := logHeight₁_add_le (1 : F) a
  rw [logHeight₁_one, totalWeight_eq_finrank F] at h
  linarith

private lemma sum_le_of_number_field_lem_2 {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι)
    (hxc : ∀ l, x (aux_sym_10735 l) = z l) (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l) :
    ∑ i, logHeight₁ (x i) ≤ logHeight₁ (x h_step_10021) + ∑ l, logHeight₁ (z l) := by
  classical
  have hu : (Finset.univ : Finset ι) =
      Finset.univ.image (fun o : Option (Fin (r + 1)) => o.elim h_step_10021 aux_sym_10735) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_image, true_iff]
    rcases hcov i with rfl | ⟨l, rfl⟩
    · exact ⟨none, by simp⟩
    · exact ⟨some l, by simp⟩
  rw [hu]
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => zero_le_logHeight₁ _)).trans ?_
  simp [Fintype.sum_option, hxc]

theorem finrank_sum_le_of_number_field_lem_5 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [NumberField F] {r m : ℕ} (T : Finset ι) (x : ι → F) (z : Fin (r + 1) → F)
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l)
    (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l) (hr : r + 1 ≤ m) :
    ∑ j, logHeight₁ (finsetDef_188 T x z j) ≤
      5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (x h_step_10021) + m ^ 2 * finrank ℚ F := by
  have hx := sum_le_of_number_field_lem_2 x z aux_sym_10735 h_step_10021 hxc hcov
  set S := ∑ l, logHeight₁ (z l) with hS
  set d : ℝ := (finrank ℚ F : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have hsplit : ∑ j, logHeight₁ (finsetDef_188 T x z j) = ∑ i, logHeight₁ (x i) +
      ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, finsetDef_188]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T) (fun i => logHeight₁ (x i)),
      add_assoc]
    convert rfl
  have h_step_16059 : ∀ b l, logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b) ≤
      2 * logHeight₁ (z l) + 2 * logHeight₁ (z b) + d * Real.log 2 := by
    intro b l
    have h1 := finrank_log_le_of_number_field_lem_28 (z l / z b)
    have h2 := le_of_number_field_lem_95 (z l) (z b)
    linarith
  have h_step_12206 : ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) ≤
      4 * (r + 1) * S + (r + 1) ^ 2 * d * Real.log 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => h_step_16059 b l).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hS]
    push_cast
    ring
  have hm : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_step_46413 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : 4 * ((r : ℝ) + 1) * S ≤ 4 * m * S := by gcongr
  have h2 : S ≤ m * S := le_mul_of_one_le_left hS0 (by linarith)
  have h3 : ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ m ^ 2 * d :=
    calc ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ ((r : ℝ) + 1) ^ 2 * d * 1 := by gcongr
      _ ≤ m ^ 2 * d := by rw [mul_one]; gcongr
  rw [hsplit]
  linarith

end AuxNs3019.AuxNs4389.AuxNs5524
