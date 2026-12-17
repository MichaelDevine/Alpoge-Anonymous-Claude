import Proofs.NumberField.NumberFieldMvpolyRingHom2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open NumberField

private theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a * b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem le_of_number_field_lem_76 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    aux_sym_4393 (x * y) ≤ aux_sym_4393 x + aux_sym_4393 y := by
  unfold aux_sym_4393
  rw [map_mul, ← add_div]
  gcongr
  exact aux_le_lem_3195 _ _

private theorem sum_prod_le_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : aux_sym_4393 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, aux_sym_4393 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_4393, aux_sym_5167.aux_sym_17]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (le_of_number_field_lem_76 _ _).trans (add_le_add le_rfl ih)

private theorem aux_eq_lem_14436 (k : ℕ) : (auxDef_5527 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [auxDef_5527]

theorem aux_lem_31604 : numberFieldRingHomComplexDef_19 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk aux_sym_5952 hL h_step_25017 hM h_step_19980 hm
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_17142 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_step_9361⟩ := h_step_25017 j hj
    obtain ⟨-, h_step_43223, aux_sym_5417, -⟩ := hm ⟨j, hj⟩
    have aux_sym_2202 : auxDef_10818 z U V (auxDef_12958 u s j) = U ⟨j, hj⟩ := by simp [auxDef_12958, hj, auxDef_10818]
    rw [aux_sym_2202]
    refine ⟨?_, h_step_43223, div_nonneg hγ zero_le_two, ?_⟩
    · unfold auxDef_5527
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (aux_sym_4393 (U ⟨j, hj⟩) / J) := by
        refine h_step_9361.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (aux_sym_4393 (U ⟨j, hj⟩) / (2 * J)) = g j * (aux_sym_4393 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [aux_eq_lem_14436, h3]
      linarith
  · have hsum : ∑ j, aux_sym_4393 (m j) ≤ J := by
      calc ∑ j, aux_sym_4393 (m j) ≤ ∑ _j : Fin s, Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_step_14704 : 0 ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_step_14704).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc aux_sym_4393 (M * ∏ j, m j) ≤ aux_sym_4393 M + ∑ j, aux_sym_4393 (m j) :=
          (le_of_number_field_lem_76 _ _).trans (add_le_add le_rfl (sum_prod_le_of_number_field_lem_2 _ _))
      _ ≤ k * J + J := add_le_add h_step_19980 hsum
      _ ≤ (auxDef_5527 k : ℝ) * (2 * J) := by
        rw [aux_eq_lem_14436]
        nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_6640) aux_sym_5952.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 aux_sym_6640) (sub_nonneg.2 aux_sym_6640)) aux_sym_5952.le]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
