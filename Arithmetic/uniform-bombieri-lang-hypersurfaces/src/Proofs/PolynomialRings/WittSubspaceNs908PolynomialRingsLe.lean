import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem polynomial_rings_le_of_mvpoly_poly_lem_34 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (h : ConstantTuple.IsMvpolyPolyPropPred182 s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ artinGaloisDef (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem polynomial_rings_le_of_mvpoly_poly_lem_60 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : ConstantTuple.IsMvpolyPolyPropPred182 s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, h_le_hyp_8336, hγ⟩ := h.2.2 j hj
  refine ⟨h_le_hyp_8336, ?_⟩
  have h_abs_hyp_36 : ∀ f, (g j f : ℝ) * (artinGaloisDef (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ artinGaloisDef (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : artinGaloisDef (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ matrix_eq_zero_lem_168]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 matrix_eq_zero_lem_168.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (artinGaloisDef (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => h_abs_hyp_36 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have schemes_curves_mem_lem_272 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem core_arithmetic_le_lem_6658 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold polynomialRingsDef_772
  push_cast
  ring

theorem core_arithmetic_le_lem_3602 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(polynomialRingsDef_772 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [core_arithmetic_le_lem_6658]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem core_arithmetic_le_lem_3168 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : MatrixLinearNs1910 n k γ i ≤ 3 * k ^ 5 := by
  have hc := core_arithmetic_le_lem_3602 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold MatrixLinearNs1910
  linarith

theorem core_arithmetic_le_lem_1166 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_le_hyp_8336 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : absDef_50 n k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ polynomialRingsDef_592 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h_step_hyp_14068 : (0 : ℝ) < (polynomialRingsDef_772 n k : ℝ) := by rw [core_arithmetic_le_lem_6658]; positivity
  have hr0 : (0 : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * γ i := mul_nonneg h_step_hyp_14068.le h_le_hyp_8336
  have hD1 : (MatrixLinearNs1910 n k γ i : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold MatrixLinearNs1910
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have val_fld_5152 : (MatrixLinearNs1910 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast core_arithmetic_le_lem_3168 hk hn hγ
  have hA : 1 / (polynomialRingsDef_772 n k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (polynomialRingsDef_772 n k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ)
        ≤ 1 / (polynomialRingsDef_772 n k : ℝ) * ((polynomialRingsDef_772 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [core_arithmetic_le_lem_6658]
          field_simp
  have hB : polynomialRingsDef_600 k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ polynomialRingsDef_600 k := by unfold polynomialRingsDef_600; positivity
    calc polynomialRingsDef_600 k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ polynomialRingsDef_600 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left val_fld_5152 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold polynomialRingsDef_600
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * (MatrixLinearNs1910 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (polynomialRingsDef_1130 k : ℝ) := by unfold polynomialRingsDef_1130; push_cast; positivity
  unfold absDef_50 polynomialRingsDef_592
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (polynomialRingsDef_1130 k : ℝ) - (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * (MatrixLinearNs1910 n k γ i : ℝ)) / (polynomialRingsDef_1130 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem polynomial_rings_le_lem_332 : MvpolyPolyCardStruct58 := by
  intro ι κ φ _ _ _ n s k hφ hn hnk IsAbsExistsPred382 J z ρ u g τ γ matrix_eq_zero_lem_168 h
  have hk : 1 ≤ k := by omega
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := polynomial_rings_le_of_mvpoly_poly_lem_34 matrix_eq_zero_lem_168 h l
    have hr0 : (0 : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold ackermannBound
    apply Nat.ceil_le.2
    rw [core_arithmetic_le_lem_6658]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨h_le_hyp_8336, hγ⟩ := polynomial_rings_le_of_mvpoly_poly_lem_60 matrix_eq_zero_lem_168 hφ h hi
    refine ⟨h_le_hyp_8336, hγ, ?_, ?_, core_arithmetic_le_lem_1166 hk hnk h_le_hyp_8336 hγ⟩
    · unfold MatrixLinearNs1910
      push_cast
      linarith [Nat.le_ceil ((polynomialRingsDef_772 n k : ℝ) * γ i)]
    · have hc := core_arithmetic_le_lem_3602 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
      have e : wittSubspaceDef_510 n k = 12 * ((n + 1) * k ^ 5) := by unfold wittSubspaceDef_510 polynomialRingsDef_772; ring
      rw [e]
      unfold MatrixLinearNs1910
      linarith
  · have mvpoly_poly_eq_lem_1986 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have polynomial_rings_eq_lem_4406 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
    have polynomial_rings_eq_lem_3516 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
    have e : wittSubspaceDef_510 n k = 12 * ((n + 1) * k ^ 5) := by unfold wittSubspaceDef_510 polynomialRingsDef_772; ring
    rw [e]
    unfold polynomialRingsDef_150
    linarith

end Arithmetic2.E.WittSubspaceNs908
