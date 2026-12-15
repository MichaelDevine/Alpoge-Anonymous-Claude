import Proofs.WittSubspace.AllDegreesFormValuesMatrix172

open scoped NNReal
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
open Arithmetic2.E.CoreArithmeticNs3278 (IsConvexMeasureLePred IsConvexMeasureLePred94 ConvexMeasureNs1294)
open PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 (core_arithmetic_prop_of_inj_lem_46)

theorem core_arithmetic_exists_of_prime_card_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ} (h : IsZmodExistsPred12 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, MatrixLinearNs370.coreArithmeticDef_804 η l ⊆ MatrixLinearNs1650.matrix_linear_eq_lem_80 p)
    (card : Λ.card * MatrixLinearNs370.absDef_16 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ lam) :
    ∃ (ζ' : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n),
      ConvexMeasureNs1612 η Λ lam ζ' (absDef_114 𝒥) ∧ WittSubspaceNs702 ζ' ξ (sumDef_208 η Λ) lam := by
  obtain ⟨ζ', ξ, convex_measure_prop_lem_1608, cont, sum_ne_zero_of_abs_lem⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨convex_measure_prop_lem_1608, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((sum_ne_zero_of_abs_lem E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem WittSubspaceNs702.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : SchemesCurvesNs758 W n} {ξ val_fld_48 : MatrixZmodStruct10 W n} (h : WittSubspaceNs702 ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @val_fld_48 = @ξ) : WittSubspaceNs702 ζ' val_fld_48 κ lam := by
  subst hζ hξ
  exact h

theorem core_arithmetic_prop_lem_560 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * IsConvexMeasureLePred t < 1 - θ)
    (range : t ^ b ≤ J) (matrix_eq_zero_lem_168 : 2 ≤ J)
    (IsAbsExistsPred204 : Arithmetic2.ConvexMeasureBoxNs.ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => IsZmodExistsPred12 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.res P) n),
      ConvexMeasureNs1294 d b C J t (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        ConvexMeasureNs1612 (IsConvexMeasureLePred t) (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)) (IsConvexMeasureLePred94 b t) (ζ' P) (ζ P) ∧
        WittSubspaceNs702 (ζ' P) (ξ P) (sumDef_208 (IsConvexMeasureLePred t) (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b))) (IsConvexMeasureLePred94 b t) := by
  set Λ := core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)
  obtain ⟨hη, val_fld_128⟩ := Arithmetic2.E.CoreArithmeticNs3278.log_le_lem_1144 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := CombinatoricsGraphNs786.combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := IsAbsExistsPred204 Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (CombinatoricsGraphNs786.combinatorics_graph_le_lem_764 h0 hη val_fld_128 hL)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have h_step_hyp_34514 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let ConvexMeasureExactNs (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ h_eq_hyp_8800 hcont using fun (P : Nat.Primes) (h : ConvexMeasureExactNs P) =>
    core_arithmetic_exists_of_prime_card_lem_2 (hKN P h.1 h.2).2 hη.le (core_arithmetic_eq_lem_16658 h0 h1 hη val_fld_128 hL small)
      (core_arithmetic_mem_lem_1272 h0 h1 hη val_fld_128 polynomial_rings_le_of_mvpoly_poly_lem_152 (h_step_hyp_34514.trans h.1)) (prime_card_le_lem_6 h0 h1 hη val_fld_128)
      (lam := IsConvexMeasureLePred94 b t) fun l hl => (hmem l hl).2.trans Arithmetic2.E.CoreArithmeticNs3278.convex_measure_le_lem_3932
  refine ⟨fun P => if h : ConvexMeasureExactNs P then absDef_114 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : ConvexMeasureExactNs P then ζ' P h else fun _ _ => 0,
    fun P => if h : ConvexMeasureExactNs P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (CombinatoricsGraphNs786.card_sum_le_lem_120 h0 h1 hη val_fld_128).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (h_eq_hyp_8800 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end Arithmetic2.AllDegreesForm
