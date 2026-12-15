import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

section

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

end

section

open scoped NNReal
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E
open Arithmetic2.E.CoreArithmeticNs3278 (IsConvexMeasureLePred IsConvexMeasureLePred94)

private theorem combinatorics_graph_le_lem_1672 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs3278.CombinatoricsGraphNs232 d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.val_fld_6034.prop_fld_270.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem combinatorics_graph_le_lem_2442 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs3278.CombinatoricsGraphNs232 d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.val_fld_6034.prop_fld_530
  exact (pow_le_pow_right₀ (by linarith [combinatorics_graph_le_lem_1672 W]) (by omega)).trans W.val_fld_6034.prop_fld_18

private theorem card_le_of_prime_lem_24 {n : ℕ} {t J : ℝ} (ht : 0 < t) (matrix_eq_zero_lem_168 : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have h_sum_lt_hyp_6 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h_step_hyp_8450 : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [h_step_hyp_8450]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J))
  have val_fld_6672 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_hyp_44514 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) h_sum_lt_hyp_6
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred J : ℝ) / 50 + J ^ 5 := by linarith

private theorem combinatorics_graph_le_lem_2828 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs3278.CombinatoricsGraphNs232 d n) :
    0 ≤ W.coreArithmeticDef_1596 ∧ W.coreArithmeticDef_1596 ≤ ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.val_fld_6034
  have hb := hB.prop_fld_530
  have h_le_hyp_9176 := combinatorics_graph_le_lem_1672 W
  have matrix_linear_exists_lem_1318 : 0 ≤ W.t := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have h_lt_hyp_154 : W.coreArithmeticDef_1596 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold CoreArithmeticNs3278.CombinatoricsGraphNs232.coreArithmeticDef_1596
    ring
  rw [h_lt_hyp_154]
  refine ⟨by positivity, ?_⟩
  have h_le_hyp_5844 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg matrix_linear_exists_lem_1318 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
  have h_le_hyp_3802 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg matrix_linear_exists_lem_1318 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := combinatorics_graph_le_lem_2442 W (by norm_num)
  exact CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_le_lem_728 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ core_arithmetic_eq_lem_1284 h_le_hyp_5844
    (pow_nonneg matrix_linear_exists_lem_1318 _) hB.prop_fld_1246 h_le_hyp_3802 hc₀ hB.prop_fld_270.2.2 CoreArithmeticNs3278.convex_measure_le_lem_3932

theorem combinatorics_graph_subset_of_card_lem (h_step_hyp_43736 : IsLogPrimeCardLePred2) (h_eq_hyp_4546 : CoreArithmeticNs3278.IsPrimeCardExistsPred18) (h_step_hyp_9860 : CoreArithmeticNs3278.IsSumNePred8)
    (IsConvexMeasureExistsPred82 : CoreArithmeticNs3278.IsSumZmodLePred2) (hK : CoreArithmeticNs3278.IsCoreArithmeticLePred208)
    {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs3278.CombinatoricsGraphNs232 d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primeDef_198 W.J ∧ S.κ' = MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ∧ S.lam = (IsConvexMeasureLePred94 W.b W.t : ℝ≥0) := by
  have hB := W.val_fld_6034
  have hb := hB.prop_fld_530
  have h_le_hyp_9176 := combinatorics_graph_le_lem_1672 W
  have matrix_linear_exists_lem_1318 : 0 ≤ W.t := by linarith
  have h_lt_hyp_462 : 0 < W.t := by linarith
  have h_lt_hyp_600 : 0 < W.J := by linarith [hB.combinatorics_graph_le_lem_480]
  have hJ1 : 1 ≤ W.J := by linarith [hB.combinatorics_graph_le_lem_480]
  have h_le_hyp_10176 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_9176 4
    have := combinatorics_graph_le_lem_2442 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_le_hyp_15312 : W.t ^ 2 ≤ 2 * W.J := by linarith [combinatorics_graph_le_lem_2442 W (i := 2) (by norm_num)]
  have h_le_hyp_7050 : W.t ^ 3 ≤ W.J := combinatorics_graph_le_lem_2442 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y W.coreArithmeticDef_2088 ∧
        d.D y ≤ (1 + W.coreArithmeticDef_2040) * ((j : ℕ) + 1) * CoreArithmeticNs3278.ackermannBound W.t W.Λ * z + W.coreArithmeticDef_1596 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primeDef_198 W.J, P ∉ B → ∃ E,
          IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.primeDef_126 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.coreArithmeticDef_974 := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_eq_hyp_4546 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_eq_hyp_4546 W j (W.t ^ 2) le_rfl h_le_hyp_15312
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_mem_hyp_1420 using hlift
  set schemes_curves_prop_lem_1272 : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have h_step_hyp_23802 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ (CombinatoricsGraphNs786.IsDisjointAbsPrimeEventuallyPred W.J : ℝ) / 50 + W.J ^ 5 :=
    card_le_of_prime_lem_24 h_lt_hyp_462 h_lt_hyp_600 h_le_hyp_7050 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := h_mem_hyp_1420 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, h_le_hyp_860⟩ := h_step_hyp_43736 W.J h_le_hyp_10176 schemes_curves_prop_lem_1272 h_step_hyp_23802
  have hsub : primeDef_198 W.J \ schemes_curves_prop_lem_1272 ⊆ primeDef_198 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeDef_198 W.J \ schemes_curves_prop_lem_1272
    pmin := ⌈W.J ^ 10⌉₊
    artinGaloisDef_1300 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, diff_on_diff_exists_lem_8⟩ := h_le_hyp_860 P (hsub hP)
      exact ⟨hceil, diff_on_diff_exists_lem_8.trans (by linarith [hB.log_le_lem_222])⟩
    lam := (IsConvexMeasureLePred94 W.b W.t : ℝ≥0)
    κ := CoreArithmeticNs3278.ackermannBound W.t W.Λ
    κ₁ := CoreArithmeticNs3278.IsPrimeSumMemPred W.t W.Λ
    κ' := MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ
    prop_fld_2326 := le_trans (by positivity) hKW.1
    zmodDef_180 := W.coreArithmeticDef_2188
    ζ := W.ζ
    ζ' := W.ζ'
    convex_measure_prop_lem_1608 := fun P hP => (IsConvexMeasureExistsPred82 W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := IsConvexMeasureExistsPred82 W P (hsub hP)
      exact hunit
    exact := fun P hP => (IsConvexMeasureExistsPred82 W P (hsub hP)).2.1
    sum_ne_zero_of_abs_lem := fun P hP => by
      obtain ⟨-, -, h_step_hyp_47996, -⟩ := IsConvexMeasureExistsPred82 W P (hsub hP)
      exact h_step_hyp_47996
    val_fld_3810 := W.cardDef_92
    IsCoreArithmeticLtPred24 := fun P hP => (h_step_hyp_9860 W).1 P (hsub hP)
    sizes := 𝔖
    prop_fld_598 := fun z hz => le_trans (pow_nonneg matrix_linear_exists_lem_1318 2) (h𝔖 z hz).1
    val_fld_2806 := W.coreArithmeticDef_2088
    hL := W.coreArithmeticDef_2040
    galoisPrimeDef_2 := W.coreArithmeticDef_1596
    eL := W.coreArithmeticDef_974
    val_fld_44 := W.J⁻¹ ^ 4
    lift := y
    prop_fld_586 := by
      intro z hz j
      obtain ⟨hfin, val_fld_5684, IsPolyCoeffNatDegLePred6, -, h_step_hyp_47996⟩ := h_mem_hyp_1420 z j (h𝔖 z hz)
      refine ⟨hfin, val_fld_5684, IsPolyCoeffNatDegLePred6,
        fun P hP => h_step_hyp_47996 P (hsub hP) fun h_le_hyp_15198 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_le_hyp_15198⟩⟩
    CombinatoricsGraphNs470 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    AbelianHeightsNs490 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    val_fld_6058 := pow_pos (inv_pos.2 h_lt_hyp_600) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      coreArithmeticDef_804 := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := h_le_hyp_860 P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      artinGaloisDef_1300 := rfl
      c₀ := hB.prop_fld_270.2.2
      lam := NNReal.coe_natCast _
      ackermannBound := ?_
      zmodDef_180 := ?_
      val_fld_3810 := ?_
      val_fld_2806 := Nat.floor_le (pow_nonneg matrix_linear_exists_lem_1318 _)
      hL := rfl
      galoisPrimeDef_2 := ?_
      eL := ?_
      val_fld_44 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      CombinatoricsGraphNs470 := rfl
      AbelianHeightsNs490 := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold CoreArithmeticNs3278.CombinatoricsGraphNs232.coreArithmeticDef_2188 IsConvexMeasureLePred
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (h_step_hyp_9860 W).2
  · exact combinatorics_graph_le_lem_2828 W
  · unfold CoreArithmeticNs3278.CombinatoricsGraphNs232.coreArithmeticDef_974
    have h_le_hyp_14844 : 5 ≤ W.b := by omega
    refine CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_le_lem_2562 W.t _ (W.b - 5) h_le_hyp_9176 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_le_hyp_14844]
    exact CoreArithmeticNs3278.convex_measure_le_lem_3932

end Arithmetic2.AllDegreesForm

end
