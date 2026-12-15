module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod280
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph482
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem combinatorics_graph_prop_of_log_card_lem_8 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : Option ℤ) (hs : zmodDef_280 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_step_hyp_3272 : i ∉ A) (h_inj_hyp_84 : j ∉ A) (inf_place_fld_8 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : card_abs_prod_le_lem (fun ω => primeZmodZmodDef_6 E i j s ω ≠ inf_place_fld_8 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, card_abs_prod_le_lem (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ MatrixLinearNs540) :
    ∃ (E'' : I → towerBound → ZMod (p ^ n)) (L L' : towerBound → ZMod (p ^ n)) (Δ : Type) (Z' : towerBound → Δ),
      (MatrixLinearNs1134 fun ω α => E'' α ω) ∧ ConvexMeasureNs2250 (E'' i) (E'' j) (zmodDef_280 p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (h_step_hyp_30322 : towerBound → Δ'), Indep (E'' α) h_step_hyp_30322 ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 L Z') (mvpoly_poly_eq_lem_28 (E'' α) h_step_hyp_30322) ∧
        IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E'' α) h_step_hyp_30322) (mvpoly_poly_eq_lem_28 L Z')) ∧
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N (IsPrimeExistsPred20 (zmodDef_344 S n b E i j))) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N (IsPrimeExistsPred20 (zmodDef_344 S n b E'' i j))) ^ 2 +
          10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert (zmodDef_280 p s) N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E'' i j))
              (zmodDef_280 p s) (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')))) ^ 2 -
              10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert (zmodDef_280 p s) N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E i j))
          (zmodDef_280 p s) (t • IsMvpolyPolyIdealEqZeroPred12 W Z))) ^ 2 := by
  classical
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨val_fld_2370, h_le_hyp_8414⟩ : ∃ val_fld_2370 : I, val_fld_2370 = s.elim i fun _ => j := ⟨_, rfl⟩
  have h_eq_hyp_758 := MatrixLinearNs2174.zmod_eq_lem_796 hij E s
  have hfr := fun G : I → towerBound → ZMod (p ^ n) => MatrixLinearNs2174.zmod_eq_lem_910 (p := p) hij G s
  have hcs := MatrixLinearNs2174.matrix_linear_eq_lem_8494 (i := i) (j := j) s
  have coeff_ne_zero_of_val_lem := MatrixLinearNs2174.abs_zmod_ne_lem_2 hij s
  rw [← hc, ← hℓ] at h_eq_hyp_758
  rw [← hc] at hfr
  rw [← hℓ, ← h_le_hyp_8414] at hcs coeff_ne_zero_of_val_lem
  simp only [← hℓ, ← h_le_hyp_8414] at hfr
  set F : I → towerBound → ZMod (p ^ n) := zmodZmodDef_24 E i j c with hF
  have h_mem_hyp_2596 : MatrixLinearNs1134 fun ω α => F α ω := core_arithmetic_eq_of_prime_zmod_lem_6 hij hE c
  have h_le_hyp_7590 : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have h_step_hyp_2076 : val_fld_2370 ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have h_mem_hyp_3406 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [zmodZmodDef_24, Function.update_of_ne (fun h : α = i => h_step_hyp_3272 (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have h_mem_hyp_2578 : ℓ ∈ B := Finset.mem_insert_self _ _
  have h_step_hyp_31264 : val_fld_2370 ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨coeff_ne_zero_of_val_lem, h_step_hyp_2076⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem h_le_hyp_7590
  have h_step_hyp_34548 : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => h_step_hyp_3272 (h ▸ Finset.mem_univ i)⟩)
  have h_card_le_hyp_50 : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast h_step_hyp_34548
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : towerBound → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with h_exp_le_hyp_114
  set PolynomialRingsNs1156 : towerBound → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' PolynomialRingsNs1156) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_mem_hyp_2596 (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨h_step_hyp_49948, h_step_hyp_53794, h_step_hyp_36590⟩ := convex_measure_iff_lem_102.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then inf_place_fld_8 z else κ β.1 z with hκ'
  have hτ' : card_abs_prod_le_lem (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ inf_place_fld_8 (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [h_exp_le_hyp_114, hκ', if_pos hβ, hβ, h1]
      · have h_le_hyp_6160 : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [h_exp_le_hyp_114, hκ', if_neg hβ, h_mem_hyp_3406 _ h_le_hyp_6160, h2 _ h_le_hyp_6160]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 himp).trans ?_
    · have h2 := MatrixLinearNs2174.sum_exists_lem_184 A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, card_abs_prod_le_lem (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [h_eq_hyp_758]
      rw [hx]; linarith
  have h_step_hyp_37570 : Loc (mvpoly_poly_eq_lem_28 (fun ω α => E α ω) Z) := Loc.mvpoly_poly_eq_lem_28 hE.1 IsConvexMeasureExistsPred82.1
  obtain ⟨R, h_step_hyp_18228, h_integrable_hyp_56⟩ := sum_eq_zero_of_submodule_card_lem ({β // β ∈ B} → ZMod (p ^ n)) h_step_hyp_37570
  have h_step_hyp_27358 : Indep Z R := Indep.mono h_integrable_hyp_56.symm (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 R)
  obtain ⟨U, Z'', h_card_le_hyp_42, hf1, hf2, hpU⟩ := convex_measure_exists_lem_302 IsConvexMeasureExistsPred82 h_step_hyp_18228 h_step_hyp_27358 κ' h_step_hyp_49948 hτ'
  obtain ⟨h_eq_hyp_734, h_step_hyp_28802, h_step_hyp_15852⟩ := convex_measure_iff_lem_102.1 h_card_le_hyp_42
  have h_step_hyp_42946 : card_abs_prod_le_lem (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (ConvexMeasureNs72.convex_measure_le_lem_1206 himp).trans (by linarith)
  obtain ⟨h_step_hyp_34354, h_step_hyp_27654, h_step_hyp_46218, h_step_hyp_54126⟩ :=
    ConvexMeasureNs72.convex_measure_ne_lem_104 (L := U) (L' := E') (V := PolynomialRingsNs1156) (E := PolynomialRingsNs1156) h_eq_hyp_734.1 h_step_hyp_53794.1 h_step_hyp_53794 h_step_hyp_36590.symm
  rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 (A := fun ω => PolynomialRingsNs1156 ω ≠ PolynomialRingsNs1156 ω) fun ω h => h rfl, zero_add] at h_step_hyp_54126
  set G : I → towerBound → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else h_step_hyp_34354 ω ⟨α, h⟩ with hG
  have h_det_hyp_70 : MatrixLinearNs1134 fun ω α => G α ω :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨h_eq_hyp_734, h_step_hyp_27654, h_step_hyp_46218.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have h_le_hyp_14450 : card_abs_prod_le_lem (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(h_step_hyp_34354 ω ≠ PolynomialRingsNs1156 ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, h_exp_le_hyp_114]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (ConvexMeasureNs72.convex_measure_le_lem_1206 himp).trans (by linarith)
  set E'' : I → towerBound → ZMod (p ^ n) := zmodZmodDef_24 G i j (-c) with h_step_hyp_398
  have h_step_hyp_17916 : MatrixLinearNs1134 fun ω α => E'' α ω := core_arithmetic_eq_of_prime_zmod_lem_6 hij h_det_hyp_70 (-c)
  have matrix_linear_exists_lem_288 : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [h_step_hyp_398, MatrixLinearNs2174.matrix_linear_eq_of_zmod_lem_180 h i j (-c) α, hF, MatrixLinearNs2174.matrix_linear_eq_of_zmod_lem_50 E hij c α ω]
  have polynomial_rings_eq_lem_148 : ∀ (s' : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E i j s' α ω ≠ zmodZmodDef_24 E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_).trans (h_le_hyp_14450.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (MatrixLinearNs2174.matrix_linear_eq_of_zmod_lem_180 (fun β => (matrix_linear_exists_lem_288 ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have h_step_hyp_48136 : ∀ (s' : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E'' i j s' α ω ≠ zmodZmodDef_24 E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using polynomial_rings_eq_lem_148 s' α
  have h_step_hyp_18880 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have h_step_hyp_29816 : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← h_step_hyp_18880 α, h_step_hyp_398]; funext ω
    simp [zmodZmodDef_24, Function.update_of_ne (fun h : α = i => h_step_hyp_3272 (h ▸ hα))]
  set Z' := CoreArithmeticNs3182.combinatoricsGraphDef_236 U Z'' ⟨ℓ, h_mem_hyp_2578⟩ with hZ'
  have h_le_hyp_10010 := CoreArithmeticNs3182.combinatorics_graph_eq_lem_3280 U Z'' (⟨ℓ, h_mem_hyp_2578⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G val_fld_2370, _, Z', h_step_hyp_17916, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [h_step_hyp_18880 ℓ h_mem_hyp_2578]; exact CoreArithmeticNs3182.combinatorics_graph_eq_lem_860 h_card_le_hyp_42 _
  · have h_eq_hyp_1476 := CoreArithmeticNs3182.combinatorics_graph_eq_lem_3280 U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, CoreArithmeticNs3182.combinatoricsGraphDef_236 U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [h_step_hyp_29816 α hα]; exact CoreArithmeticNs3182.combinatorics_graph_eq_lem_860 h_card_le_hyp_42 _
    · rw [h_step_hyp_18880 ℓ h_mem_hyp_2578, h_step_hyp_29816 α hα]; exact CoreArithmeticNs3182.convex_measure_eq_lem_1398 h_le_hyp_10010.1 h_eq_hyp_1476.2
    · rw [h_step_hyp_18880 ℓ h_mem_hyp_2578, h_step_hyp_29816 α hα]; exact CoreArithmeticNs3182.convex_measure_eq_lem_1398 h_eq_hyp_1476.1 h_le_hyp_10010.2
  ·
    have h1 := MatrixLinearNs2174.matrix_linear_prop_of_log_card_lem_14 S b hij hT hn hcard hb val_fld_3706 h_le_hyp_5542 hτ h_eq_hyp_2388 E E'' hE h_step_hyp_17916 polynomial_rings_eq_lem_148 N OnePoint.infty 0
      (by rw [show norm_integral_eq_of_measurable_lem (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → towerBound → ZMod (p ^ n),
        Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E₀ i j)) OnePoint.infty 0 = IsPrimeExistsPred20 (zmodDef_344 S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := coreArithmeticDef_620 (8 * Fintype.card I * τ) (3 * T ^ 2) with h_step_hyp_7710
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
    have val_fld_6406 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : MatrixLinearNs540 ^ 2 * T ^ 2 * φ ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left val_fld_6406 hB) hφ
    have witt_subspace_eq_lem_2272 : (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg val_fld_2864 4)) hφ)
    have hY : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) := by
      ring
    have matrix_linear_eq_lem_9940 : 10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (MatrixLinearNs540 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [matrix_linear_eq_lem_9940]
    linarith
  ·
    have h_card_le_hyp_118 : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have core_arithmetic_le_lem_1142 : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have h_log_le_hyp_990 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul h_card_le_hyp_118 hn core_arithmetic_le_lem_1142 val_fld_2864
      nlinarith
    have h_mem_hyp_4030 : H R ≤ T ^ 2 := (log_card_sum_le_lem_20 h_step_hyp_18228.1).trans h_log_le_hyp_990
    have h_step_hyp_45272 : H (mvpoly_poly_eq_lem_28 Z R) ≤ 3 * T ^ 2 := by
      have h1 := log_card_sum_le_lem_20 (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.1 h_step_hyp_18228.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary towerBound)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have h_lt_hyp_1972 : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_lt_hyp_1972.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : norm_integral_eq_of_measurable_lem (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z R)) ≤ 2 * MatrixLinearNs540 * T := by
      rw [convex_measure_eq_lem_6884]
      have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z R)) ≤ 2 * T := by
        have h1 := convex_measure_eq_lem_5852 (W := W) (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.1 h_step_hyp_18228.1)
        have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z R)) := dist_nonneg
      have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun ω α => E α ω) Z) (IsPrimeExistsPred20 (zmodDef_344 S n b E i j) v) := by
      intro v core_arithmetic_eq_lem_15176
      induction v using OnePoint.rec with
      | infty => exact absurd core_arithmetic_eq_lem_15176 h_step_hyp_51838
      | coe v0 =>
        show ConvexMeasureConeNs2 _ (zmodDef_344 S n b E i j (v0.val : ℤ))
        have hu := core_arithmetic_eq_of_prime_zmod_lem_6 hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine CoreArithmeticNs3182.combinatorics_graph_prop_lem_482 ?_ (Cone.convex_measure_eq_lem_2588 S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact MatrixLinearNs2174.matrix_linear_eq_of_zmod_lem_180 (fun β => congrFun h1 β) i j _ α
    have h3 := CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_194 hs (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) IsConvexMeasureExistsPred82.1 h_step_hyp_18228 h_integrable_hyp_56.symm h_step_hyp_27358 hfix
      (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) t
    have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (G ℓ) Z') = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z R) := by
      rw [h_step_hyp_18880 ℓ h_mem_hyp_2578]
      exact convex_measure_eq_lem_5488 (CoreArithmeticNs3182.convex_measure_eq_lem_1398 h_le_hyp_10010.1 hf1) (CoreArithmeticNs3182.convex_measure_eq_lem_1398 hf2 h_le_hyp_10010.2)
    rw [h_step_hyp_45158]
    have h2 := MatrixLinearNs2174.matrix_linear_prop_of_log_card_lem_14 S b hij hT hn hcard hb val_fld_3706 h_le_hyp_5542 hτ h_eq_hyp_2388 E'' E h_step_hyp_17916 hE h_step_hyp_48136 (insert (zmodDef_280 p s) N)
      (zmodDef_280 p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := coreArithmeticDef_620 (8 * Fintype.card I * τ) (3 * T ^ 2) with h_step_hyp_7710
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ MatrixLinearNs540 ^ 2 := pow_le_pow_left₀ matrix_linear_exists_lem_1318 ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_mem_hyp_4030 (sq_nonneg _)
        _ ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have val_fld_6406 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ + MatrixLinearNs540 ^ 2 * T ^ 2 ≤
        10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
      have h_le_hyp_916 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 core_arithmetic_exists_lem_758) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have matrix_linear_eq_lem_8308 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left val_fld_6406 hB
      have s1 : MatrixLinearNs540 ^ 2 * T ^ 2 * φ ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_le_hyp_916 hA'
      have witt_subspace_eq_lem_2272 : (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg val_fld_2864 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ + MatrixLinearNs540 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) + MatrixLinearNs540 ^ 2 * T ^ 2 := by ring
      have matrix_linear_eq_lem_9940 : 10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (MatrixLinearNs540 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ)) := by ring
      have matrix_linear_eq_lem_662 : 2 * (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg val_fld_2864 4)
      rw [e2, matrix_linear_eq_lem_9940]
      rw [matrix_linear_eq_lem_662] at s2
      linarith
    push_cast at h2
    linarith

end AnalyticZeroFree.Field
