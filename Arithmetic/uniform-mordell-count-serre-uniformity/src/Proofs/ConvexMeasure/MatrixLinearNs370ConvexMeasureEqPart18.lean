module

public import Proofs.MatrixLinear.MatrixLinearNs370FramesLinIndepZmod
public import Proofs.CoreArithmetic.MatrixLinearNs370CardLeZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l : ℝ}

theorem convex_measure_eq_zero_lem_1098 (η l μ : ℝ) : convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := by
  by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, h]
theorem prime_eq_lem_274 (η l : ℝ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) := (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
omit [Fact p.Prime] in
theorem ConvexMeasureNs1140.computable_eq_lem_50 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : ConvexMeasureNs1140 p γ) (c : Prop) [Decidable c] :
    ConvexMeasureNs1140 p (if c then γ else 0) := by
  split_ifs
  exacts [h, ConvexMeasureNs1140.const 0]
private def IsConvexMeasureLtPred12 (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then convexMeasureDef_566 η l else 0
private def convexMeasureDef_850 (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) + fun i => if i = j then γ * convexMeasureDef_566 η l else 0
private theorem core_arithmetic_le_lem_6158 (j i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureLtPred12 η l j i) := (convex_measure_eq_lem_6614 η l).computable_eq_lem_50 _
private theorem convex_measure_eq_lem_864 {γ} (hγ : ConvexMeasureNs1140 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (convexMeasureDef_850 η l j γ i) :=
  ((hγ.mul (prime_eq_lem_274 η l)).computable_eq_lem_50 _).add ((hγ.mul (convex_measure_eq_lem_6614 η l)).computable_eq_lem_50 _)
private theorem convex_measure_eq_lem_5452 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    IsConvexMeasureEqZeroPred18 η l j ϱ γ = convexMeasureDef_850 η l j γ + ϱ • IsConvexMeasureLtPred12 η l j := by
  funext i
  simp only [IsConvexMeasureEqZeroPred18, convexMeasureDef_850, IsConvexMeasureLtPred12, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem convex_measure_eq_zero_lem_298 (j : ℕ) (ϱ : ℝ≥0) : IsConvexMeasureEqZeroPred18 η l j ϱ 0 = ϱ • IsConvexMeasureLtPred12 η l j := by
  funext i
  simp [convex_measure_eq_lem_5452, convexMeasureDef_850]
private theorem abs_eq_zero_lem_322 (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : IsConvexMeasureLtPred12 η l j i μ * convexMeasureDef_850 η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [IsConvexMeasureLtPred12, convexMeasureDef_850, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases convex_measure_eq_zero_lem_1098 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [IsConvexMeasureLtPred12, h.not_gt]
private theorem abs_zmod_lt_lem_4 (j : ℕ) : (IsConvexMeasureLtPred12 η l j + fun i => 1 - IsConvexMeasureLtPred12 η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [IsConvexMeasureLtPred12]
  split_ifs
  · rcases convex_measure_eq_zero_lem_1098 η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem convex_measure_eq_lem_2018 {n k : ℕ} (hk : k < n) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 L) (γ : ℝ → ℝ≥0) :
    convexMeasureDef_818 D n (fun i => if i = k then γ else 0) L = D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p k ∘ L) := by
  have := (abs_exists_lem_396 (D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p k ∘ L)) 0).convex_measure_eq_lem_1656
    (u := fun i => D.zmod_eq_of_measurable_lem_2 (if i = k then γ else 0) (zmodZmodDef_58 p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
private def zmodDef_200 (D : ConvexMeasureNs90 W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := convexMeasureDef_818 D _ (convexMeasureDef_850 η l j γ) (primeZmodZmodDef_4 E₁ E₂ v)
include hE

private theorem convex_measure_eq_lem_6868 {γ} (hγ : ConvexMeasureNs1140 p γ) (v) : zmodDef_200 D η l γ E₁ E₂ v =
    D.zmod_eq_of_measurable_lem_2 (γ * (1 - convexMeasureDef_566 η l)) (absZmodDef_14 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂) v) ⊞₂
      D.zmod_eq_of_measurable_lem_2 (γ * convexMeasureDef_566 η l) (absZmodDef_14 (zmodZmodDef_58 p j ∘ E₁) (zmodZmodDef_58 p j ∘ E₂) v) := by
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_102.1 (matrix_linear_lt_lem_194 v hE)).1
  rw [zmodDef_200, convexMeasureDef_850, (sum_integral_mem_of_zmod_lem_6 (fun _ => (hγ.mul (prime_eq_lem_274 η l)).computable_eq_lem_50 _)
    (fun _ => (hγ.mul (convex_measure_eq_lem_6614 η l)).computable_eq_lem_50 _) 0 deriv_norm_eventually_lem).1, convex_measure_eq_lem_2018 j.succ_pos deriv_norm_eventually_lem,
    convex_measure_eq_lem_2018 j.lt_succ_self deriv_norm_eventually_lem, matrix_linear_eq_lem_1040 _ _ _ j.succ_pos, matrix_linear_eq_lem_1040 _ _ _ j.lt_succ_self]

private theorem convex_measure_eq_lem_4494 (v) : zmodZmodDef_196 D η l j E₁ E₂ =
    convexMeasureDef_818 D _ (IsConvexMeasureLtPred12 η l j) (primeZmodZmodDef_4 E₁ E₂ v) ⊞₂ convexMeasureDef_818 D _ (IsConvexMeasureLtPred12 η l j) (absZmodDef_26 E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  rw [matrix_linear_eq_lem_5434 v hE (core_arithmetic_le_lem_6158 j), zmodZmodDef_196, convexMeasureDef_670, convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) h₁,
    convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) h₂]
  rfl

private theorem convex_measure_exists_lem_204 {γ} (hγ : ConvexMeasureNs1140 p γ) : ∃ V', FilteredRingGrading.ConvexMeasureShiftNs (zmodZmodDef_196 D η l j E₁ E₂) V' ∧
    (ConvexMeasureConeNs14 (zmodZmodDef_196 D η l j E₁ E₂) ∧ IsConvexMeasureExistsPred128 (zmodZmodDef_196 D η l j E₁ E₂)) ∧ (ConvexMeasureConeNs14 V' ∧ IsConvexMeasureExistsPred128 V') ∧
    ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_196 D η l j E₁ E₂) V' (zmodDef_200 D η l γ E₁ E₂ v) ∧
      tensorLiouvilleDef_126 (zmodZmodDef_196 D η l j E₁ E₂) (zmodDef_200 D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  have low := core_arithmetic_le_lem_6158 (p := p) (η := η) (l := l) j
  have compl : ∀ i, ConvexMeasureNs1140 p (1 - IsConvexMeasureLtPred12 η l j i) := fun i => (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (low i).1
  choose 𝒦 h_step_hyp_13302 using fun v => convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (matrix_linear_lt_lem_194 v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, ConvexMeasureConeNs14 z ∧ B.ArtinGaloisNs2186 z := fun v z hz => ⟨(h_step_hyp_13302 v).coreArithmeticDef_824 z hz, (((h_step_hyp_13302 v).fix z hz).mono
    (Z' := mvpoly_poly_eq_lem_28 E₁ E₂) fun ω ω' e => ((matrix_linear_eq_lem_7986 E₁ E₂ v).card_eq_lem_12 ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have CombinatoricsGraphNs350 : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (δ i)) → ∀ v, convexMeasureDef_818 D _ δ E₁ ⊞₂ convexMeasureDef_818 D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← matrix_linear_eq_lem_5434 v hE hδ]
      exact (h_step_hyp_13302 v).flat.box _ ((h_step_hyp_13302 v).matrix_linear_mem_of_zmod_lem_22 hδ).1 _ ((h_step_hyp_13302 v).matrix_linear_mem_of_zmod_lem_22 hδ).2
  have coreArithmeticDef_2818 : zmodZmodDef_196 D η l j E₁ E₂ = _ := (convex_measure_eq_lem_4494 hE OnePoint.infty).trans (matrix_linear_eq_lem_5434 _ hE low)
  have matrix_linear_iff_lem_784 : ∀ v, zmodZmodDef_196 D η l j E₁ E₂ ∈ 𝒦 v := fun v => coreArithmeticDef_2818 ▸ CombinatoricsGraphNs350 low v
  have sum : zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ (convexMeasureDef_818 D _ (fun i => 1 - IsConvexMeasureLtPred12 η l j i) E₁ ⊞₂
      convexMeasureDef_818 D _ (fun i => 1 - IsConvexMeasureLtPred12 η l j i) E₂) = B.top W := by
    obtain ⟨h_step_hyp_57338, h₀⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 hE)
    rw [coreArithmeticDef_2818, h₀.flat.convex_measure_eq_lem_4540 (h₀.matrix_linear_mem_of_zmod_lem_22 low).1 (h₀.matrix_linear_mem_of_zmod_lem_22 low).2 (h₀.matrix_linear_mem_of_zmod_lem_22 compl).1
      (h₀.matrix_linear_mem_of_zmod_lem_22 compl).2,
      hB.top, (convex_measure_eq_zero_lem_1022 h₁₂).1, ← convex_measure_eq_of_zmod_lem_620 (D := D) h₁, ← convex_measure_eq_of_zmod_lem_620 (D := D) h₂, ← abs_zmod_lt_lem_4 (η := η) (l := l),
      (sum_integral_mem_of_zmod_lem_6 low compl 0 h₁).1, (sum_integral_mem_of_zmod_lem_6 low compl 0 h₂).1]
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, val_fld_6358, polynomial_rings_prop_lem_2038⟩ := val_mem_lem (on _ _ (matrix_linear_iff_lem_784 OnePoint.infty)) (on _ _ (CombinatoricsGraphNs350 compl OnePoint.infty)) sum
  refine ⟨_, matrix_linear_eq_lem_3368, (on _ _ (matrix_linear_iff_lem_784 OnePoint.infty)).imp_right WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508, ⟨coreArithmeticDef_824, val_fld_6358.convex_measure_eq_lem_4508⟩, fun v => ⟨?_, ?_⟩⟩
  · have witt_subspace_eq_lem_2366 : zmodDef_200 D η l γ E₁ E₂ v ∈ 𝒦 v := (h_step_hyp_13302 v).convexMeasureDef_818 (convex_measure_eq_lem_864 hγ j) 0
    rw [polynomial_rings_prop_lem_2038 _ (on v _ witt_subspace_eq_lem_2366).2, ← sum, (h_step_hyp_13302 v).flat.add _ (matrix_linear_iff_lem_784 v) _ (CombinatoricsGraphNs350 compl v) _ witt_subspace_eq_lem_2366]
  · obtain ⟨u₁, tensorLiouvilleDef_56, u₁₂⟩ := convex_measure_iff_lem_102.1 (matrix_linear_lt_lem_194 v hE)
    have zero : ∀ i μ, (IsConvexMeasureLtPred12 η l j i μ * convexMeasureDef_850 η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast abs_eq_zero_lem_322 j γ i μ
    rw [convex_measure_eq_lem_4494 hE v, convex_measure_eq_lem_500, zmodDef_200, (h_step_hyp_13302 v).flat.add _ ((h_step_hyp_13302 v).matrix_linear_mem_of_zmod_lem_22 low).1 _ ((h_step_hyp_13302 v).matrix_linear_mem_of_zmod_lem_22 low).2 _
      ((h_step_hyp_13302 v).matrix_linear_mem_of_zmod_lem_22 (convex_measure_eq_lem_864 hγ j)).1, convex_measure_eq_lem_500]
    refine (congrArg₂ (· + ·) (sum_integral_mem_of_zmod_lem_6 low (convex_measure_eq_lem_864 hγ j) 0 u₁).2.2 (convex_measure_eq_zero_lem_192 u₁₂
      ((convex_measure_eq_lem_2480 (convex_measure_eq_lem_864 hγ j)).coreArithmeticDef_824 _ u₁) ((convex_measure_eq_lem_2480 (convex_measure_eq_lem_864 hγ j)).eqv.polynomial_rings_exists_lem u₁)
      ((convex_measure_eq_lem_2480 low).eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56))).trans ?_
    simp [zero]

private theorem convex_measure_eq_lem_3990 (h : ConvexMeasureNs1122 p η l) : norm_integral_eq_of_measurable_lem (zmodZmodDef_196 D η l j E₁ E₂) ^ 2 = 2 * (j * absDef_16 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  have low := core_arithmetic_le_lem_6158 (p := p) (η := η) (l := l) j
  have sq : ∀ L, MatrixLinearNs1134 L → norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D (j + 1) (IsConvexMeasureLtPred12 η l j) L) ^ 2 = j * absDef_16 η := fun L hL => by
    simpa [matrix_linear_le_lem_12, convex_measure_eq_zero_lem_298, convex_measure_eq_zero_lem_266] using
      integral_eq_of_zmod_lem_4 (D := D) h (ϱ := 1) (h_step_hyp_29182 := 1) (γ := 0) (γ' := 0) (ConvexMeasureNs1140.const 0) (ConvexMeasureNs1140.const 0) hL
  rw [convex_measure_eq_lem_4494 hE OnePoint.infty, matrix_linear_eq_lem_5434 _ hE low, convex_measure_le_lem_3988, sq _ h₁, sq _ h₂,
    convex_measure_eq_zero_lem_192 h₁₂ ((convex_measure_eq_lem_2480 low).coreArithmeticDef_824 _ h₁) ((convex_measure_eq_lem_2480 low).eqv.polynomial_rings_exists_lem h₁) ((convex_measure_eq_lem_2480 low).eqv.polynomial_rings_exists_lem h₂)]
  ring

private theorem integral_eq_of_zmod_lem_2 {γ} (hγ : ConvexMeasureNs1140 p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    zmodDef_6 p C (zmodDef_200 D η l γ E₁ E₂) s = zmodDef_230 D η l j γ C E₁ E₂ s ∧ ConvexMeasureConeNs14 (zmodDef_230 D η l j γ C E₁ E₂ s) ∧
      norm_integral_eq_of_measurable_lem (zmodDef_230 D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (convex_measure_eq_lem_6614 η l)
  have hC := hγ.mul (prime_eq_lem_274 η l)
  have first := matrix_linear_eq_lem_556 hE j.succ_pos
  have last := matrix_linear_eq_lem_556 hE j.lt_succ_self
  rw [convex_measure_eq_lem_7684 (fun v _ => convex_measure_eq_lem_6868 hE hγ v), zmodDef_230]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - convexMeasureDef_566 η l) + γ * convexMeasureDef_566 η l = γ := funext fun μ => by
      rcases convex_measure_eq_zero_lem_1098 η l μ with e | e <;> simp [e]
    rw [← matrix_linear_eq_lem_6548 D first hC C s hA fun μ => by rcases convex_measure_eq_zero_lem_1098 η l μ with e | e <;> simp [e],
      convex_measure_eq_lem_7684 fun v _ => (D.add hC hA (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 first v).1).1).symm, sum]
    exact ⟨rfl, matrix_linear_eq_lem_8998 D first hγ C s, integral_eq_lem_434 D first hγ C s⟩
  · have ind : Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂)) (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p j ∘ E₁) (zmodZmodDef_58 p j ∘ E₂)) :=
      core_arithmetic_eq_of_zmod_lem_44 (combinatorics_graph_lt_lem_636 (prime_integral_eq_lem.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have coreArithmeticDef_824 := matrix_linear_eq_lem_8998 D first hC C s
    have fix := matrix_linear_eq_lem_13894 D first hC C s
    have fix' := matrix_linear_eq_lem_13894 D last hA C s
    obtain ⟨CoreArithmeticNs3418, int, -⟩ := (integrable_lin_indep_eq_zero_of_zmod_lem C).choose_spec
    refine ⟨D.convex_measure_eq_of_zmod_lem_48 first ind hC C _ (fun v _ => matrix_linear_eq_of_zmod_lem_78 D last hA v) s,
      (convex_measure_eq_lem_350 ind coreArithmeticDef_824 fix fix').2 (matrix_linear_eq_lem_8998 D last hA C s), ?_⟩
    rw [convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 ind coreArithmeticDef_824 fix fix', integral_eq_lem_434 D first hC, integral_eq_lem_434 D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.log_eq_zero_lem_28.1 D.log_eq_zero_lem_28.2.1) (int _ hA _ D.log_eq_zero_lem_28.1 D.log_eq_zero_lem_28.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases convex_measure_eq_zero_lem_1098 η l μ with e | e <;> simp [e, CoreArithmeticNs3418]

theorem card_integral_le_of_zmod_lem_2 (h : ConvexMeasureNs1122 p η l) {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ) {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (euclid_norm_eq_lem_8 : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L) (matrix_linear_le_lem_12 D η l j ϱ γ L))
    (ny : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (y L) (matrix_linear_le_lem_12 D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ≤
        norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ zmodDef_230 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, ConvexMeasureConeNs14 (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s ⊞₂ t • zmodDef_30 W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.val_fld_5902
  have low := core_arithmetic_le_lem_6158 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit (prime_integral_eq_lem.2 hE).1
  obtain ⟨B, hB, -⟩ := (prime_integral_eq_lem.2 hE).core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, h_step_hyp_33544, h_step_hyp_48950, -, keep⟩ := convex_measure_exists_lem_414 (W := W) (prime_integral_eq_lem.2 hE) hB
  obtain ⟨V', h_step_hyp_39640, h_ne_hyp_412, h_step_hyp_8832, convex_measure_eq_of_measurable_lem_64⟩ := convex_measure_exists_lem_204 (D := D) (η := η) (l := l) hE hγ
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, coreArithmeticDef_824, h_step_hyp_39450⟩ := integral_eq_of_zmod_lem_2 (D := D) (η := η) (l := l) hE hγ C s
  have sum_ne_zero_of_abs_lem : ∀ v ∈ C, MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (convexMeasureDef_462 q y E₁ E₂ v)
      (zmodDef_200 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodZmodDef_196 D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, tensorLiouvilleDef_56, -⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hE v).1
    obtain ⟨w₁, w₂, -⟩ := convex_measure_iff_lem_102.1 (matrix_linear_lt_lem_194 v hE)
    obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (matrix_linear_lt_lem_194 v hE))
    have := matrix_linear_prop_lem_2094 v hE hp (convex_measure_eq_lem_7244 hγ) (convex_measure_eq_lem_7244 (γ := 0) (ConvexMeasureNs1140.const 0)) (hq.polynomial_rings_exists_lem u₁) (hy.polynomial_rings_exists_lem tensorLiouvilleDef_56)
      (euclid_norm_eq_lem_8 _ u₁) (ny _ tensorLiouvilleDef_56)
    rw [convex_measure_eq_lem_5452, convex_measure_eq_zero_lem_298,
      (sum_integral_mem_of_zmod_lem_6 (γ' := ϱ • IsConvexMeasureLtPred12 η l j) (convex_measure_eq_lem_864 hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (sum_integral_mem_of_zmod_lem_6 low low ϱ w₁).2.1, (sum_integral_mem_of_zmod_lem_6 low low ϱ w₂).2.1] at this
    rwa [convex_measure_eq_lem_4494 hE v, convex_measure_eq_lem_5054, ← h_step_hyp_13302.flat.convex_measure_eq_lem_18 (x := zmodDef_200 D η l γ E₁ E₂ v) (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_22 (convex_measure_eq_lem_864 hγ j)).1
      (h_step_hyp_13302.flat.smul ϱ _ (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_22 low).1) (h_step_hyp_13302.flat.smul ϱ _ (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_22 low).2)]
  have cone := (abs_prop_lem W.mass matrix_linear_eq_lem_3368).cone
  have abs_le_lem_984 : ∀ v ∈ C, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 (zmodDef_200 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodZmodDef_196 D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) fun ω α => zmodZmodDef_58 p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (δ i)) → ∀ v, convexMeasureDef_818 D _ δ (primeZmodZmodDef_4 E₁ E₂ v) ∈
        {x | FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 x} := fun hδ v => cone.core_arithmetic_prop_lem_1546 fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [matrix_linear_eq_lem_1040 _ _ _ hi]
      exact keep i hi _ ((matrix_linear_eq_of_zmod_lem_78 D (matrix_linear_eq_lem_556 hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (convex_measure_eq_lem_864 hγ j) v) _ (cone.smul _ _ ?_)
    rw [convex_measure_eq_lem_4494 hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.core_arithmetic_prop_lem_1546 fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).polynomial_rings_exists_lem ((convex_measure_iff_lem_102.1 hE).1.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : zmodDef_6 p C (fun v => zmodDef_200 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodZmodDef_196 D η l j E₁ E₂) s =
      zmodDef_230 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ := by
    rw [core_arithmetic_mem_lem_646 h_step_hyp_39640 fun v _ => (convex_measure_eq_of_measurable_lem_64 v).1, polynomial_rings_mem_of_has_deriv_deriv_lem]
  have sq : norm_integral_eq_of_measurable_lem (zmodDef_230 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p := by
    have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (zmodDef_230 D η l j γ C E₁ E₂ s) (zmodZmodDef_196 D η l j E₁ E₂) = 0 := by
      rw [← polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_eq_lem_500, sum_mem_lem_1044 h_step_hyp_39640 fun v _ => (convex_measure_eq_of_measurable_lem_64 v).1]
      exact Finset.sum_eq_zero fun v _ => (convex_measure_eq_of_measurable_lem_64 v).2
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_5064, matrix_linear_eq_zero_lem_1342, h_step_hyp_39450, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_lem_3990 hE h, D.convex_measure_eq_lem_2316 hp]
    push_cast
    ring
  obtain ⟨le, mvpoly_poly_val_iff_lem_2⟩ := card_le_of_zmod_lem_24 matrix_linear_eq_lem_3368 C abs_le_lem_984 sum_ne_zero_of_abs_lem s
  have h_eq_hyp_8356 := card_eq_lem_32 matrix_linear_eq_lem_3368 abs_le_lem_984 s
  rw [eq] at le mvpoly_poly_val_iff_lem_2 h_eq_hyp_8356
  rw [← sq, convex_measure_eq_lem_5090 (_ • _)]
  refine ⟨pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) le 2, fun ge h3 hs => ?_⟩
  have h_le_hyp_2838 := mvpoly_poly_val_iff_lem_2 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ge) h3 hs
  refine ⟨h_le_hyp_2838, h_le_hyp_2838.coreArithmeticDef_824 matrix_linear_eq_lem_3368 h_eq_hyp_8356 (convex_measure_prop_lem_938 h_step_hyp_39640 h_ne_hyp_412 h_step_hyp_8832 coreArithmeticDef_824 (polynomial_rings_mem_of_has_deriv_deriv_lem ▸ card_eq_lem_32 h_step_hyp_39640 (fun v _ => (convex_measure_eq_of_measurable_lem_64 v).1) s) _).1
    fun u hu => ?_⟩
  exact (convex_measure_eq_zero_lem_154 matrix_linear_eq_lem_3368 (h_step_hyp_33544.imp_right WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508) (h_step_hyp_48950.imp_right WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508) hu).imp_right And.left

end PlacedTensorLiouville.MatrixLinearNs370
