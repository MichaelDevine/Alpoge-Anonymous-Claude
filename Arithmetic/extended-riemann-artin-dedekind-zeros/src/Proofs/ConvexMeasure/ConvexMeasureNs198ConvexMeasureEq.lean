module
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs198

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r κ : ℕ}


private theorem convex_measure_eq_lem_3072 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, artin_galois_eq_lem_276, norm_abs_le_lem_50⟩ := ha
  obtain ⟨coreArithmeticDef_2492, ⟨B, hB⟩, cont_sum_eq_lem_2, surjDef_24⟩ := hb
  refine ⟨fun m => (matrix_eq_lem_2602 m).add (coreArithmeticDef_2492 m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (artin_galois_eq_lem_276 m μ) (cont_sum_eq_lem_2 m μ)
  · rw [Pi.add_apply, norm_abs_le_lem_50 m hm, surjDef_24 m hm, add_zero]

private theorem convex_measure_mem_lem_426 (n : ℕ) : AnalyticZeroFree.ConvexMeasureNs1910 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sum_mem_lem_1888 {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, AnalyticZeroFree.ConvexMeasureNs1910 n (a i)) : AnalyticZeroFree.ConvexMeasureNs1910 n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_mem_lem_426 n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact convex_measure_eq_lem_3072 (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem convex_measure_eq_zero_of_zmod_lem_26 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : towerBound → σ → ZMod (p ^ n))
    (hG : MatrixLinearNs1134 G) : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => convex_measure_mem_lem_426 n) 0 hG
  rw [zero_smul, CoreArithmeticNs3666.zero_smul'] at h
  exact h

private theorem sum_le_of_zmod_lem_10 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, AnalyticZeroFree.ConvexMeasureNs1910 n (A i q)) {G : towerBound → σ → ZMod (p ^ n)}
    (hG : MatrixLinearNs1134 G) (x : W.M.F) :
    ∑ i ∈ s, tensorLiouvilleDef_126 x (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (A i) G) ≤ tensorLiouvilleDef_126 x (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_of_zmod_lem_26 S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, AnalyticZeroFree.ConvexMeasureNs1910 n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact sum_mem_lem_1888 s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 x (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (A j) G) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open AnalyticZeroFree.Cone CoreArithmeticNs176 in
private theorem convex_measure_le_of_zmod_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, AnalyticZeroFree.ConvexMeasureNs1910 n (A q)) (hB : ∀ q, AnalyticZeroFree.ConvexMeasureNs1910 n (B q))
    (hAB : ∀ q m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A q m μ ≤ B q m μ) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type}
    {V : towerBound → Γ} (hV : Loc V) {Y : W.M.F} (hY : ConvexMeasureConeNs2 V Y) :
    tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A E) Y ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ matrix_linear_eq_lem_80 p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := convex_measure_eq_lem_2708 S hA
  have hy := convex_measure_eq_lem_2708 S hB
  have hle : Le (ideal_mem_of_mvpoly_poly_lem S n A) (ideal_mem_of_mvpoly_poly_lem S n B) := core_arithmetic_le_lem_760 S hA hB hAB
  have polynomial_rings_eq_lem_5492 : Le (ideal_mem_of_mvpoly_poly_lem S n B) fun F => ρ • IsMvpolyPolyIdealEqZeroPred12 W F := convex_measure_eq_lem_5502 S hB hρ
  have h_step_hyp_19990 : Le (ideal_mem_of_mvpoly_poly_lem S n B) (ideal_mem_of_mvpoly_poly_lem S n B) := core_arithmetic_le_lem_760 S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_le_hyp_11556 : DependsOn (mvpoly_poly_eq_lem_28 E V) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI₁ hI₂
  obtain ⟨C, J, h_le_hyp_3272, hC, h_abs_le_hyp_124⟩ := disjoint_exists_lem_62 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_hyp_53434 : DependsOn C (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_abs_le_hyp_124
  have h_step_hyp_32004 : Indep C (mvpoly_poly_eq_lem_28 E V) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_53434 h_le_hyp_11556 h_le_hyp_3272.symm
  have hCE : Indep C E :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V)
  have h_step_hyp_40454 : Indep C V :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.inj_eq_lem_156 E V)
  have h_step_hyp_20452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C E) := convex_measure_iff_lem_102.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', h_step_hyp_60346⟩ : ∃ A' : towerBound → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A' C) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_20452.swap (fun c => -c)
    rw [h_step_hyp_60346]
    simpa only [sub_eq_add_neg] using h
  have hA' : MatrixLinearNs1134 A' := hAC.computable_eq_lem_10
  have h_step_hyp_3600 : Indep A' C := hAC.mvpoly_poly_val_le_lem
  have h_step_hyp_29998 : Indep E C := hCE.symm
  have h_eq_hyp_9726 : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact add_sub_cancel (C ω) (E ω)
  have h_eq_hyp_3770 : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_hyp_37646 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n B A') := hy.coreArithmeticDef_824 A' hA'
  have h_step_hyp_4228 : ConvexMeasureConeNs2 A' (ideal_mem_of_mvpoly_poly_lem S n B A') := hy.eqv.polynomial_rings_exists_lem hA'
  have h_step_hyp_160 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n B E) := hy.coreArithmeticDef_824 E hE
  have h_step_hyp_51344 : ConvexMeasureConeNs2 E (ideal_mem_of_mvpoly_poly_lem S n B E) := hy.eqv.polynomial_rings_exists_lem hE
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n A C) := hu.coreArithmeticDef_824 C hC
  have hfC : ConvexMeasureConeNs2 C (ideal_mem_of_mvpoly_poly_lem S n A C) := hu.eqv.polynomial_rings_exists_lem hC
  have h_step_hyp_51402 : ConvexMeasureConeNs2 C (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hC.1) ρ
  have h1 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A E) Y ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A') Y := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 Y (ideal_mem_of_mvpoly_poly_lem S n A E) (ideal_mem_of_mvpoly_poly_lem S n B A')
    have hp := convex_measure_le_lem_1746 hy h_step_hyp_19990 hA' (hY.convex_measure_eq_lem_7594 ⟨I₂, hI₂⟩)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ideal_mem_of_mvpoly_poly_lem S n A E), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ideal_mem_of_mvpoly_poly_lem S n B A'), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y] at hb
    linarith
  have h2 : ideal_mem_of_mvpoly_poly_lem S n A E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A' = ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A' := by
    have h := hle C A' hAC.swap
    rw [h_eq_hyp_9726] at h
    exact h
  have h0 : tensorLiouvilleDef_126 (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) Y = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_40454 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hC.1) ρ) h_step_hyp_51402 hY
  have h3 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A') Y ≤
      tensorLiouvilleDef_126 ((ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A') ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) Y := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 Y (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A') (ρ • IsMvpolyPolyIdealEqZeroPred12 W C)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A'), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ρ • IsMvpolyPolyIdealEqZeroPred12 W C),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 Y] at hb
    linarith
  have e1 : (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B A') ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C =
      ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n B A' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (ideal_mem_of_mvpoly_poly_lem S n A C) (ideal_mem_of_mvpoly_poly_lem S n B A'), ← (convex_measure_eq_lem_3186 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402).2]
    exact ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402
  have e2 : ideal_mem_of_mvpoly_poly_lem S n B A' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = ideal_mem_of_mvpoly_poly_lem S n B E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C := by
    have h := convex_measure_eq_lem_4232 hy.eqv polynomial_rings_eq_lem_5492 hA' h_step_hyp_3600 id
    rw [h_eq_hyp_3770] at h
    exact h.symm
  have matrix_linear_eq_lem_9940 : ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n B E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) =
      ideal_mem_of_mvpoly_poly_lem S n B E ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) :=
    (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_29998 h_step_hyp_160 h_step_hyp_51344 hfC h_step_hyp_51402).symm
  have h_le_hyp_9538 : IsMvpolyPolyIdealEqZeroPred12 W C = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) :=
    (WittSubspaceNs122.Is.top h_abs_le_hyp_124).symm.trans
      (WittSubspaceNs122.Is.top ((CombinatoricsGraphNs104.convex_measure_iff_lem_158).2 (convex_measure_iff_lem_304 J)))
  have hX : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    have hk := ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 (W := W) (hfC.convex_measure_prop_lem_1182 h_step_hyp_53434)
    have h_step_hyp_12440 : IsConvexMeasureExistsPred128 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) :=
      ⟨J, (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)).convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)⟩
    have h := (convex_measure_prop_lem_938 (disjoint_eq_lem_36 J) ⟨convex_measure_eq_lem_3042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J), h_step_hyp_12440⟩
      ⟨CoreArithmeticConeNs.matrix_linear_eq_lem_8038 J, ⟨J, CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J⟩⟩ h_ne_zero_hyp_828 hk ρ).1
    rw [h_le_hyp_9538]
    exact h
  have h_step_hyp_45428 : ConvexMeasureConeNs2 C (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_178 hfC h_step_hyp_51402
  have h5 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B E ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C)) Y = tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B E) Y := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_32004 hX h_step_hyp_45428 (h_step_hyp_51344.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V))
      (hY.mono (CombinatoricsGraphNs104.inj_eq_lem_156 E V))
  rw [h2] at h1
  rw [e1, e2, matrix_linear_eq_lem_9940, h5] at h3
  linarith

def zmodDef_124 (n : ℕ) (t : AbsAbsStruct r) (Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : Node2) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u

def convexMeasureDef_828 (r : ℕ) (U : Set ℝ) : AbsAbsStruct r := fun i => AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem (r - (i : ℕ)) U

def convexMeasureDef_524 (r : ℕ) (U : Set ℝ) : AbsAbsStruct r := fun _ => AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem r U


private def matrixMatrixDef_102 (u : Node2) (t : AbsAbsStruct r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def zmodZmodDef_260 {n : ℕ} (u : Node2) (Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    towerBound → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => sumDef_528 (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def zmodZmodDef_234 {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := sumDef_528 s
  invFun := sumDef_528 (-s)
  left_inv z := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]
  right_inv z := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

private theorem convex_measure_prop_of_zmod_lem_294 {n : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (u : Node2) :
    MatrixLinearNs1134 (zmodZmodDef_260 u Z) := by
  cases u with
  | none =>
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 (Equiv.piCongrRight fun _ : Fin κ => zmodZmodDef_234 r (v : ZMod (p ^ n)))
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem convex_measure_prop_lem_1660 {n : ℕ} {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (u : Node2) (q : Fin κ × Fin (r + 1)) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (matrixMatrixDef_102 u t q) := by
  cases u <;> exact ht _

private theorem convex_measure_eq_of_zmod_lem_174 {n : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {t : AbsAbsStruct r}
    (ht : IsConvexMeasureEqPred56 n t) (u : Node2) :
    zmodDef_124 S n t Z u = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (matrixMatrixDef_102 u t) (zmodZmodDef_260 u Z) := by
  classical
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun q ω => zmodZmodDef_260 u Z ω q) (convex_measure_prop_of_zmod_lem_294 IsConvexMeasureExistsPred82 u)
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  rw [CoreArithmeticNs488.core_arithmetic_eq_lem_576 h_step_hyp_57356 fun q => hmem q _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (convex_measure_prop_lem_1660 ht u q))]
  cases u <;> rfl

theorem convex_measure_lt_of_measurable_lem {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    simp [show ¬ j < m by omega]

theorem measurable_le_lem_40 (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U j μ ≤ 1 := by
  unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem sum_mem_lem_1496 {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → AbsAbsStruct r} (ht : ∀ i ∈ s, IsConvexMeasureEqPred56 n (t i)) :
    IsConvexMeasureEqPred56 n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact sum_mem_lem_1888 s fun j hj => ht j hj i

theorem sum_le_of_zmod_lem_58 {n : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type}
    (s : Finset ι) {t : ι → AbsAbsStruct r} (ht : ∀ i ∈ s, IsConvexMeasureEqPred56 n (t i)) (u : Node2) (x : W.M.F) :
    ∑ i ∈ s, tensorLiouvilleDef_126 x (zmodDef_124 S n (t i) Z u) ≤ tensorLiouvilleDef_126 x (zmodDef_124 S n (∑ i ∈ s, t i) Z u) := by
  have hrows : matrixMatrixDef_102 u (∑ i ∈ s, t i) = ∑ i ∈ s, matrixMatrixDef_102 (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [matrixMatrixDef_102, Finset.sum_apply]
  calc ∑ i ∈ s, tensorLiouvilleDef_126 x (zmodDef_124 S n (t i) Z u)
      = ∑ i ∈ s, tensorLiouvilleDef_126 x (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (matrixMatrixDef_102 u (t i)) (zmodZmodDef_260 u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 (ht i hi) u]
    _ ≤ tensorLiouvilleDef_126 x (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (∑ i ∈ s, matrixMatrixDef_102 u (t i)) (zmodZmodDef_260 u Z)) :=
        sum_le_of_zmod_lem_10 S s (fun i hi q => convex_measure_prop_lem_1660 (ht i hi) u q) (convex_measure_prop_of_zmod_lem_294 IsConvexMeasureExistsPred82 u) x
    _ = tensorLiouvilleDef_126 x (zmodDef_124 S n (∑ i ∈ s, t i) Z u) := by
        rw [convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 (sum_mem_lem_1496 s ht) u, hrows]

theorem convex_measure_le_of_zmod_lem_66 {n : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a b : AbsAbsStruct r}
    (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) (hab : ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i j μ ≤ b i j μ) {Γ : Type} {V : towerBound → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : ConvexMeasureConeNs2 V Y) :
    tensorLiouvilleDef_126 Y (zmodDef_124 S n a Z (some 0)) ≤ tensorLiouvilleDef_126 Y (zmodDef_124 S n b Z (some 0)) := by
  rw [convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 ha, convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 hb, convex_measure_eq_lem_500 Y, convex_measure_eq_lem_500 Y]
  exact convex_measure_le_of_zmod_lem_12 S (convex_measure_prop_lem_1660 ha (some 0)) (convex_measure_prop_lem_1660 hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (convex_measure_prop_of_zmod_lem_294 IsConvexMeasureExistsPred82 _) hV hY

theorem convex_measure_le_of_zmod_lem_4 {n : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {t : AbsAbsStruct r}
    (ht : IsConvexMeasureEqPred56 n t) {η : ℕ → ℝ → ℝ≥0} (hη : AnalyticZeroFree.ConvexMeasureNs1910 n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : Node2)
    {Γ : Type} {V : towerBound → Γ} (hV : Loc V) {Y : W.M.F} (hY : ConvexMeasureConeNs2 V Y) :
    tensorLiouvilleDef_126 Y (zmodDef_124 S n t Z u) ≤ tensorLiouvilleDef_126 Y (zmodDef_124 S n (fun _ => η) Z (some 0)) := by
  have hc : IsConvexMeasureEqPred56 n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have h_lt_hyp_1880 : ∀ k, MatrixLinearNs1134 fun ω => Z ω k := fun k =>
    IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have coreArithmeticDef_2740 : zmodDef_124 S n (fun _ => η) Z u = zmodDef_124 S n (fun _ => η) Z (some 0) := by
    unfold zmodDef_124
    congr 1
    funext k
    rw [convex_measure_eq_lem_7518 S hc (fun _ => rfl) (h_lt_hyp_1880 k) u, convex_measure_eq_lem_7518 S hc (fun _ => rfl) (h_lt_hyp_1880 k) (some 0)]
  rw [← coreArithmeticDef_2740, convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 ht, convex_measure_eq_of_zmod_lem_174 S IsConvexMeasureExistsPred82 hc, convex_measure_eq_lem_500 Y, convex_measure_eq_lem_500 Y]
  refine convex_measure_le_of_zmod_lem_12 S (convex_measure_prop_lem_1660 ht _) (convex_measure_prop_lem_1660 hc _) (fun q m μ _ => ?_) (convex_measure_prop_of_zmod_lem_294 IsConvexMeasureExistsPred82 _) hV hY
  cases u <;> exact hle _ _ _

end ArtinDedekindLSeries.Filter.ConvexMeasureNs198
