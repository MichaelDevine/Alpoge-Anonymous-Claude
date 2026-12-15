module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1702
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem measurable_prime_le_lem_8 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (artinGaloisDef_1432 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem artin_galois_le_of_val_lem {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [artinGaloisDef_1432, hμ]

omit [Fact p.Prime] in
theorem convex_measure_mem_lem_300 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h, artinGaloisDef_1432, hμ]

theorem convex_measure_le_lem_2330 {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem convex_measure_mem_lem_426 : ConvexMeasureNs1910 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem combinatorics_graph_eq_lem_3096 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem convex_measure_eq_lem_3072 {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem sum_mem_lem_1888 {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, ConvexMeasureNs1910 n (a i)) :
    ConvexMeasureNs1910 n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (convex_measure_mem_lem_426 (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact convex_measure_eq_lem_3072 (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem convex_measure_prop_of_measurable_lem_60 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {j : ℕ} (hj : j ≤ n) :
    ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsPrimeZmodLtPred4
    split_ifs
    · exact measurable_prime_le_lem_8 hU
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4
    split_ifs
    · exact artin_galois_le_of_val_lem hUI μ
    · simp
  · unfold IsPrimeZmodLtPred4
    split_ifs <;> first | omega | simp
  · unfold IsPrimeZmodLtPred4
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem convex_measure_prop_of_measurable_lem_22 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : ConvexMeasureNs1910 n (IsConvexMeasureLtPred24 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsConvexMeasureLtPred24
    split_ifs
    · exact measurable_prime_le_lem_8 hU
    · exact (measurable_prime_le_lem_8 hU).const_smul _
    · exact measurable_const
  · unfold IsConvexMeasureLtPred24
    split_ifs
    · exact artin_galois_le_of_val_lem hUI μ
    · exact (convex_measure_le_lem_2330 tsub_le_self _ μ).trans (artin_galois_le_of_val_lem hUI μ)
    · simp
  · unfold IsConvexMeasureLtPred24
    split_ifs <;> first | omega | exact le_rfl | exact convex_measure_le_lem_2330 tsub_le_self _ μ | simp
  · unfold IsConvexMeasureLtPred24
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem convex_measure_prop_of_measurable_lem_66 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : ConvexMeasureNs1910 n (IsZmodLtPred2 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsZmodLtPred2
    split_ifs
    · exact measurable_prime_le_lem_8 hU
    · exact (measurable_prime_le_lem_8 hU).const_smul _
    · exact measurable_const
  · unfold IsZmodLtPred2
    split_ifs
    · exact artin_galois_le_of_val_lem hUI μ
    · exact (convex_measure_le_lem_2330 hε _ μ).trans (artin_galois_le_of_val_lem hUI μ)
    · simp
  · unfold IsZmodLtPred2
    split_ifs <;> first | omega | exact le_rfl | exact convex_measure_le_lem_2330 hε _ μ | simp
  · unfold IsZmodLtPred2
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem convex_measure_le_lem_1430 {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    IsZmodLtPred2 U m ε i μ ≤ IsConvexMeasureLtPred24 U m ε i μ := by
  unfold IsZmodLtPred2 IsConvexMeasureLtPred24
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem core_arithmetic_mem_lem_430 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_le_lem_618 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (l.map fun i => tensorLiouvilleDef_126 z (u i)).sum ≤ tensorLiouvilleDef_126 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [convex_measure_le_lem_3684 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem convex_measure_mem_of_zmod_lem_2 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → zmodDef_164 S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, h_step_hyp_57356, hG, -⟩ := ConvexMeasureNs688.core_arithmetic_mem_lem_204 S (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 n a → ∀ m, CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  refine ⟨ℒ, h_step_hyp_57356, fun a c ha hc => ?_⟩
  simp only [zmodDef_164, convexMeasureDef_462]
  exact h_step_hyp_57356.box _ (core_arithmetic_mem_lem_430 h_step_hyp_57356 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (core_arithmetic_mem_lem_430 h_step_hyp_57356 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem convex_measure_eq_of_zmod_lem_330 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : zmodDef_164 S n (t • a) (t • c) E₁ E₂ s = t • zmodDef_164 S n a c E₁ E₂ s := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
  simp only [zmodDef_164, convexMeasureDef_462]
  rw [artin_galois_mem_lem_746 S ha t hl.computable_eq_lem_10, artin_galois_mem_lem_746 S hc t hl.snd, convex_measure_eq_lem_5054]

theorem convex_measure_eq_zero_of_zmod_lem_6 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) : zmodDef_164 S n 0 0 E₁ E₂ s = 0 := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
  simp only [zmodDef_164, convexMeasureDef_462]
  rw [artin_galois_eq_zero_lem_536 S hl.computable_eq_lem_10, artin_galois_eq_zero_lem_536 S hl.snd, convex_measure_eq_lem_2852]

theorem sum_mem_of_zmod_lem_4 {κ : Type} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, ConvexMeasureNs1910 n (a i)) (hc : ∀ i ∈ t, ConvexMeasureNs1910 n (c i)) :
    core_arithmetic_prop_lem_1546 t (fun i => w i • zmodDef_164 S n (a i) (c i) E₁ E₂ s) =
      zmodDef_164 S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, h_step_hyp_57356, hmem⟩ := convex_measure_mem_of_zmod_lem_2 S hE s
  induction t using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_of_zmod_lem_6 S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, ConvexMeasureNs1910 n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, ConvexMeasureNs1910 n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [MatrixLinearNs2036.ConvexMeasureFlatNs2.matrix_linear_prop_lem_14 ⟨ℒ, h_step_hyp_57356, fun j hj => h_step_hyp_57356.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      convex_measure_eq_of_zmod_lem_370 S (combinatorics_graph_eq_lem_3096 hai _) (sum_mem_lem_1888 t fun j hj => combinatorics_graph_eq_lem_3096 (ha' j hj) _)
        (combinatorics_graph_eq_lem_3096 hci _) (sum_mem_lem_1888 t fun j hj => combinatorics_graph_eq_lem_3096 (hc' j hj) _) hE s,
      convex_measure_eq_of_zmod_lem_330 S hai hci hE]

theorem convex_measure_eq_lem_1314 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M M' : ConvexMeasureNs826.{0} K}
    (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (ξ η : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.hom φ hφ (ξ ⊞₂ η) = ConvexMeasureNs1422.hom φ hφ ξ ⊞₂ ConvexMeasureNs1422.hom φ hφ η :=
  FilteredRingGrading.abs_mem_lem_208 _ _ _ (ConvexMeasureNs1758.convex_measure_eq_lem_4958 φ hφ) ξ η

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M M' : ConvexMeasureNs826.{0} K}
    (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (t : ℝ≥0)
    (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422.hom φ hφ (t • ξ) = t • ConvexMeasureNs1422.hom φ hφ ξ :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t ξ

theorem convex_measure_prop_lem_116 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M M' : ConvexMeasureNs826.{0} K}
    (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {σ : Type}
    (s : Finset σ) (u : σ → ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422.hom φ hφ (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => ConvexMeasureNs1422.hom φ hφ (u i) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ,
      ConvexMeasureNs1422.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => ConvexMeasureNs1422.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [convex_measure_eq_lem_1314, ih]
  exact key _

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_92 (c : ℝ≥0) (g : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c • g) = c • AnalyticZeroFree.core_arithmetic_prop_lem_2 p g := by
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]

theorem sum_mem_lem_858 (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : primeIntegralPrimeDef p (c • g) (d • g') = c * d * primeIntegralPrimeDef p g g' := by
  simp only [primeIntegralPrimeDef, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem sum_mem_lem_742 (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    matrixMatrixDef_4 p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g') := by
  simp only [matrixMatrixDef_4, convex_measure_lt_lem_92, sum_mem_lem_858, Finset.sum_mul]

theorem sum_mem_lem_208 (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    matrixMatrixDef_4 p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a k)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := by
  simp only [matrixMatrixDef_4, convex_measure_lt_lem_92]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := sum_mem_lem_858 (p := p) 1 (β k) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a k)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g)
  simpa using h

theorem convex_measure_eq_zero_of_disjoint_lem_4 {U U' : Set ℝ} (h : Disjoint U U') : primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U') = 0 := by
  have h0 : ∀ μ, (artinGaloisDef_1432 U μ : ℝ) * artinGaloisDef_1432 U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [artinGaloisDef_1432, hμ']
    · simp [artinGaloisDef_1432, hμ]
  simp [primeIntegralPrimeDef, h0]

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_218 (j : ℕ) (g : ℝ → ℝ≥0) :
    IsPrimeZmodLtPred4 j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold IsPrimeZmodLtPred4
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_404 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    IsConvexMeasureLtPred24 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • artinGaloisDef_1432 U := by
  funext k
  unfold IsConvexMeasureLtPred24
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_10 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    IsZmodLtPred2 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • artinGaloisDef_1432 U := by
  funext k
  unfold IsZmodLtPred2
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sum_eq_lem_552 {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v core_arithmetic_eq_lem_15176
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, core_arithmetic_eq_lem_15176⟩
    rw [← Finset.add_sum_erase t _ core_arithmetic_eq_lem_15176, hA v core_arithmetic_eq_lem_15176,
      Finset.sum_congr rfl fun w hw => hB v core_arithmetic_eq_lem_15176 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem core_arithmetic_eq_lem_15176, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end AnalyticZeroFree.ConvexMeasureNs1702
