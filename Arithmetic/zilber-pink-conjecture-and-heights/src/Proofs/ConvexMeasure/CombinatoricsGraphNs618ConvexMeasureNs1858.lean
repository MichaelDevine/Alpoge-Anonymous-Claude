module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

def ConvexMeasureNs1858 (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0

theorem ConvexMeasureNs1858.add {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1858 p γ) (h' : ConvexMeasureNs1858 p γ') : ConvexMeasureNs1858 p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, core_arithmetic_eq_lem_15176⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [core_arithmetic_eq_lem_15176 μ hμ, hv' μ hμ]

theorem ConvexMeasureNs1858.core_arithmetic_prop_lem_8 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, ConvexMeasureNs1858 p (γ i)) :
    ConvexMeasureNs1858 p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact ConvexMeasureNs1858.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ConvexMeasureNs1858.core_arithmetic_prop_lem_12 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1858 p γ) (h' : Measurable γ') : ConvexMeasureNs1858 p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, core_arithmetic_eq_lem_15176⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [core_arithmetic_eq_lem_15176 μ hμ]

theorem convex_measure_prop_of_measurable_lem_116 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    ConvexMeasureNs1858 p (artinGaloisDef_1432 U) := by
  exact ⟨measurable_prime_le_lem_8 hU, ⟨p, convex_measure_le_lem_3486 hW hUI⟩, fun μ hμ => convex_measure_eq_zero_lem_790 fun h => hμ (hUI h)⟩

theorem convex_measure_eq_lem_384 {η l : ℝ} (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) : ConvexMeasureNs1858 p ((lo η l).toNNReal • convexMeasureDef_566 η l) := by
  have hA := measurable_subset_lem h_le_hyp_860
  have h1 : ∀ μ, convexMeasureDef_566 η l μ ≤ 1 := fun μ => by
    unfold convexMeasureDef_566
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)} {m : ℕ}

private def abelian_heights_eq_lem_2828 (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem convex_measure_prop_lem_1548 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    ConvexMeasureNs1910 n (abelian_heights_eq_lem_2828 m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold abelian_heights_eq_lem_2828; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold abelian_heights_eq_lem_2828; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold abelian_heights_eq_lem_2828; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold abelian_heights_eq_lem_2828; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem convex_measure_eq_lem_7252 (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    abelian_heights_eq_lem_2828 m d (γ + γ') = abelian_heights_eq_lem_2828 m d γ + abelian_heights_eq_lem_2828 m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold abelian_heights_eq_lem_2828
  split_ifs <;> simp [smul_add]

private theorem convex_measure_eq_zero_lem_134 (m : ℕ) (d : ℝ≥0) : abelian_heights_eq_lem_2828 m d 0 = 0 := by
  funext i
  unfold abelian_heights_eq_lem_2828
  split_ifs <;> simp

private theorem convex_measure_le_lem_3518 {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    abelian_heights_eq_lem_2828 m d γ i μ ≤ abelian_heights_eq_lem_2828 m d' γ i μ := by
  unfold abelian_heights_eq_lem_2828
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem convex_measure_eq_lem_4342 {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • IsPrimeZmodLtPred4 m γ + d • IsPrimeZmodLtPred4 (m + 1) γ = abelian_heights_eq_lem_2828 m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold IsPrimeZmodLtPred4 abelian_heights_eq_lem_2828
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem abs_lt_lem_234 (m : ℕ) (γ : ℝ → ℝ≥0) : IsPrimeZmodLtPred4 (m + 1) γ = abelian_heights_eq_lem_2828 m 1 γ := by
  funext i
  unfold IsPrimeZmodLtPred4 abelian_heights_eq_lem_2828
  split_ifs <;> first | omega | simp

private theorem abs_lt_lem_8 (m : ℕ) (γ : ℝ → ℝ≥0) : IsPrimeZmodLtPred4 m γ = abelian_heights_eq_lem_2828 m 0 γ := by
  funext i
  unfold IsPrimeZmodLtPred4 abelian_heights_eq_lem_2828
  split_ifs <;> first | omega | simp

private theorem convex_measure_eq_lem_3994 (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (c • γ) (d • γ') = (c : ℝ) * d * primeIntegralPrimeDef p γ γ' := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem convex_measure_eq_lem_6256 (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    primeIntegralPrimeDef_4 p (c • γ) (c • γ') = (c : ℝ) ^ 2 * primeIntegralPrimeDef_4 p γ γ' := by
  unfold primeIntegralPrimeDef_4
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem convex_measure_eq_zero_lem_102 : primeIntegralPrimeDef_4 p 0 0 = 0 := by
  unfold primeIntegralPrimeDef_4
  simp

private theorem convex_measure_eq_zero_lem_930 (γ γ' : ℝ → ℝ≥0) : 0 ≤ primeIntegralPrimeDef p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem convex_measure_eq_zero_lem_542 {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ matrix_linear_eq_lem_80 p, abelian_heights_eq_lem_2828 m d γ i μ = 0 := fun μ hμ => by
  unfold abelian_heights_eq_lem_2828
  split_ifs <;> simp [h μ hμ]

private theorem convex_measure_eq_lem_6584 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n)
    (d d' : ℝ≥0) : matrixMatrixDef_4 p n (abelian_heights_eq_lem_2828 m d γ) (abelian_heights_eq_lem_2828 m d' γ') = ((m : ℝ) + (d : ℝ) * d') * primeIntegralPrimeDef p γ γ' := by
  unfold matrixMatrixDef_4
  have hi : ∀ i, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (abelian_heights_eq_lem_2828 m d γ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (abelian_heights_eq_lem_2828 m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * primeIntegralPrimeDef p γ γ' := fun i => by
    rw [convex_measure_eq_zero_lem_654 (convex_measure_eq_zero_lem_542 hγ.2.2 i), convex_measure_eq_zero_lem_654 (convex_measure_eq_zero_lem_542 hγ'.2.2 i)]
    unfold abelian_heights_eq_lem_2828
    split_ifs
    · ring
    · rw [convex_measure_eq_lem_3994]
    · rw [sum_eq_zero_lem_276]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_mem_lem_2202 hm]
  ring

private theorem convex_measure_eq_lem_6966 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n)
    (d : ℝ≥0) : finrankSubmoduleLogDef p n (abelian_heights_eq_lem_2828 m d γ) (abelian_heights_eq_lem_2828 m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * primeIntegralPrimeDef_4 p γ γ' := by
  unfold finrankSubmoduleLogDef
  have hi : ∀ i, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (abelian_heights_eq_lem_2828 m d γ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (abelian_heights_eq_lem_2828 m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * primeIntegralPrimeDef_4 p γ γ' := fun i => by
    rw [convex_measure_eq_zero_lem_654 (convex_measure_eq_zero_lem_542 hγ.2.2 i), convex_measure_eq_zero_lem_654 (convex_measure_eq_zero_lem_542 hγ'.2.2 i)]
    unfold abelian_heights_eq_lem_2828
    split_ifs
    · ring
    · rw [convex_measure_eq_lem_6256]
    · rw [convex_measure_eq_zero_lem_102]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_mem_lem_2202 hm]
  ring

def zmodZmodDef_60 (S : WittSubspaceNs1120 D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) γ) (IsPrimeZmodLtPred4 m γ) E₁ E₂ v

def zmodDef_264 (S : WittSubspaceNs1120 D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  zmodDef_164 S n (ε • IsPrimeZmodLtPred4 m γ + (1 - ε) • IsPrimeZmodLtPred4 (m + 1) γ) ((1 - ε) • IsPrimeZmodLtPred4 m γ + ε • IsPrimeZmodLtPred4 (m + 1) γ) E₁ E₂ v

private theorem convex_measure_eq_of_zmod_lem_150 (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodZmodDef_60 S n m γ E₁ E₂ v = zmodDef_164 S n (abelian_heights_eq_lem_2828 m 1 γ) (abelian_heights_eq_lem_2828 m 0 γ) E₁ E₂ v := by
  unfold zmodZmodDef_60
  rw [abs_lt_lem_234, abs_lt_lem_8]

private theorem convex_measure_eq_of_zmod_lem_200 {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodDef_264 S n m ε γ E₁ E₂ v = zmodDef_164 S n (abelian_heights_eq_lem_2828 m (1 - ε) γ) (abelian_heights_eq_lem_2828 m ε γ) E₁ E₂ v := by
  unfold zmodDef_264
  rw [convex_measure_eq_lem_4342 (add_tsub_cancel_of_le hε), convex_measure_eq_lem_4342 (tsub_add_cancel_of_le hε)]

private theorem convex_measure_eq_zero_of_zmod_lem_6 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) : zmodDef_164 S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  unfold zmodDef_164 convexMeasureDef_462
  rw [artin_galois_eq_zero_lem_536 S hL.computable_eq_lem_10, artin_galois_eq_zero_lem_536 S hL.snd, convex_measure_eq_lem_2852]

theorem convex_measure_eq_of_zmod_lem_34 (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n (IsConvexMeasureLtPred24 U m ε) (IsZmodLtPred2 U m ε) E₁ E₂ v = zmodDef_264 S n m ε (artinGaloisDef_1432 U) E₁ E₂ v := by
  rw [convex_measure_eq_of_zmod_lem_200 S hε]
  rfl

theorem convex_measure_eq_of_zmod_lem_646 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodZmodDef_60 S n m (γ + γ') E₁ E₂ v = zmodZmodDef_60 S n m γ E₁ E₂ v ⊞₂ zmodZmodDef_60 S n m γ' E₁ E₂ v := by
  rw [convex_measure_eq_of_zmod_lem_150, convex_measure_eq_of_zmod_lem_150, convex_measure_eq_of_zmod_lem_150, convex_measure_eq_lem_7252, convex_measure_eq_lem_7252]
  exact convex_measure_eq_of_zmod_lem_370 S (convex_measure_prop_lem_1548 hγ hm le_rfl) (convex_measure_prop_lem_1548 hγ' hm le_rfl) (convex_measure_prop_lem_1548 hγ hm zero_le)
    (convex_measure_prop_lem_1548 hγ' hm zero_le) hE v

theorem convex_measure_eq_of_zmod_lem_284 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodDef_264 S n m ε (γ + γ') E₁ E₂ v = zmodDef_264 S n m ε γ E₁ E₂ v ⊞₂ zmodDef_264 S n m ε γ' E₁ E₂ v := by
  rw [convex_measure_eq_of_zmod_lem_200 S hε, convex_measure_eq_of_zmod_lem_200 S hε, convex_measure_eq_of_zmod_lem_200 S hε, convex_measure_eq_lem_7252, convex_measure_eq_lem_7252]
  exact convex_measure_eq_of_zmod_lem_370 S (convex_measure_prop_lem_1548 hγ hm tsub_le_self) (convex_measure_prop_lem_1548 hγ' hm tsub_le_self) (convex_measure_prop_lem_1548 hγ hm hε)
    (convex_measure_prop_lem_1548 hγ' hm hε) hE v

theorem convex_measure_eq_of_zmod_lem_46 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_264 S n m ε γ E₁ E₂ v) (zmodDef_264 S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * primeIntegralPrimeDef p γ γ' := by
  have prop_fld_734 : ε ≤ 1 := hε.trans tsub_le_self
  rw [convex_measure_eq_of_zmod_lem_200 S prop_fld_734, convex_measure_eq_of_zmod_lem_200 S prop_fld_734,
    convex_measure_eq_of_zmod_lem_580 S (convex_measure_prop_lem_1548 hγ hm tsub_le_self) (convex_measure_prop_lem_1548 hγ' hm tsub_le_self) (convex_measure_prop_lem_1548 hγ hm prop_fld_734)
      (convex_measure_prop_lem_1548 hγ' hm prop_fld_734) (fun i μ _ => convex_measure_le_lem_3518 hε i μ) (fun i μ _ => convex_measure_le_lem_3518 hε i μ) hE v,
    convex_measure_eq_lem_6584 hγ hγ' hm, convex_measure_eq_lem_6584 hγ hγ' hm]
  ring

theorem convex_measure_eq_of_zmod_lem_544 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodDef_264 S n m ε γ E₁ E₂ v) (zmodDef_264 S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * primeIntegralPrimeDef_4 p γ γ' := by
  rw [convex_measure_eq_of_zmod_lem_200 S hε, convex_measure_eq_of_zmod_lem_200 S hε,
    CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_358 S (convex_measure_prop_lem_1548 hγ hm tsub_le_self) (convex_measure_prop_lem_1548 hγ hm hε)
      (convex_measure_prop_lem_1548 hγ' hm tsub_le_self) (convex_measure_prop_lem_1548 hγ' hm hε) hE v,
    convex_measure_eq_lem_6966 hγ hγ' hm, convex_measure_eq_lem_6966 hγ hγ' hm]
  ring

theorem convex_measure_eq_of_zmod_lem_296 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodZmodDef_60 S n m γ E₁ E₂ v) (zmodZmodDef_60 S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * primeIntegralPrimeDef_4 p γ γ' := by
  rw [convex_measure_eq_of_zmod_lem_150, convex_measure_eq_of_zmod_lem_150,
    CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_358 S (convex_measure_prop_lem_1548 hγ hm le_rfl) (convex_measure_prop_lem_1548 hγ hm zero_le)
      (convex_measure_prop_lem_1548 hγ' hm le_rfl) (convex_measure_prop_lem_1548 hγ' hm zero_le) hE v,
    convex_measure_eq_lem_6966 hγ hγ' hm, convex_measure_eq_lem_6966 hγ hγ' hm]
  push_cast
  ring

theorem sum_le_of_zmod_lem_32 {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, ConvexMeasureNs1858 p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, tensorLiouvilleDef_126 u (zmodDef_264 S n m ε (γ i) E₁ E₂ v) ≤ tensorLiouvilleDef_126 u (zmodDef_264 S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, convex_measure_eq_of_zmod_lem_200 S hε, convex_measure_eq_zero_lem_134, convex_measure_eq_zero_lem_134, convex_measure_eq_zero_of_zmod_lem_6 S hE v,
      convex_measure_eq_zero_lem_128]
  · have hs : ∀ i ∈ s, ConvexMeasureNs1858 p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      convex_measure_eq_of_zmod_lem_284 S (h a (Finset.mem_insert_self a s)) (ConvexMeasureNs1858.core_arithmetic_prop_lem_8 hs) hm hε hE v]
    linarith [ih hs, convex_measure_le_lem_3684 u (zmodDef_264 S n m ε (γ a) E₁ E₂ v) (zmodDef_264 S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem convex_measure_le_of_zmod_lem_94 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1858 p γ) (hγ' : ConvexMeasureNs1858 p γ') (hm : m < n)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ tensorLiouvilleDef_126 (zmodZmodDef_60 S n m γ E₁ E₂ w) (zmodZmodDef_60 S n m γ' E₁ E₂ v) := by
  rw [convex_measure_eq_of_zmod_lem_150, convex_measure_eq_of_zmod_lem_150]
  have h_step_hyp_48100 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, abelian_heights_eq_lem_2828 m 0 γ i μ ≤ abelian_heights_eq_lem_2828 m 1 γ i μ := fun i μ _ => convex_measure_le_lem_3518 zero_le i μ
  have h_le_hyp_11718 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, abelian_heights_eq_lem_2828 m 0 γ' i μ ≤ abelian_heights_eq_lem_2828 m 1 γ' i μ := fun i μ _ => convex_measure_le_lem_3518 zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [convex_measure_eq_of_zmod_lem_580 S (convex_measure_prop_lem_1548 hγ hm le_rfl) (convex_measure_prop_lem_1548 hγ' hm le_rfl) (convex_measure_prop_lem_1548 hγ hm zero_le)
      (convex_measure_prop_lem_1548 hγ' hm zero_le) h_step_hyp_48100 h_le_hyp_11718 hE w, convex_measure_eq_lem_6584 hγ hγ' hm, convex_measure_eq_lem_6584 hγ hγ' hm]
    have := convex_measure_eq_zero_lem_930 (p := p) γ γ'
    positivity
  · rw [convex_measure_eq_of_zmod_lem_204 S (convex_measure_prop_lem_1548 hγ hm le_rfl) (convex_measure_prop_lem_1548 hγ' hm le_rfl) (convex_measure_prop_lem_1548 hγ hm zero_le)
      (convex_measure_prop_lem_1548 hγ' hm zero_le) h_step_hyp_48100 h_le_hyp_11718 hE hwv, convex_measure_eq_lem_6584 hγ hγ' hm, convex_measure_eq_lem_6584 hγ hγ' hm]
    have := convex_measure_eq_zero_lem_930 (p := p) γ γ'
    positivity

end AnalyticZeroFree.Cone
