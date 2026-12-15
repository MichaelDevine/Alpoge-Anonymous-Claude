module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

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

theorem convex_measure_le_lem_700 (hW : IsConvexMeasureIffPred8) {μ : ℝ} (h : μ ∈ matrix_linear_eq_lem_80 p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem convex_measure_le_lem_3486 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
  unfold artinGaloisDef_1432
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (convex_measure_le_lem_700 hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(convex_measure_le_lem_700 hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurable_prime_le_lem_8 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (artinGaloisDef_1432 U) :=
  measurable_real_toNNReal.indicator hU

private theorem convex_measure_prop_of_measurable_lem_50 {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold IsPrimeZmodLtPred4; funext μ; simp [show ¬ m < j by omega]

theorem convex_measure_prop_of_measurable_lem_68 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : ConvexMeasureNs1910 n (IsConvexMeasureLtPred24 U m ε) ∧ ConvexMeasureNs1910 n (IsZmodLtPred2 U m ε) := by
  have hg := measurable_prime_le_lem_8 hU
  have hb := convex_measure_le_lem_3486 hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold IsConvexMeasureLtPred24; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold IsConvexMeasureLtPred24; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold IsConvexMeasureLtPred24; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
                        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold IsConvexMeasureLtPred24; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold IsZmodLtPred2; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold IsZmodLtPred2; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold IsZmodLtPred2; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
              exact mul_le_of_le_one_left zero_le hε
    · unfold IsZmodLtPred2; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem convex_measure_eq_zero_lem_654 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ = γ := by
  funext μ
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem convex_measure_eq_zero_lem_790 {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : artinGaloisDef_1432 U μ = 0 := by
  unfold artinGaloisDef_1432
  exact Set.indicator_of_notMem h _

theorem convex_measure_eq_zero_lem_254 (γ : ℝ → ℝ≥0) (c : ℝ≥0) : primeIntegralPrimeDef p (c • γ) (c • γ) = (c : ℝ) ^ 2 * primeIntegralPrimeDef p γ γ := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sum_eq_zero_lem_276 : primeIntegralPrimeDef p 0 0 = 0 := by
  unfold primeIntegralPrimeDef
  simp

theorem sum_mem_lem_2202 {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem convex_measure_lt_lem_400 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsConvexMeasureLtPred24 U m ε i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsConvexMeasureLtPred24 U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have core_arithmetic_eq_lem_15176 : ∀ μ ∉ matrix_linear_eq_lem_80 p, IsConvexMeasureLtPred24 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold IsConvexMeasureLtPred24; split_ifs <;> simp [convex_measure_eq_zero_lem_790 this]
  rw [convex_measure_eq_zero_lem_654 core_arithmetic_eq_lem_15176]
  unfold IsConvexMeasureLtPred24
  split_ifs
  · ring
  · rw [convex_measure_eq_zero_lem_254]
  · rw [sum_eq_zero_lem_276]; ring

theorem convex_measure_lt_lem_18 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsZmodLtPred2 U m ε i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsZmodLtPred2 U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have core_arithmetic_eq_lem_15176 : ∀ μ ∉ matrix_linear_eq_lem_80 p, IsZmodLtPred2 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold IsZmodLtPred2; split_ifs <;> simp [convex_measure_eq_zero_lem_790 this]
  rw [convex_measure_eq_zero_lem_654 core_arithmetic_eq_lem_15176]
  unfold IsZmodLtPred2
  split_ifs
  · ring
  · rw [convex_measure_eq_zero_lem_254]
  · rw [sum_eq_zero_lem_276]; ring

theorem convex_measure_le_lem_1430 (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : IsZmodLtPred2 U m ε i μ ≤ IsConvexMeasureLtPred24 U m ε i μ := by
  unfold IsZmodLtPred2 IsConvexMeasureLtPred24
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_eq_of_measurable_zmod_lem_6 (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (k • zmodDef_164 S n (IsConvexMeasureLtPred24 U m ε) (IsZmodLtPred2 U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
  have prop_fld_734 : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := convex_measure_prop_of_measurable_lem_68 hW hU hUI hm ε prop_fld_734
  have hle : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsZmodLtPred2 U m ε i μ ≤ IsConvexMeasureLtPred24 U m ε i μ := fun i μ _ => convex_measure_le_lem_1430 hε i μ
  rw [convex_measure_eq_lem_6884, mul_pow, ← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_580 S hb hb he he hle hle hE s]
  unfold matrixMatrixDef_4
  simp_rw [convex_measure_lt_lem_400 hUI, convex_measure_lt_lem_18 hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mem_lem_2202 hm, sum_mem_lem_2202 hm]
  ring

theorem convex_measure_eq_zero_of_zmod_lem_42 (N : Finset (OnePoint (ZMod p))) : zmodZmodDef_106 N (fun _ => 0) = 0 :=
  le_antisymm ((sum_le_lem_710 N _).trans (by simp)) zero_le

theorem card_sum_lt_lem_4 (hW : IsConvexMeasureIffPred8) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (1 / 2) * (∑ _v ∈ N, ((IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ : ℝ) + (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (zmodZmodDef_270 N ((fun _ => IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) - fun _ => IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (artinGaloisDef_1432 U μ : ℝ) ^ 2 := by
  have hμ1 := (convex_measure_le_lem_700 hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold zmodZmodDef_270 IsPrimeZmodLtPred4
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : artinGaloisDef_1432 U μ = μ.toNNReal := by unfold artinGaloisDef_1432; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, convex_measure_eq_zero_of_zmod_lem_42, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (card_lt_lem_54 (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [zmodZmodDef_264] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [convex_measure_eq_zero_of_zmod_lem_42]
  · have hg : artinGaloisDef_1432 U μ = 0 := convex_measure_eq_zero_lem_790 hU
    split_ifs <;> simp [hg, convex_measure_eq_zero_of_zmod_lem_42]

private theorem measurable_card_zmod_le_lem (hW : IsConvexMeasureIffPred8) : MeasurableSet (matrix_linear_eq_lem_80 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem card_le_of_measurable_lem_4 (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hb : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := convex_measure_prop_of_measurable_lem_50 hm (measurable_prime_le_lem_8 hU) (convex_measure_le_lem_3486 hW hUI)
  have he : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) := convex_measure_prop_of_measurable_lem_50 hm.le (measurable_prime_le_lem_8 hU) (convex_measure_le_lem_3486 hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ := by
    intro _ i μ _
    unfold IsPrimeZmodLtPred4
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := sum_integral_le_of_zmod_lem S (N := N) (a := fun _ => IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (c := fun _ => IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : towerBound => ()) (ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => convex_measure_eq_zero_lem_972 g) s
  have h_step_hyp_47430 := measurable_card_zmod_le_lem (p := p) hW
  have hint : ∀ i, ∫ μ in matrix_linear_eq_lem_80 p, ((1 / 2) * (∑ _v ∈ N, ((IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ : ℝ) + (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (zmodZmodDef_270 N ((fun _ => IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) - fun _ => IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) i μ : ℝ) ^ 2) ∂zmodDef_38 p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    intro i
    rw [setIntegral_congr_fun h_step_hyp_47430 fun μ hμ => card_sum_lt_lem_4 hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold primeIntegralPrimeDef
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [convex_measure_eq_zero_lem_790 fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) s) ^ 2
      = norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [convex_measure_eq_lem_2852]
    _ ≤ _ := key
    _ = _ := by
      simp only [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, sum_mem_lem_2202 hm]
      unfold norm_integral_eq_of_measurable_lem
      simp

end AnalyticZeroFree.Cone
