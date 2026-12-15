module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426TensorRestricts
public import Proofs.ConvexMeasure.ConvexMeasureNs1426RepCoreArithmeticNs42

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

def matrix_linear_eq_lem_192 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem convex_measure_le_lem_2776 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : ConvexMeasureNs1540 n (matrix_linear_eq_lem_192 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .measurable_le_lem (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold matrix_linear_eq_lem_192
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : ConvexMeasureNs34 a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, ConvexMeasureNs1540 n φ → ConvexMeasureNs92 (J.I φ) X
  injDef_56 : (J.I fun _ => 1).ConvexMeasureNs1760
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (matrix_linear_eq_lem_192 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (matrix_linear_eq_lem_192 p t)) ((p * t).toNNReal • X)

theorem TensorRestricts.convex_measure_nonempty_lem_6 [IsAlgClosed K] (hM : M.mass_2 = 1) {X P₀ : ConvexMeasureNs34 a} {lo : ℝ} {D : Set ℝ}
    (R₀ : TensorRestricts X P₀ lo D) (hD : Dense D) (hP : P₀.ConvexMeasureNs1760) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.cont_eq_lem_310 hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => convex_measure_eq_lem_828 (R.E t) (R.E t), fun s t h => R.convex_measure_le_lem_2894 trivial trivial h, hR⟩
  have hG : ∀ t, G t = convex_measure_eq_lem_828 (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = convex_measure_eq_lem_828 P₀ P₀ := fun t h => convex_measure_eq_lem_6846 (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (convex_measure_eq_lem_828 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, matrix_eq_zero_lem_168, h_mem_hyp_1720⟩ := matrix_eq_lem_1502 (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.matrix_linear_eq_zero_lem_1342 s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (convex_measure_le_lem_1754 _)]
  have a₁ : ConvexMeasureNs1540 G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, ConvexMeasureNs1540 G.measure ((Iic t).indicator 1) := fun t => a₁.convex_measure_prop_of_measurable_lem_4 measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine tensor_liouville_eq_lem_122 (J.sum_eq_lem_4 (aI (p * lo)) a₁ ?_) (tensor_liouville_eq_lem_122 (matrix_eq_zero_lem_168 _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (matrix_linear_eq_lem_192 p t)) := fun t => by
    have h₂ := J.convex_measure_prop_lem_1684 a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (convex_measure_le_lem_2776 (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [matrix_linear_eq_lem_192, hx, NNReal.coe_sub hp])
    have h₃ := J.convex_measure_eq_lem_2526 ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact convex_measure_eq_lem_32 (R.sum t trivial) (convex_measure_prop_lem_126 h₂ h₁ (tensor_liouville_eq_lem_122 h₃ (convex_measure_eq_lem_2526 (matrix_eq_zero_lem_168 t) _)) (tensor_liouville_eq_lem_746 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => h_mem_hyp_1720 X (fun t => R.base t trivial) _ hφ
           injDef_56 := hP.congr hM (tensor_liouville_eq_lem_148 h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (tensor_liouville_eq_lem_746 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (tensor_liouville_eq_lem_746 _) }⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
