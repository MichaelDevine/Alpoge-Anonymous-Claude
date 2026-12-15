module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426TensorRestrictsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1426RepCoreArithmeticNs42Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

def matrix_linear_eq_lem_192 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem convex_measure_le_lem_2776 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : ConvexMeasureNs1540 n (matrix_linear_eq_lem_192 p t) :=
  ConvexMeasureNs1540.measurable_le_lem (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold matrix_linear_eq_lem_192; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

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
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = convex_measure_eq_lem_828 P₀ P₀ := fun t h =>
    convex_measure_eq_lem_6846 (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (convex_measure_eq_lem_828 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, matrix_eq_zero_lem_168, hW⟩ := matrix_eq_lem_1502 (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.matrix_linear_eq_zero_lem_1342 s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (convex_measure_le_lem_1754 _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : ConvexMeasureNs1540 G.measure fun _ => (1 : ℝ) := ConvexMeasureNs1540.const zero_le_one
  have hI : ∀ t, ConvexMeasureNs1540 G.measure ((Iic t).indicator 1) := fun t => hA.convex_measure_prop_of_measurable_lem_4 measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := tensor_liouville_eq_lem_122 (J.sum_eq_lem_4 (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (tensor_liouville_eq_lem_122 (matrix_eq_zero_lem_168 (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (matrix_linear_eq_lem_192 p t)) (R.Q t) := fun t => by
    have hs := J.convex_measure_prop_lem_1684 hA ((hI t).smul ((p : ℝ≥0) - 1)) (convex_measure_le_lem_2776 (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [matrix_linear_eq_lem_192, hx, hc])
    exact convex_measure_eq_lem_32 (convex_measure_prop_lem_126 hs h1P (tensor_liouville_eq_lem_122 (J.convex_measure_eq_lem_2526 _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (convex_measure_eq_lem_2526 (matrix_eq_zero_lem_168 t) _)) (tensor_liouville_eq_lem_746 _)) (R.sum t trivial)
  have h_step_hyp_24146 : ∀ {A B C : ConvexMeasureNs34 a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, convex_measure_prop_lem_126 h (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _) e⟩
  have h_step_hyp_60174 : ∀ {A B C : ConvexMeasureNs34 a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, convex_measure_prop_lem_126 h e (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           injDef_56 := hP.congr hM (tensor_liouville_eq_lem_148 h1P)
           lower := fun t ht => h_step_hyp_24146 (by simpa only [min_eq_left ht] using R.lower t trivial)
             (tensor_liouville_eq_lem_148 (hQ t))
           upper := fun t ht => h_step_hyp_60174 (R.upper t trivial ht) (tensor_liouville_eq_lem_148 (hQ t)) }⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
