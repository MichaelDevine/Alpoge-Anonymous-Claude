module
public import Proofs.Measure.MeasureIntegralZmodDefs3
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasureIntegralEq46
public import Proofs.Measure.MeasureMatrixZmodLe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5703
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime]

theorem of_nnreal_lem_3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) : AuxNs5949 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem aux_lem_17639 {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 i a) (h : i ≤ n) : AuxNs5949 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem log_eq_lem_102 : (measureEnnrealDef p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (measureEnnrealDef p)) Set.univ = (measureEnnrealDef p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [AuxNs6342.measure_log_eq_lem, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem log_le_of_nnreal_lem {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : integralPrimeNnrealDef p f g ≤ F * G * Real.log p := by
  have := AuxStruct177.aux_lem_2555 (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := measureEnnrealDef p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [log_eq_lem_102, Real.norm_eq_abs] at h
  unfold integralPrimeNnrealDef
  exact (le_abs_self _).trans h

theorem log_finset_le_of_nnreal_lem {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ aux_decl_165 p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ aux_decl_165 p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f m)) (aux_sym_9833.aux_sym_23 p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ aux_decl_165 p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (aux_sym_9833.aux_sym_23 p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => log_le_of_nnreal_lem (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem eq_of_nnreal_lem_431 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c • f)) g = c * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) g := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, hμ, mul_assoc]

theorem eq_of_nnreal_lem_433 (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    aux_decl_156 p n (c • a + c • b) C = c * aux_decl_156 p n (fun i μ => a i μ + b i μ) C := by
  unfold aux_decl_156
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, eq_of_nnreal_lem_431]

theorem of_measurable_nnreal_lem_22 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (h_step_28942 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + g)) (aux_sym_9833.aux_sym_23 p h) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p h) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p h) := by
  have := AuxStruct177.aux_lem_2555 (p := p)
  obtain ⟨h_step_14586, h_step_4549⟩ := h_step_28942
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (aux_sym_9833.aux_sym_23 p u μ : ℝ) * aux_sym_9833.aux_sym_23 p h μ) (measureEnnrealDef p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator measurable_lem_43).coe_nnreal_real).mul
      ((hh.indicator measurable_lem_43).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * h_step_14586)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (h_step_4549 μ))) (by positivity) (by positivity)
  unfold integralPrimeNnrealDef
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, hμ, add_mul]

theorem eq_of_nnreal_lem_249 {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, f μ * g μ = f' μ * g μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f') (aux_sym_9833.aux_sym_23 p g) := by
  unfold integralPrimeNnrealDef; congr 1; funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [aux_sym_9833.aux_sym_23, hμ]

theorem integral_eq_of_nnreal_lem_8 (hw : auxDef_5356) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ aux_decl_165 p, g μ ≤ f μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ => f μ - g μ)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) = ∫ μ in aux_decl_165 p, ((f μ : ℝ) - g μ) * μ ∂measureEnnrealDef p := by
  unfold integralPrimeNnrealDef
  rw [← integral_indicator measurable_lem_43]
  congr 1; funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · have h1 := (aux_lt_lem_227 hw hμ).1
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, nnrealDef_3, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [aux_sym_9833.aux_sym_23, hμ]

theorem of_zmod_lem_117 {n : ℕ} {E₁ E₂ L L' : aux_sym_1797 → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hF : AuxNs6901 E₁ E₂ v L L') : AuxNs2909 (aux_sym_352 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact AuxNs2796.aux_lem_12961 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem aux_lem_2441 {n : ℕ} {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) : AuxNs2909 L := h.aux_decl_90

theorem aux_lem_25148 {n : ℕ} {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) : AuxNs2909 L' := h.snd

theorem aux_eq_lem_7671 {W : zmodPrimeDef_17 p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (aux_sym_7932 p) → W.M.F} {ξ : aux_sym_3096 p W.M}
    (h : ∀ v ∈ N, z (aux_sym_138 (K := aux_sym_7932 p) p v) = z' (aux_sym_138 (K := aux_sym_7932 p) p v)) :
    AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) z ξ = AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) z' ξ := by
  unfold AuxNs4528.AuxNs6552
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h v aux_sym_6589]]

end aux_sym_9833.AuxNs5703
