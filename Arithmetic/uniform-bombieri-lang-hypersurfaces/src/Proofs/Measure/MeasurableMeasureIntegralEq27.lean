import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4437

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

lemma aux_lem_28390 (v a : AuxNs5459.AuxStruct22 n) :
    aux_sym_352 v a = ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin n)), WithLp.toLp 2 v⟫_ℂ := by
  simp [aux_sym_352, PiLp.inner_apply]

lemma aux_eq_lem_16508 (v : AuxNs5459.AuxStruct22 n) :
    AuxNs5459.aux_sym_1914 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rfl

lemma complex_euclidean_eq_lem_3 (r : ℝ) (t : AuxNs5459.AuxStruct22 n) (w : EuclideanSpace ℂ (Fin n)) :
    aux_sym_352 (r • w.ofLp) t = ⟪r • (WithLp.toLp 2 t : EuclideanSpace ℂ (Fin n)), w⟫_ℂ := by
  have : (WithLp.toLp 2 (r • w.ofLp) : EuclideanSpace ℂ (Fin n)) = r • w := rfl
  rw [aux_lem_28390, this, ← Complex.coe_smul r, ← Complex.coe_smul r, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

lemma complex_euclidean_eq_lem_2 (r s : ℝ) (hrs : r * s = 1) (t v : AuxNs5459.AuxStruct22 n) :
    ⟪r • (WithLp.toLp 2 t : EuclideanSpace ℂ (Fin n)), s • WithLp.toLp 2 v⟫_ℂ = aux_sym_352 v t := by
  rw [aux_lem_28390, ← Complex.coe_smul r, ← Complex.coe_smul s, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hrs,
    Complex.ofReal_one, one_mul]

lemma complex_euclidean_eq_lem (r : ℝ) (v : AuxNs5459.AuxStruct22 n) (w : EuclideanSpace ℂ (Fin n)) :
    aux_sym_352 v (r • w.ofLp) = ⟪w, r • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
  have : (WithLp.toLp 2 (r • w.ofLp) : EuclideanSpace ℂ (Fin n)) = r • w := rfl
  rw [aux_lem_28390, this, ← Complex.coe_smul r, ← Complex.coe_smul r, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

lemma of_measurable_measure_lem_4 {Y F : Type} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Y → ℝ} {f : Y → F} {C : ℝ} (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => g x • f x) 2 μ :=
  hf.of_le_mul (hg.smul hf.aestronglyMeasurable) (by
    filter_upwards [hb] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma norm_eq_lem_9 {Y E : Type} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : Y → E) x‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  have h2 := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x => ‖(f : Y → E) x‖ ^ 2)
  push_cast at h2
  rw [h2] at h
  exact_mod_cast h

theorem aux_decl_21 : AuxNs4457 := by
  intro n Y _ μ ψ c T a hψ hc hT ha
  classical
  let g : Y → ℝ := fun x => Real.exp (ψ x / 2)
  let h : Y → ℝ := fun x => Real.exp (-ψ x / 2)
  have hgm : AEStronglyMeasurable g μ :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable hψ
  have h_step_47644 : AEStronglyMeasurable h μ :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).comp_aestronglyMeasurable hψ
  have hgb : ∀ᵐ x ∂μ, |g x| ≤ Real.exp (c / 2) := by
    filter_upwards [hc] with x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).2])
  have h_step_28942 : ∀ᵐ x ∂μ, |h x| ≤ Real.exp (c / 2) := by
    filter_upwards [hc] with x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).1])
  have aux_sym_5952 : ∀ {u : Y → AuxNs5459.AuxStruct22 n}, MemLp u 2 μ →
      MemLp (fun x => (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ := fun hu =>
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.comp_memLp' hu
  have hG : ∀ {u : Y → AuxNs5459.AuxStruct22 n}, MemLp u 2 μ →
      MemLp (fun x => g x • (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ :=
    fun hu => of_measurable_measure_lem_4 hgm hgb (aux_sym_5952 hu)
  have hH : ∀ {u : Y → AuxNs5459.AuxStruct22 n}, MemLp u 2 μ →
      MemLp (fun x => h x • (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ :=
    fun hu => of_measurable_measure_lem_4 h_step_47644 h_step_28942 (aux_sym_5952 hu)
  have hgh : ∀ x, g x * h x = 1 := fun x => by
    simp only [g, h, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  let T' : Set (Lp (EuclideanSpace ℂ (Fin n)) 2 μ) := {F | ∃ t ∈ T,
    (F : Y → EuclideanSpace ℂ (Fin n)) =ᵐ[μ] fun x => g x • WithLp.toLp 2 (t x)}
  let K : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 μ) := (Submodule.span ℂ T')ᗮ
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal ((hG ha).toLp _)
  have h_step_9341 : MemLp (fun x => ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp) 2 μ :=
    (EuclideanSpace.equiv (Fin n) ℂ).toContinuousLinearMap.comp_memLp' (Lp.memLp y)
  have hg2 : ∀ x, g x ^ 2 = Real.exp (ψ x) := fun x => by
    show Real.exp (ψ x / 2) ^ 2 = _
    rw [pow_two, ← Real.exp_add]
    ring_nf
  refine ⟨fun x => g x • ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp,
    of_measurable_measure_lem_4 hgm hgb h_step_9341, ?_, ?_, ?_⟩
  · intro t ht
    have hF : (hG (hT t ht)).toLp _ ∈ T' := ⟨t, ht, (hG (hT t ht)).coeFn_toLp⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hF) hy
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(hG (hT t ht)).coeFn_toLp] with x hx
    rw [hx]
    exact complex_euclidean_eq_lem_3 _ _ _
  · have hp : ‖(y : Lp (EuclideanSpace ℂ (Fin n)) 2 μ)‖ ^ 2 ≤ ‖(hG ha).toLp _‖ ^ 2 := by
      rw [hyz]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
        (Submodule.inner_right_of_mem_orthogonal hy hz)
      nlinarith [norm_nonneg z]
    rw [norm_eq_lem_9, norm_eq_lem_9] at hp
    convert hp using 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [aux_eq_lem_16508]
      have : (WithLp.toLp 2 (g x • ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp) :
          EuclideanSpace ℂ (Fin n)) = g x • (y : Y → EuclideanSpace ℂ (Fin n)) x := rfl
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have he : g x ^ 2 * Real.exp (-ψ x) = 1 := by
        rw [hg2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_right_comm, he, one_mul]
    · refine integral_congr_ae ?_
      filter_upwards [(hG ha).coeFn_toLp] with x hx
      rw [hx, aux_eq_lem_16508, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hg2]
      ring
  · intro v aux_sym_6589 h_step_37996
    have hV : (hH aux_sym_6589).toLp _ ∈ K := by
      have hO := (Submodule.isOrtho_span (𝕜 := ℂ) (s := T')
        (t := {(hH aux_sym_6589).toLp _})).2 ?_
      · exact hO.symm (Submodule.subset_span rfl)
      intro F hF V hV'
      rw [Set.mem_singleton_iff] at hV'
      subst hV'
      obtain ⟨t, ht, h_step_14620⟩ := hF
      rw [MeasureTheory.L2.inner_def, ← h_step_37996 t ht]
      refine integral_congr_ae ?_
      filter_upwards [h_step_14620, (hH aux_sym_6589).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      exact complex_euclidean_eq_lem_2 _ _ (hgh x) _ _
    have h_step_18726 := Submodule.inner_left_of_mem_orthogonal hV hz
    have hA : ⟪(hG ha).toLp _, (hH aux_sym_6589).toLp _⟫_ℂ = ⟪y, (hH aux_sym_6589).toLp _⟫_ℂ := by
      rw [hyz, inner_add_left, h_step_18726, add_zero]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hA
    have e1 : ∫ x, aux_sym_352 (v x) (a x) ∂μ = ∫ x, ⟪((hG ha).toLp _ : Y → EuclideanSpace ℂ (Fin n)) x,
        ((hH aux_sym_6589).toLp _ : Y → EuclideanSpace ℂ (Fin n)) x⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hG ha).coeFn_toLp, (hH aux_sym_6589).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      exact (complex_euclidean_eq_lem_2 _ _ (hgh x) _ _).symm
    rw [e1, hA]
    refine integral_congr_ae ?_
    filter_upwards [(hH aux_sym_6589).coeFn_toLp] with x h2
    rw [h2, smul_smul]
    have he : Real.exp (-ψ x) * g x = h x := by
      simp only [g, h, ← Real.exp_add]; ring_nf
    rw [he]
    exact (complex_euclidean_eq_lem _ _ _).symm

end AuxNs4437

theorem AuxNs4437 : AuxNs4457 := by
  exact AuxNs4437.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
