import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetComplex4
import Proofs.Measure.MeasureMatrixDetEq4
import Proofs.Matrix.MatrixDetTraceEq4
import Proofs.Convex.ConvexMeasureMvpoly2
import Proofs.Measure.MeasureMvpolyMatrixEq3
import Proofs.Measure.MeasureMatrixComplexLe5

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

namespace aux_sym_5167.AuxNs5459

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs5
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs11
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.ConvexMeasureNs
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMvpolyNs23
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs53

private def auxDef_2097 {N R : ℕ} (n : ℕ) (H : AuxStruct22 N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : AuxStruct22 N → ℝ) (y : AuxStruct22 N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : AuxStruct22 R, m * aux_sym_1914 x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixComplexSumDef_7 (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 (fun i l => MvPolynomial.eval y (σ i l)) c * matrixComplexDef_23 y)

private theorem eq_of_matrix_complex_lem_226 {N R : ℕ} (s : Fin R → AuxStruct22 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixComplexSumDef_7 s (c₁ + c₂) = matrixComplexSumDef_7 s c₁ + matrixComplexSumDef_7 s c₂ := by
  simp only [matrixComplexSumDef_7, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem eq_of_matrix_complex_lem_222 {N R : ℕ} (s : Fin R → AuxStruct22 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixComplexSumDef_7 s (t • c) = t • matrixComplexSumDef_7 s c := by
  simp only [matrixComplexSumDef_7, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem eq_of_matrix_complex_lem_231 {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : AuxStruct22 R) :
    aux_sym_1413 (Sᴴ * S) w = aux_sym_1914 (S *ᵥ w) := by
  unfold aux_sym_1413 aux_sym_1914
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem of_matrix_complex_lem_40 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem eq_of_matrix_complex_lem_205 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : AuxStruct22 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_eq_of_matrix_complex_lem_2 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → AuxStruct22 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixComplexSumDef_7 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixComplexSumDef_7 s c₁).trace.re + b * (A * matrixComplexSumDef_7 s c₂).trace.re := by
  rw [eq_of_matrix_complex_lem_226, eq_of_matrix_complex_lem_222, eq_of_matrix_complex_lem_222, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem aux_lem_17927 : AuxNs2236 := by
  intro h_step_28269 h_step_41740 aux_sym_9179 N n C δ φ hsup
  obtain ⟨h_step_20265, ⟨R, e, σ, hhom, h_step_26873⟩, aux_sym_2202⟩ := h_step_41740 N n C.toCone
  obtain ⟨⟨H, h_step_3871, hH⟩, ⟨aux_sym_3389, aux_sym_989⟩, -, -⟩ := aux_sym_9179 N n C δ φ hsup.1
  set S : Set (AuxStruct22 N) := {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} with h_step_38171
  set s : AuxStruct22 N → Fin R → AuxStruct22 N := fun y i l => MvPolynomial.eval y (σ i l) with h_step_2211
  have h_step_53661 : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y (s y i) := fun y hy i =>
    (h_step_26873 y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_26561 : ∀ y ∈ C.aux_sym_8060, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine eq_zero_of_matrix_complex_lem_17 ((hH y hy).1) fun V a => ?_
    have := ((aux_sym_989 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ auxDef_2097 n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, h_step_49358⟩, hΦ₁, h_step_29188⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_step_20366⟩, hΦ₂, h_step_55465⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (aux_sym_2202 y hy).2.1
    have h_step_7101 : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) :=
      fun i => (aux_sym_2202 y hy).2.2.1 _ hV _ (h_step_53661 y hy i)
    obtain ⟨U, M, aux_sym_8203⟩ := matrix_complex_eq_of_submodule_lem_2 hy1 h_step_7101
    refine ⟨(of_matrix_complex_lem_40 hh₁ a).add (of_matrix_complex_lem_40 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [eq_of_matrix_complex_lem_205]
      nlinarith [mul_le_mul_of_nonneg_left (h_step_49358 x) ha, mul_le_mul_of_nonneg_left (h_step_20366 x) hb]
    · show (Matrix.of (H y) * matrixComplexSumDef_7 (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_eq_of_matrix_complex_lem_2]
      have h1 : a * (Matrix.of (H y) * matrixComplexSumDef_7 (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixComplexSumDef_7 (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : AuxStruct22 R,
          m * aux_sym_1914 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_step_33369⟩
        exact (of_matrix_complex_lem_93 hc hm h_step_33369).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_step_5595 : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 (s y) c * matrixComplexDef_23 y) =
            (Mᴴ * cᵀ * M).det.re * aux_decl_156 (N := N) (fun a l => U l a) := fun c hc => by
        rw [aux_sym_8203 c, det_eq_of_matrix_complex_lem_6 h_step_28269 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_step_49358⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_step_20366⟩
      have h_step_22972 := h_step_5595 c₁ hP₁ ▸ h_step_29188
      have h_step_23537 := h_step_5595 c₂ hP₂ ▸ h_step_55465
      have h_step_45134 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < aux_decl_156 (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_step_45134 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_sum_lt_of_matrix_lem (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_step_22972
          · simpa using (div_lt_iff₀ hg).2 h_step_23537)
      have h_step_50056 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 (s y) (a • c₁ + b • c₂) * matrixComplexDef_23 y)
      rw [h_step_5595 _ h_step_50056, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, auxDef_2097 n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → auxDef_2097 n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, h_step_33369⟩, hΦ, hΓ⟩
    have aux_sym_9897 : Continuous fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ => matrixComplexSumDef_7 (s p.1) p.2 :=
      matrix_complex_lem_38.comp (aux_sym_9897.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.aux_sym_8060 := fun p hp => hp.1
    have h_step_9457 : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (h_step_3871 y hy) continuous_fst.continuousWithinAt hT
    have h_step_46657 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_step_43393 : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * matrixComplexSumDef_7 (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixComplexSumDef_7 (s p.1) p.2))
        h_step_46657.continuousAt (h_step_9457.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.aux_sym_8060 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have h_step_5971 : Continuous fun p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ =>
        matrixDetComplexDef_35 n (matrixComplexDef_23 p.1 * matrixComplexSumDef_7 (s p.1) p.2 * matrixComplexDef_23 p.1) :=
      continuous_lem_123.comp
        (((continuous_lem_139.comp continuous_fst).matrix_mul hF).matrix_mul (continuous_lem_139.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * matrixComplexSumDef_7 (s p.1) p.2).trace.re < n :=
      h_step_43393.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : AuxStruct22 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < matrixDetComplexDef_35 n (matrixComplexDef_23 p.1 * matrixComplexSumDef_7 (s p.1) p.2 * matrixComplexDef_23 p.1) :=
      hφw.eventually_lt h_step_5971.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (eventually_nhds_le_of_matrix_lem hm h_step_33369)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have aux_sym_8036 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ auxDef_2097 n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, h_step_35034, h_step_50895⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (h_step_26873 y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : AuxStruct22 N, ξ ⬝ᵥ y = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ V j) = aux_sym_1413 (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [eq_of_matrix_complex_lem_231]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h_step_42939 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have h_step_6692 := trace_sum_eq_of_matrix_lem_3 hy1 (hH y hy).1 (h_step_26561 y hy) h_step_42939 hξ
    have h_step_44099 := eq_of_matrix_complex_lem_25 h_step_28269 hy1 h_step_42939 hξ
    simp only [(hH y hy).2] at h_step_35034
    rw [h_step_6692] at h_step_35034
    rw [hy1, one_pow, mul_one, h_step_44099] at h_step_50895
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_step_43193 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * matrixComplexSumDef_7 (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixComplexSumDef_7 (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (matrix_complex_lem_38.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_step_35034)
    have h_step_38124 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 (s y) (S'ᴴ * S' + t • 1) * matrixComplexDef_23 y) := by
      have : Continuous fun t : ℝ => matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 (s y) (S'ᴴ * S' + t • 1) *
          matrixComplexDef_23 y) :=
        continuous_lem_123.comp ((continuous_const.matrix_mul
          (matrix_complex_lem_38.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_step_50895)
    have aux_sym_398 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_step_43193.and h_step_38124)
    obtain ⟨t, ⟨h_step_46081, h_step_42561⟩, ht⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_step_42939.add (of_matrix_complex_lem_40 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, h_step_46081, h_step_42561⟩
    have := eq_of_matrix_complex_lem_231 S' x
    unfold aux_sym_1413 at this
    have hx : 0 ≤ aux_sym_1914 (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = aux_sym_1914 x := by
      simp only [aux_sym_1914, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_step_7752 : ∀ y ∈ S, ∀ c, auxDef_2097 n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      auxDef_2097 n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨h_step_33369, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, eval_eq_lem_43 (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have h_step_35348 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine eq_of_matrix_complex_lem_293 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((aux_sym_989 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, norm_eq_of_matrix_complex_lem_2, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_step_33369, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixComplexSumDef_7 (s (a • y)) c).trace.re < n
      rw [h_step_35348, hsa, eq_of_matrix_complex_lem_68 _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < matrixDetComplexDef_35 n (matrixComplexDef_23 (a • y) * matrixComplexSumDef_7 (s (a • y)) c * matrixComplexDef_23 (a • y))
      rw [hφa, hsa, eq_of_matrix_complex_lem_68 _ _ hae, eq_of_complex_norm_lem_23 _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := mvpoly_matrix_mem_of_convex_lem h_step_20265 (fun y hy => hy.2) _ hconv hopen aux_sym_8036 h_step_7752
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_step_42939, ⟨m, hm, h_step_33369⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨h_step_53661 y hy, fun V hV => (h_step_26873 y hy V).1 hV, of_matrix_complex_lem_93 h_step_42939 hm h_step_33369, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := trace_sum_eq_of_matrix_lem_3 hy1 (hH y hy).1 (h_step_26561 y hy) h_step_42939 hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [eq_of_matrix_complex_lem_25 h_step_28269 hy1 h_step_42939 hξ]
    exact hΓ.le

end aux_sym_5167.AuxNs5459
