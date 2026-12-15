import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix
import Proofs.ConvexMeasure.ConvexMeasureNs284CoreArithmeticNePart2
import Proofs.MatrixLinear.MatrixLinearNs452MatrixEq824
import Proofs.ConvexMeasure.ConvexMeasureNs800NcardAbsLt
import Proofs.MatrixLinear.MatrixLinearPairingNsPairingMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2668NormLe1054

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

namespace Arithmetic2.Hyperbolic

open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs284
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs452
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs800
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearPairingNs
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs2668

private def IsMvpolyPolyPropPred52 {N R : ℕ} (n : ℕ) (H : Space2 N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : Space2 N → ℝ) (y : Space2 N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space2 R, m * matrixNormSumDef x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixSumMatrixDef_8 (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 (fun i l => MvPolynomial.eval y (σ i l)) c * matrixDef_116 y)

private theorem convex_measure_eq_of_matrix_lem_118 {N R : ℕ} (s : Fin R → Space2 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixSumMatrixDef_8 s (c₁ + c₂) = matrixSumMatrixDef_8 s c₁ + matrixSumMatrixDef_8 s c₂ := by
  simp only [matrixSumMatrixDef_8, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem convex_measure_eq_of_matrix_lem_116 {N R : ℕ} (s : Fin R → Space2 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixSumMatrixDef_8 s (t • c) = t • matrixSumMatrixDef_8 s c := by
  simp only [matrixSumMatrixDef_8, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem matrix_linear_eq_of_matrix_lem_1074 {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space2 R) :
    convexMeasureDef_116 (Sᴴ * S) w = matrixNormSumDef (S *ᵥ w) := by
  unfold convexMeasureDef_116 matrixNormSumDef
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem convex_measure_prop_of_matrix_lem_12 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem convex_measure_eq_of_matrix_lem_104 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space2 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem convex_measure_eq_of_matrix_lem_124 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space2 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixSumMatrixDef_8 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixSumMatrixDef_8 s c₁).trace.re + b * (A * matrixSumMatrixDef_8 s c₂).trace.re := by
  rw [convex_measure_eq_of_matrix_lem_118, convex_measure_eq_of_matrix_lem_116, convex_measure_eq_of_matrix_lem_116, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem convex_measure_eq_lem_4044 : MatrixLinearNs882 := by
  intro h_eq_hyp_4872 h_step_hyp_47220 formHeight N n C δ φ hsup
  obtain ⟨h_step_hyp_22892, ⟨R, e, σ, hhom, h_mem_hyp_2074⟩, matrix_linear_exists_lem_288⟩ := h_step_hyp_47220 N n C.toCone
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩, -, -⟩ := formHeight N n C δ φ hsup.1
  set S : Set (Space2 N) := {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} with h_step_hyp_43226
  set s : Space2 N → Fin R → Space2 N := fun y i l => MvPolynomial.eval y (σ i l) with h_step_hyp_2560
  have h_mem_hyp_4168 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y (s y i) := fun y hy i =>
    (h_mem_hyp_2074 y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_matrix_mem_hyp_2 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine matrix_linear_eq_zero_of_matrix_lem_56 ((hH y hy).1) fun V a => ?_
    have := ((polynomial_rings_eq_lem_496 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ IsMvpolyPolyPropPred52 n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, h_step_hyp_55738⟩, hΦ₁, h_le_hyp_8134⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_step_hyp_22990⟩, hΦ₂, h_step_hyp_62650⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (matrix_linear_exists_lem_288 y hy).2.1
    have h_card_supp_le_hyp : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space2 N)) :=
      fun i => (matrix_linear_exists_lem_288 y hy).2.2.1 _ hV _ (h_mem_hyp_4168 y hy i)
    obtain ⟨U, M, val_fld_5000⟩ := matrix_eq_of_submodule_lem_12 hy1 h_card_supp_le_hyp
    refine ⟨(convex_measure_prop_of_matrix_lem_12 hh₁ a).add (convex_measure_prop_of_matrix_lem_12 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [convex_measure_eq_of_matrix_lem_104]
      nlinarith [mul_le_mul_of_nonneg_left (h_step_hyp_55738 x) ha, mul_le_mul_of_nonneg_left (h_step_hyp_22990 x) hb]
    · show (Matrix.of (H y) * matrixSumMatrixDef_8 (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [convex_measure_eq_of_matrix_lem_124]
      have h1 : a * (Matrix.of (H y) * matrixSumMatrixDef_8 (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixSumMatrixDef_8 (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space2 R,
          m * matrixNormSumDef x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_finrank_eq_hyp_24⟩
        exact (matrix_linear_prop_of_matrix_lem_212 hc hm h_finrank_eq_hyp_24).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_step_hyp_6396 : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 (s y) c * matrixDef_116 y) =
            (Mᴴ * cᵀ * M).det.re * matrixMatrixDef_4 (N := N) (fun a l => U l a) := fun c hc => by
        rw [val_fld_5000 c, det_eq_of_matrix_lem_84 h_eq_hyp_4872 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_step_hyp_55738⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_step_hyp_22990⟩
      have h_eq_hyp_4070 := h_step_hyp_6396 c₁ hP₁ ▸ h_le_hyp_8134
      have h_eq_hyp_4158 := h_step_hyp_6396 c₂ hP₂ ▸ h_step_hyp_62650
      have h_le_hyp_12580 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < matrixMatrixDef_4 (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_12580 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_sum_lt_of_matrix_lem (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_eq_hyp_4070
          · simpa using (div_lt_iff₀ hg).2 h_eq_hyp_4158)
      have h_eq_hyp_8766 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 (s y) (a • c₁ + b • c₂) * matrixDef_116 y)
      rw [h_step_hyp_6396 _ h_eq_hyp_8766, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, IsMvpolyPolyPropPred52 n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → IsMvpolyPolyPropPred52 n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, h_finrank_eq_hyp_24⟩, hΦ, hΓ⟩
    have mvpoly_poly_supp_mem_lem_114 : Continuous fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ => matrixSumMatrixDef_8 (s p.1) p.2 :=
      matrix_eq_of_cont_lem_8.comp (mvpoly_poly_supp_mem_lem_114.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space2 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.matrix_linear_nonempty_lem_12 := fun p hp => hp.1
    have h_step_hyp_10776 : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (h_ne_zero_hyp_124 y hy) continuous_fst.continuousWithinAt hT
    have h_step_hyp_52700 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_cont_hyp_218 : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * matrixSumMatrixDef_8 (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixSumMatrixDef_8 (s p.1) p.2))
        h_step_hyp_52700.continuousAt (h_step_hyp_10776.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.matrix_linear_nonempty_lem_12 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have h_cont_hyp_36 : Continuous fun p : Space2 N × Matrix (Fin R) (Fin R) ℂ =>
        detSumMatrixDef n (matrixDef_116 p.1 * matrixSumMatrixDef_8 (s p.1) p.2 * matrixDef_116 p.1) :=
      cont_matrix_det_eq_lem_2.comp
        (((cont_eq_lem_228.comp continuous_fst).matrix_mul hF).matrix_mul (cont_eq_lem_228.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : Space2 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * matrixSumMatrixDef_8 (s p.1) p.2).trace.re < n :=
      h_cont_hyp_218.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space2 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < detSumMatrixDef n (matrixDef_116 p.1 * matrixSumMatrixDef_8 (s p.1) p.2 * matrixDef_116 p.1) :=
      hφw.eventually_lt h_cont_hyp_36.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (matrix_linear_le_of_matrix_lem_46 hm h_finrank_eq_hyp_24)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have coeff_ne_zero_of_val_lem : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ IsMvpolyPolyPropPred52 n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, h_step_hyp_39682, h_step_hyp_57504⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (h_mem_hyp_2074 y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : Space2 N, ξ ⬝ᵥ y = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ V j) = convexMeasureDef_116 (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [matrix_linear_eq_of_matrix_lem_1074]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h_matrix_eq_hyp_24 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have h_step_hyp_7622 := sum_eq_of_matrix_lem_152 hy1 (hH y hy).1 (h_matrix_mem_hyp_2 y hy) h_matrix_eq_hyp_24 hξ
    have h_le_hyp_12266 := convex_measure_eq_of_matrix_lem_26 h_eq_hyp_4872 hy1 h_matrix_eq_hyp_24 hξ
    simp only [(hH y hy).2] at h_step_hyp_39682
    rw [h_step_hyp_7622] at h_step_hyp_39682
    rw [hy1, one_pow, mul_one, h_le_hyp_12266] at h_step_hyp_57504
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_eventually_hyp_172 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * matrixSumMatrixDef_8 (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixSumMatrixDef_8 (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (matrix_eq_of_cont_lem_8.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_step_hyp_39682)
    have h_eventually_hyp_158 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 (s y) (S'ᴴ * S' + t • 1) * matrixDef_116 y) := by
      have : Continuous fun t : ℝ => detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 (s y) (S'ᴴ * S' + t • 1) *
          matrixDef_116 y) :=
        cont_matrix_det_eq_lem_2.comp ((continuous_const.matrix_mul
          (matrix_eq_of_cont_lem_8.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_step_hyp_57504)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_eventually_hyp_172.and h_eventually_hyp_158)
    obtain ⟨t, ⟨h_step_hyp_52032, h_step_hyp_48110⟩, ht⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_matrix_eq_hyp_24.add (convex_measure_prop_of_matrix_lem_12 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, h_step_hyp_52032, h_step_hyp_48110⟩
    have := matrix_linear_eq_of_matrix_lem_1074 S' x
    unfold convexMeasureDef_116 at this
    have hx : 0 ≤ matrixNormSumDef (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = matrixNormSumDef x := by
      simp only [matrixNormSumDef, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_mem_hyp_634 : ∀ y ∈ S, ∀ c, IsMvpolyPolyPropPred52 n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      IsMvpolyPolyPropPred52 n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨h_finrank_eq_hyp_24, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, mvpoly_poly_eq_lem_864 (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have h_analytic_hyp_18 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine matrix_linear_eq_of_matrix_lem_1432 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((polynomial_rings_eq_lem_496 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, norm_eq_of_matrix_lem_16, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_finrank_eq_hyp_24, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixSumMatrixDef_8 (s (a • y)) c).trace.re < n
      rw [h_analytic_hyp_18, hsa, matrix_linear_eq_of_matrix_norm_lem _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < detSumMatrixDef n (matrixDef_116 (a • y) * matrixSumMatrixDef_8 (s (a • y)) c * matrixDef_116 (a • y))
      rw [hφa, hsa, matrix_linear_eq_of_matrix_norm_lem _ _ hae, matrix_linear_eq_of_norm_lem_18 _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := mvpoly_poly_mem_of_compact_convex_lem h_step_hyp_22892 (fun y hy => hy.2) _ hconv hopen coeff_ne_zero_of_val_lem h_mem_hyp_634
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_matrix_eq_hyp_24, ⟨m, hm, h_finrank_eq_hyp_24⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨h_mem_hyp_4168 y hy, fun V hV => (h_mem_hyp_2074 y hy V).1 hV, matrix_linear_prop_of_matrix_lem_212 h_matrix_eq_hyp_24 hm h_finrank_eq_hyp_24, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := sum_eq_of_matrix_lem_152 hy1 (hH y hy).1 (h_matrix_mem_hyp_2 y hy) h_matrix_eq_hyp_24 hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [convex_measure_eq_of_matrix_lem_26 h_eq_hyp_4872 hy1 h_matrix_eq_hyp_24 hξ]
    exact hΓ.le

end Arithmetic2.Hyperbolic
