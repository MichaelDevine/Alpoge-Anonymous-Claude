module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasurableMeasureIntegrableLe43
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureIntegrableIntegral64

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

theorem aux_eq_lem_12052 : integralDef = 3 := by
  unfold integralDef
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [integral_eq_lem_57]
  norm_num [Nat.doubleFactorial]

theorem aux_le_lem_3058 : (3 + 4 * √integralDef) * Real.pi ≤ 2000 := by
  rw [aux_eq_lem_12052]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_eq_zero_lem_311 : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.aux_eq_zero_lem_1733 (AuxNs3.triv A) (ι := Unit); rwa [d.aux_eq_lem_12969] at this

theorem aux_eq_zero_lem_1012 : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.aux_eq_zero_lem_23 (AuxNs3.triv A) (ι := Unit); rwa [d.aux_eq_lem_12969] at this

theorem le_of_nnreal_lem_70 (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.aux_decl_82 δ θ h).aux_decl_133 a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem aux_le_lem_1435 {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem of_nnreal_lem_267 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.AuxNs1526 (((A.F x).aux_decl_82 δ θ h).aux_decl_133 a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [le_of_nnreal_lem_70]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [le_of_nnreal_lem_70]
    split_ifs
    · exact aux_lem_27599 (aux_mem_lem_1565 A)
    · exact aux_lem_27599 ⟨x, _, hx, rfl⟩
    · exact aux_lem_27599 (aux_mem_lem_1256 A)

theorem norm_le_of_nnreal_lem_2 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).aux_decl_82 δ θ h).aux_decl_133 a).step b) ≤
      (3 + 4 * √integralDef) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √integralDef) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [le_of_nnreal_lem_70]
  split_ifs
  · rw [aux_eq_zero_lem_311]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toAuxStruct53.aux_eq_lem_13720 hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]; exact dist_nonneg
    have := aux_le_lem_7547 hσ h (aux_le_lem_1435 θ b h)
    linarith
  · rw [aux_eq_zero_lem_1012]; linarith

theorem aux_lem_20511 {C : ℝ} (hC : (3 + 4 * √integralDef) * Real.pi ≤ C) : d.nnrealDef_99 C := by
  intro x δ θ h a hx
  have hfin := of_nnreal_lem_267 (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrable_lem_83 hfin
  have hb := (integrable_lem_6 hs).const_mul (3 + 4 * √integralDef)
  have hK : 0 ≤ 3 + 4 * √integralDef := by positivity
  have key : d.D (((A.F x).aux_decl_82 δ θ h).aux_decl_133 a) ≤ (3 + 4 * √integralDef) * ((x.norm + δ) * Real.pi) := by
    rw [AuxNs273.D, ← integral_neg, ← integral_eq_lem_12 hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => norm_le_of_nnreal_lem_2 d hx θ h a b
  rw [(A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]
  have : (3 + 4 * √integralDef) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end aux_sym_9833.AuxNs263
