import Proofs.MatrixLinear.TSurjEq
import Proofs.MatrixLinear.TMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372PolynomialRingsNe

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : AbelianHeightsNs14 g ℝ} {τ τ' : ArtinGaloisNs1088 g}

def ArtinGaloisNs2926 (ε : ℝ) (t : AbelianHeightsNs14 g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def IsMatrixLinearEqZeroPred28 (t : AbelianHeightsNs14 g ℝ) (τ : ArtinGaloisNs1088 g) : Prop := τ ∈ absDef_314 g ∧ artinGaloisDef_132 τ * t = t * artinGaloisDef_132 τ

theorem submoduleDef_184 {A B : AbelianHeightsNs14 g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : AbelianHeightsNs14 g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := MatrixLinearNs440.polynomial_rings_ne_zero_lem_2 B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, matrix_linear_eq_zero_lem_1022 h e, zero_mul, zero_mul])⟩

theorem matrix_lt_lem (A : AbelianHeightsNs14 g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem matrix_linear_eq_lem_11386 {A : AbelianHeightsNs14 g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := matrix_lt_lem A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem ArtinGaloisNs2926.nat_deg_exists_lem_2 {ε : ℝ} (h : ArtinGaloisNs2926 ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem ArtinGaloisNs2926.coreArithmeticDef_62 {ε : ℝ} (h : ArtinGaloisNs2926 ε t) : PolynomialRingsNs660 t := by
  have := h.nat_deg_exists_lem_2.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [PolynomialRingsNs660, this, neg_add_cancel]

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {A : AbelianHeightsNs14 g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (artinGaloisDef_1040 g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem combinatorics_graph_le_lem_1412 {A : AbelianHeightsNs14 g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem ArtinGaloisNs2926.add {ε δ a : ℝ} (h : ArtinGaloisNs2926 (ε + δ) t) (h0 : 0 < ε) {u : AbelianHeightsNs14 g ℝ} (hu : PolynomialRingsNs660 u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (artinGaloisDef_1040 g) * a ≤ δ) : ArtinGaloisNs2926 ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (matrix_linear_prop_of_mvpoly_poly_lem_2 (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (combinatorics_graph_le_lem_1412 ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem ArtinGaloisNs2926.conv {ε δ a b : ℝ} {u : AbelianHeightsNs14 g ℝ} (h : ArtinGaloisNs2926 ε t) (h' : ArtinGaloisNs2926 δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    ArtinGaloisNs2926 (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem matrix_eq_lem_2070 {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : coefficientNorm)
include h1

theorem matrix_linear_prop_of_card_abs_lem_2 (h : τ ∈ absDef_314 g) {a c : ℝ} (ha : ∀ i j, |artinGaloisDef_132 τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (artinGaloisDef_1040 g) * a ≤ c) : ArtinGaloisNs2926 c⁻¹ (artinGaloisDef_132 τ) := by
  obtain ⟨mvpolyPolyDef_950, -, prop_fld_68, -⟩ := (h1 g).1 τ h
  have p := matrix_linear_eq_lem_11386 prop_fld_68
  have s : (artinGaloisDef_132 τ * J (Fin g) ℝ)ᵀ = artinGaloisDef_132 τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : matrixMatrixDef_250 τ * (artinGaloisDef_132 τ * J (Fin g) ℝ) = -1 := by
    rw [matrixMatrixDef_250]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * mvpolyPolyDef_950 * J (Fin g) ℝ
  have e' : artinGaloisDef_132 τ * J (Fin g) ℝ * matrixMatrixDef_250 τ = -1 := by rw [mul_assoc, matrix_linear_eq_lem_8776, mvpolyPolyDef_950]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (matrixMatrixDef_250 τ - c⁻¹ • 1)).add
    ((matrix_linear_prop_of_mvpoly_poly_lem_2 s (fun i j => (combinatorics_graph_le_lem_1412 ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, prop_fld_68.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← matrixMatrixDef_250]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem matrix_linear_eq_lem_11396 {ε : ℝ} (h : ArtinGaloisNs2926 ε t) (f : IsMatrixLinearEqZeroPred28 t τ) {A : AbelianHeightsNs14 g ℝ} (hA : A * t = t * A) : artinGaloisDef_132 τ * A = A * artinGaloisDef_132 τ := by
  obtain ⟨mvpolyPolyDef_950, -, prop_fld_68, -⟩ := (h1 g).1 τ f.1
  have a := submoduleDef_184 h.nat_deg_exists_lem_2.posSemidef (matrix_linear_eq_lem_11386 prop_fld_68) (artinGaloisDef_132 τ * A - A * artinGaloisDef_132 τ)
  have b := submoduleDef_184 prop_fld_68.posSemidef (matrix_linear_eq_lem_11386 h.nat_deg_exists_lem_2) (artinGaloisDef_132 τ * A - A * artinGaloisDef_132 τ)
  refine sub_eq_zero.1 (a.2 h.nat_deg_exists_lem_2 (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, matrixMatrixDef_250, ← trace_zero (artinGaloisDef_1040 g) ℝ]
  generalize (artinGaloisDef_132 τ * A - A * artinGaloisDef_132 τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (mvpolyPolyDef_950 * A * t - t * A * mvpolyPolyDef_950 - hA - f.2 * A * artinGaloisDef_132 τ -
    artinGaloisDef_132 τ * hA * artinGaloisDef_132 τ - artinGaloisDef_132 τ * A * f.2) * J (Fin g) ℝ

theorem matrix_linear_eq_lem_4754 (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) (k : artinGaloisDef_132 τ * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * artinGaloisDef_132 τ) : τ' = τ := by
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (h1 g).1 τ h
  obtain ⟨prop_fld_68, -, prop_fld_1064, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((core_arithmetic_eq_lem_9840.add prop_fld_1064).isUnit.mul_left_cancel ?_)
  rw [matrixMatrixDef_250, matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (mvpolyPolyDef_950 - prop_fld_68 - k)

theorem artin_galois_le_lem_1308 (ht : PolynomialRingsNs660 t) (f : IsMatrixLinearEqZeroPred28 t τ) : 2 * |(artinGaloisDef_132 τ * t).trace| ≤ Fintype.card (artinGaloisDef_1040 g) - (t * t).trace := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : AbelianHeightsNs14 g ℝ, PolynomialRingsNs660 u → artinGaloisDef_132 τ * u = u * artinGaloisDef_132 τ → 2 * (artinGaloisDef_132 τ * u).trace ≤ Fintype.card (artinGaloisDef_1040 g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (submoduleDef_184 prop_fld_68.posSemidef (matrix_linear_eq_lem_11386 prop_fld_68) (artinGaloisDef_132 τ + u)).1
      rw [PolynomialRingsNs660] at core_arithmetic_eq_lem_9840
      rw [show (artinGaloisDef_132 τ + u)ᵀ * matrixMatrixDef_250 τ * (artinGaloisDef_132 τ + u) * -(artinGaloisDef_132 τ * J (Fin g) ℝ) = J (Fin g) ℝ * (artinGaloisDef_132 τ * u + artinGaloisDef_132 τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [matrixMatrixDef_250, transpose_add]
        linear_combination (norm := noncomm_ring) (core_arithmetic_eq_lem_9840 + hu) * artinGaloisDef_132 τ * (artinGaloisDef_132 τ + u) * artinGaloisDef_132 τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (mvpolyPolyDef_950 - e - (artinGaloisDef_132 τ + u) * (mvpolyPolyDef_950 * artinGaloisDef_132 τ + e * artinGaloisDef_132 τ + u * mvpolyPolyDef_950)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [PolynomialRingsNs660, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (artinGaloisDef_132 τ * t).trace <;> linarith

theorem ArtinGaloisNs2926.mvpoly_poly_eq_lem_4 {ε : ℝ} (h : ArtinGaloisNs2926 ε t) (f : τ ∈ absDef_314 g) : ε * (matrixMatrixDef_250 τ).trace ≤ (-(t * artinGaloisDef_132 τ)).trace := by
  have := (submoduleDef_184 (matrix_lt_lem t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, matrix_linear_eq_lem_8776, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem ArtinGaloisNs2926.IsMvpolyPolyCardExistsPred10 {ε : ℝ} (h : ArtinGaloisNs2926 ε t) (f : IsMatrixLinearEqZeroPred28 t τ) :
    2 * (ε * (matrixMatrixDef_250 τ).trace) ≤ Fintype.card (artinGaloisDef_1040 g) - (t * t).trace := by
  have := h.mvpoly_poly_eq_lem_4 h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [artin_galois_le_lem_1308 h1 h.coreArithmeticDef_62 f, neg_abs_le (artinGaloisDef_132 τ * t).trace]

theorem matrix_linear_exists_lem_198 (b : ℝ) : IsCompact {τ ∈ absDef_314 g | (matrixMatrixDef_250 τ).trace ≤ b} := by
  let K : Set (AbelianHeightsNs14 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((abs_le_lem_1718 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ absDef_314 g, matrixMatrixDef_250 τ = Q := fun Q hQ =>
    (surj_eq_lem (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [matrixMatrixDef_250, h.2, ← mul_assoc, J_squared]⟩
  let y : AbelianHeightsNs14 g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : AbelianHeightsNs14 g ℝ × Matrix (Fin g) (Fin g) ℝ → ArtinGaloisNs1088 g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ absDef_314 g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ absDef_314 g, φ (matrixMatrixDef_250 τ, y (matrixMatrixDef_250 τ)) = τ := fun τ h => by
    simp only [φ, y, matrix_linear_eq_lem_8776, artinGaloisDef_132, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → artinGaloisDef_1040 g, Continuous fun Q : AbelianHeightsNs14 g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [matrix_linear_eq_lem_8776, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : AbelianHeightsNs14 g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : AbelianHeightsNs14 g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine matrix_eq_lem_2070 c1 c2 ?_
    rw [matrix_linear_eq_lem_8776, artinGaloisDef_132, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem matrix_linear_iff_lem_730 (h : τ ∈ absDef_314 g) : IsMatrixLinearEqZeroPred28 t τ ↔ matrixDef_792 τ * t.map ofReal * matrixDef_106 τ = 0 := by
  obtain ⟨-, core_arithmetic_eq_lem_9840, -, -, h_eq_hyp_8928⟩ := (h1 g).1 τ h
  have a : (artinGaloisDef_132 τ).map ofReal * matrixDef_106 τ = I • matrixDef_106 τ := (h_eq_hyp_8928 _).2 rfl
  have mm : ∀ A B : AbelianHeightsNs14 g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : matrixDef_792 τ = (matrixDef_106 τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [matrixDef_792, matrixDef_106, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : matrixDef_792 τ * (artinGaloisDef_132 τ).map ofReal = -I • matrixDef_792 τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right core_arithmetic_eq_lem_9840, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : AbelianHeightsNs14 g ℝ => matrixDef_792 τ * A.map ofReal * matrixDef_106 τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((artinGaloisDef_132 τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * matrixDef_106 τ), matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * matrixDef_106 τ = matrixDef_106 τ * (t.map ofReal * matrixDef_106 τ).toRows₂ := by
      nth_rw 2 [matrixDef_106]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((h_eq_hyp_8928 _).1 (show _ * matrixDef_106 τ = I • matrixDef_106 τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem matrix_linear_le_lem_922 (core_arithmetic_eq_lem_23628 : PolynomialRingsNs2206) (h7 : CoreArithmeticNs1968) (h_dvd_hyp_98 : MatrixLinearNs368) {𝔫 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔫 τ)
    (hm : ∀ τ' ∈ submoduleAbsDef 𝔫 τ, (-(t * artinGaloisDef_132 τ)).trace ≤ (-(t * artinGaloisDef_132 τ')).trace) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔫)
    (ha : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0) : 0 ≤ (t * (artinGaloisDef_132 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, polynomial_rings_le_lem_1128⟩ := core_arithmetic_eq_lem_23628 g τ h.1
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := mvpoly_poly_eq_lem_1986 Y ha (matrix_linear_eq_lem_11096 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ matrix_linear_eq_lem_10600 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp polynomial_rings_le_lem_1128 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have matrix_linear_eq_lem_12938 := ge_of_tendsto (((by fun_prop : Continuous fun A : AbelianHeightsNs14 g ℝ =>
    (t * (artinGaloisDef_132 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr abelianHeightsDef_526
    have d1 := hm _ ((h_dvd_hyp_98 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((polynomial_rings_eq_lem_3516 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (polynomial_rings_eq_lem_4406 _ hr).1
    rw [show matrixLinearDef_416 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, matrixLinearDef_416, matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2, IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize artinGaloisDef_132 (matrixLinearDef_1386 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = artinGaloisDef_132 τ - r • (artinGaloisDef_132 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) abelianHeightsDef_526)
  rw [mul_add, trace_add] at matrix_linear_eq_lem_12938
  linarith

theorem matrix_linear_exists_lem_1502 (h5 : MatrixLinearNs992) (core_arithmetic_eq_lem_23628 : PolynomialRingsNs2206) (h7 : CoreArithmeticNs1968) (h_dvd_hyp_98 : MatrixLinearNs368) (h_eq_hyp_32 : MatrixLinearNs2856) {𝔫 : Lie g} (h : ArtinGaloisNs1668 𝔫 τ) {ε : ℝ}
    (c : ArtinGaloisNs2926 ε t) (ht : t ∈ matrixLinearDef_666 𝔫) : ∃ τ₁ ∈ submoduleAbsDef 𝔫 τ, IsMatrixLinearEqZeroPred28 t τ₁ := by
  have K := matrix_linear_exists_lem_198 (g := g) h1 ((-(t * artinGaloisDef_132 τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (matrixMatrixDef_250 τ').trace ≤ (-(t * artinGaloisDef_132 τ)).trace / ε)
  have hm : ∀ τ' ∈ absDef_314 g, (-(t * artinGaloisDef_132 τ')).trace ≤ (-(t * artinGaloisDef_132 τ)).trace → (matrixMatrixDef_250 τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.mvpoly_poly_eq_lem_4 h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((matrixLinearDef_666 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (artinGaloisDef_132 τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * artinGaloisDef_132 τ)).trace)
    ((by fun_prop : Continuous fun A : AbelianHeightsNs14 g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have log_sum_prod_exists_lem : ∀ τ' ∈ submoduleAbsDef 𝔫 τ, (-(t * artinGaloisDef_132 τ₁)).trace ≤ (-(t * artinGaloisDef_132 τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (h_eq_hyp_32 g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at log_sum_prod_exists_lem
  obtain ⟨mvpolyPolyDef_950, -⟩ := (h1 g).1 τ₁ n1.1
  have matrix_linear_eq_lem_6810 : ∀ B, artinGaloisDef_132 τ₁ * (artinGaloisDef_132 τ₁ * B - B * artinGaloisDef_132 τ₁) + (artinGaloisDef_132 τ₁ * B - B * artinGaloisDef_132 τ₁) * artinGaloisDef_132 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * B - B * mvpolyPolyDef_950
  have linear_recurrence_eq_lem_500 : ∀ Y ∈ matrixLinearDef_666 𝔫, artinGaloisDef_132 τ₁ * Y + Y * artinGaloisDef_132 τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : artinGaloisDef_132 τ₁ * (artinGaloisDef_132 τ₁ * Y - Y * artinGaloisDef_132 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * (Y + Y) - artinGaloisDef_132 τ₁ * ha
    have c1 := matrix_linear_le_lem_922 h1 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 n1 log_sum_prod_exists_lem (matrix_linear_mem_lem_1070 n1 hY) (matrix_linear_eq_lem_6810 Y)
    have c2 := matrix_linear_le_lem_922 h1 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 n1 log_sum_prod_exists_lem (neg_mem (matrix_linear_mem_lem_1070 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, matrix_linear_eq_lem_6810, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (matrix_linear_mem_lem_1070 n1 ht))
    fun Z IsConvexMeasureExistsPred82 => by rw [matrix_linear_eq_lem_5754, linear_recurrence_eq_lem_500 _ (matrix_linear_mem_lem_1070 n1 IsConvexMeasureExistsPred82) (matrix_linear_eq_lem_6810 Z)])).symm⟩

end MatrixLinearNs2372.MatrixLinearNs1854.T
