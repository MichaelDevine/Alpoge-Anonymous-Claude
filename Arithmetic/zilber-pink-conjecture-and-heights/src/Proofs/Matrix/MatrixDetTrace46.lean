import Proofs.Matrix.MatrixTraceSubmoduleEq5
import Proofs.Matrix.MatrixTraceSubmoduleEq3
import Proofs.Matrix.MatrixDetTraceEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : AuxNs196 g ℝ} {τ τ' : aux_sym_3628 g}

def aux_sym_10149 (ε : ℝ) (t : AuxNs196 g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def auxDef_7727 (t : AuxNs196 g ℝ) (τ : aux_sym_3628 g) : Prop := τ ∈ aux_sym_5808 g ∧ aux_sym_822 τ * t = t * aux_sym_822 τ

theorem aux_sym_5862 {A B : AuxNs196 g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : AuxNs196 g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := AuxNs1214.aux_lem_159 B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, eq_zero_of_trace_lem_3 h e, zero_mul, zero_mul])⟩

theorem aux_sym_159 (A : AuxNs196 g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem aux_lem_26956 {A : AuxNs196 g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := aux_sym_159 A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem aux_sym_10149.aux_sym_233 {ε : ℝ} (h : aux_sym_10149 ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem aux_sym_10149.aux_sym_251 {ε : ℝ} (h : aux_sym_10149 ε t) : aux_sym_2941 t := by
  have := h.aux_sym_233.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [aux_sym_2941, this, neg_add_cancel]

theorem aux_sym_94 {A : AuxNs196 g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (aux_sym_6975 g) * a ≤ ε) :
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

theorem aux_sym_5265 {A : AuxNs196 g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem aux_sym_10149.add {ε δ a : ℝ} (h : aux_sym_10149 (ε + δ) t) (h0 : 0 < ε) {u : AuxNs196 g ℝ} (hu : aux_sym_2941 u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (aux_sym_6975 g) * a ≤ δ) : aux_sym_10149 ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (aux_sym_94 (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (aux_sym_5265 ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem aux_sym_10149.conv {ε δ a b : ℝ} {u : AuxNs196 g ℝ} (h : aux_sym_10149 ε t) (h' : aux_sym_10149 δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    aux_sym_10149 (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem aux_sym_7539 {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : AuxNs382)
include h1

theorem of_card_lem_48 (h : τ ∈ aux_sym_5808 g) {a c : ℝ} (ha : ∀ i j, |aux_sym_822 τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (aux_sym_6975 g) * a ≤ c) : aux_sym_10149 c⁻¹ (aux_sym_822 τ) := by
  obtain ⟨aux_sym_7167, -, aux_sym_725, -⟩ := (h1 g).1 τ h
  have p := aux_lem_26956 aux_sym_725
  have s : (aux_sym_822 τ * J (Fin g) ℝ)ᵀ = aux_sym_822 τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : aux_sym_9137 τ * (aux_sym_822 τ * J (Fin g) ℝ) = -1 := by
    rw [aux_sym_9137]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * aux_sym_7167 * J (Fin g) ℝ
  have e' : aux_sym_822 τ * J (Fin g) ℝ * aux_sym_9137 τ = -1 := by rw [mul_assoc, aux_eq_lem_10300, aux_sym_7167]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (aux_sym_9137 τ - c⁻¹ • 1)).add
    ((aux_sym_94 s (fun i j => (aux_sym_5265 ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, aux_sym_725.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← aux_sym_9137]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem aux_eq_lem_13442 {ε : ℝ} (h : aux_sym_10149 ε t) (f : auxDef_7727 t τ) {A : AuxNs196 g ℝ} (hA : A * t = t * A) : aux_sym_822 τ * A = A * aux_sym_822 τ := by
  obtain ⟨aux_sym_7167, -, aux_sym_725, -⟩ := (h1 g).1 τ f.1
  have a := aux_sym_5862 h.aux_sym_233.posSemidef (aux_lem_26956 aux_sym_725) (aux_sym_822 τ * A - A * aux_sym_822 τ)
  have b := aux_sym_5862 aux_sym_725.posSemidef (aux_lem_26956 h.aux_sym_233) (aux_sym_822 τ * A - A * aux_sym_822 τ)
  refine sub_eq_zero.1 (a.2 h.aux_sym_233 (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, aux_sym_9137, ← trace_zero (aux_sym_6975 g) ℝ]
  generalize (aux_sym_822 τ * A - A * aux_sym_822 τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (aux_sym_7167 * A * t - t * A * aux_sym_7167 - hA - f.2 * A * aux_sym_822 τ -
    aux_sym_822 τ * hA * aux_sym_822 τ - aux_sym_822 τ * A * f.2) * J (Fin g) ℝ

theorem aux_eq_lem_5623 (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) (k : aux_sym_822 τ * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_822 τ) : τ' = τ := by
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (h1 g).1 τ h
  obtain ⟨aux_sym_725, -, aux_sym_5151, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((aux_sym_4350.add aux_sym_5151).isUnit.mul_left_cancel ?_)
  rw [aux_sym_9137, aux_sym_9137]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aux_sym_7167 - aux_sym_725 - k)

theorem aux_lem_12023 (ht : aux_sym_2941 t) (f : auxDef_7727 t τ) : 2 * |(aux_sym_822 τ * t).trace| ≤ Fintype.card (aux_sym_6975 g) - (t * t).trace := by
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : AuxNs196 g ℝ, aux_sym_2941 u → aux_sym_822 τ * u = u * aux_sym_822 τ → 2 * (aux_sym_822 τ * u).trace ≤ Fintype.card (aux_sym_6975 g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (aux_sym_5862 aux_sym_725.posSemidef (aux_lem_26956 aux_sym_725) (aux_sym_822 τ + u)).1
      rw [aux_sym_2941] at aux_sym_4350
      rw [show (aux_sym_822 τ + u)ᵀ * aux_sym_9137 τ * (aux_sym_822 τ + u) * -(aux_sym_822 τ * J (Fin g) ℝ) = J (Fin g) ℝ * (aux_sym_822 τ * u + aux_sym_822 τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [aux_sym_9137, transpose_add]
        linear_combination (norm := noncomm_ring) (aux_sym_4350 + hu) * aux_sym_822 τ * (aux_sym_822 τ + u) * aux_sym_822 τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (aux_sym_7167 - e - (aux_sym_822 τ + u) * (aux_sym_7167 * aux_sym_822 τ + e * aux_sym_822 τ + u * aux_sym_7167)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [aux_sym_2941, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (aux_sym_822 τ * t).trace <;> linarith

theorem aux_sym_10149.aux_sym_79 {ε : ℝ} (h : aux_sym_10149 ε t) (f : τ ∈ aux_sym_5808 g) : ε * (aux_sym_9137 τ).trace ≤ (-(t * aux_sym_822 τ)).trace := by
  have := (aux_sym_5862 (aux_sym_159 t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, aux_eq_lem_10300, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem aux_sym_10149.aux_sym_2926 {ε : ℝ} (h : aux_sym_10149 ε t) (f : auxDef_7727 t τ) :
    2 * (ε * (aux_sym_9137 τ).trace) ≤ Fintype.card (aux_sym_6975 g) - (t * t).trace := by
  have := h.aux_sym_79 h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [aux_lem_12023 h1 h.aux_sym_251 f, neg_abs_le (aux_sym_822 τ * t).trace]

theorem aux_sym_1588 (b : ℝ) : IsCompact {τ ∈ aux_sym_5808 g | (aux_sym_9137 τ).trace ≤ b} := by
  let K : Set (AuxNs196 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((aux_le_lem_7593 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ aux_sym_5808 g, aux_sym_9137 τ = Q := fun Q hQ =>
    (aux_lem_245 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [aux_sym_9137, h.2, ← mul_assoc, J_squared]⟩
  let y : AuxNs196 g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : AuxNs196 g ℝ × Matrix (Fin g) (Fin g) ℝ → aux_sym_3628 g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ aux_sym_5808 g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ aux_sym_5808 g, φ (aux_sym_9137 τ, y (aux_sym_9137 τ)) = τ := fun τ h => by
    simp only [φ, y, aux_eq_lem_10300, aux_sym_822, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → aux_sym_6975 g, Continuous fun Q : AuxNs196 g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [aux_eq_lem_10300, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : AuxNs196 g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : AuxNs196 g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine aux_sym_7539 c1 c2 ?_
    rw [aux_eq_lem_10300, aux_sym_822, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem aux_iff_lem_1209 (h : τ ∈ aux_sym_5808 g) : auxDef_7727 t τ ↔ aux_sym_9036 τ * t.map ofReal * aux_sym_1179 τ = 0 := by
  obtain ⟨-, aux_sym_4350, -, -, h_step_51152⟩ := (h1 g).1 τ h
  have a : (aux_sym_822 τ).map ofReal * aux_sym_1179 τ = I • aux_sym_1179 τ := (h_step_51152 _).2 rfl
  have mm : ∀ A B : AuxNs196 g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : aux_sym_9036 τ = (aux_sym_1179 τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [aux_sym_9036, aux_sym_1179, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : aux_sym_9036 τ * (aux_sym_822 τ).map ofReal = -I • aux_sym_9036 τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right aux_sym_4350, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : AuxNs196 g ℝ => aux_sym_9036 τ * A.map ofReal * aux_sym_1179 τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((aux_sym_822 τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * aux_sym_1179 τ), aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * aux_sym_1179 τ = aux_sym_1179 τ * (t.map ofReal * aux_sym_1179 τ).toRows₂ := by
      nth_rw 2 [aux_sym_1179]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((h_step_51152 _).1 (show _ * aux_sym_1179 τ = I • aux_sym_1179 τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem trace_le_lem_5 (aux_sym_10106 : aux_sym_10416) (h7 : aux_sym_5162) (h_step_21241 : AuxNs1054) {𝔫 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔫 τ)
    (hm : ∀ τ' ∈ aux_sym_179 𝔫 τ, (-(t * aux_sym_822 τ)).trace ≤ (-(t * aux_sym_822 τ')).trace) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔫)
    (ha : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0) : 0 ≤ (t * (aux_sym_822 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, aux_sym_6438⟩ := aux_sym_10106 g τ h.1
  obtain ⟨-, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := aux_sym_8407 Y ha (aux_lem_26271 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ aux_sym_8326 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp aux_sym_6438 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have aux_sym_10146 := ge_of_tendsto (((by fun_prop : Continuous fun A : AuxNs196 g ℝ =>
    (t * (aux_sym_822 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr aux_sym_6612
    have d1 := hm _ ((h_step_21241 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((aux_sym_5404 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (aux_sym_6691 _ hr).1
    rw [show auxDef_3694 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, auxDef_3694, auxDef_3694, aux_sym_6817, aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize aux_sym_822 (auxDef_12087 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = aux_sym_822 τ - r • (aux_sym_822 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) aux_sym_6612)
  rw [mul_add, trace_add] at aux_sym_10146
  linarith

theorem aux_mem_lem_2762 (h5 : aux_sym_3740) (aux_sym_10106 : aux_sym_10416) (h7 : aux_sym_5162) (h_step_21241 : AuxNs1054) (h_step_256 : aux_sym_10759) {𝔫 : Lie g} (h : aux_sym_5787 𝔫 τ) {ε : ℝ}
    (c : aux_sym_10149 ε t) (ht : t ∈ aux_sym_4713 𝔫) : ∃ τ₁ ∈ aux_sym_179 𝔫 τ, auxDef_7727 t τ₁ := by
  have K := aux_sym_1588 (g := g) h1 ((-(t * aux_sym_822 τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (aux_sym_9137 τ').trace ≤ (-(t * aux_sym_822 τ)).trace / ε)
  have hm : ∀ τ' ∈ aux_sym_5808 g, (-(t * aux_sym_822 τ')).trace ≤ (-(t * aux_sym_822 τ)).trace → (aux_sym_9137 τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.aux_sym_79 h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((aux_sym_4713 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (aux_sym_822 τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * aux_sym_822 τ)).trace)
    ((by fun_prop : Continuous fun A : AuxNs196 g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have aux_sym_1112 : ∀ τ' ∈ aux_sym_179 𝔫 τ, (-(t * aux_sym_822 τ₁)).trace ≤ (-(t * aux_sym_822 τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (h_step_256 g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at aux_sym_1112
  obtain ⟨aux_sym_7167, -⟩ := (h1 g).1 τ₁ n1.1
  have aux_sym_5420 : ∀ B, aux_sym_822 τ₁ * (aux_sym_822 τ₁ * B - B * aux_sym_822 τ₁) + (aux_sym_822 τ₁ * B - B * aux_sym_822 τ₁) * aux_sym_822 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) aux_sym_7167 * B - B * aux_sym_7167
  have aux_sym_5555 : ∀ Y ∈ aux_sym_4713 𝔫, aux_sym_822 τ₁ * Y + Y * aux_sym_822 τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : aux_sym_822 τ₁ * (aux_sym_822 τ₁ * Y - Y * aux_sym_822 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) aux_sym_7167 * (Y + Y) - aux_sym_822 τ₁ * ha
    have c1 := trace_le_lem_5 h1 aux_sym_10106 h7 h_step_21241 n1 aux_sym_1112 (aux_mem_lem_1057 n1 hY) (aux_sym_5420 Y)
    have c2 := trace_le_lem_5 h1 aux_sym_10106 h7 h_step_21241 n1 aux_sym_1112 (neg_mem (aux_mem_lem_1057 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, aux_sym_5420, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (aux_mem_lem_1057 n1 ht))
    fun Z aux_sym_5944 => by rw [trace_eq_lem_36, aux_sym_5555 _ (aux_mem_lem_1057 n1 aux_sym_5944) (aux_sym_5420 Z)])).symm⟩

end aux_sym_9078.aux_sym_7320.T
