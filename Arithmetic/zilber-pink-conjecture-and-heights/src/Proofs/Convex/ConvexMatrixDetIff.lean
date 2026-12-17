import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4

set_option autoImplicit false
namespace aux_sym_9078

open Matrix Complex
open scoped ComplexOrder

section AuxNs4317

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem iff_of_matrix_lem_47 {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have h_step_33848 : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ h_step_33848] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have aux_sym_10652 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have h_step_49188 : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have aux_sym_5060 : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ h_step_33848, h_step_49188]
      conv_lhs => rw [← aux_sym_10652]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have h_step_44544 : (A.map ofReal).PosSemidef := by
      rw [aux_sym_5060]; exact posSemidef_conjTranspose_mul_self _
    rw [h_step_44544.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem of_matrix_continuous_lem {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have aux_sym_398 : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v aux_sym_6589 => ?_
    have aux_sym_10642 : v ≠ 0 := by
      rintro rfl
      simp at aux_sym_6589
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos aux_sym_10642)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine aux_sym_398.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v aux_sym_6589 => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr aux_sym_6589
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have aux_sym_8919 : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨aux_sym_8919, ?_⟩
  have aux_sym_6739 := (hH x).im_star_dotProduct_mulVec_self v
  simpa using aux_sym_6739.symm

omit [DecidableEq n] in
private theorem eq_of_matrix_complex_lem_86 (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem of_matrix_complex_lem_123 {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra aux_sym_8036
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr aux_sym_8036)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem of_matrix_lem_16 {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem eq_of_matrix_det_lem_63 {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end AuxNs4317

variable {g : ℕ}

private theorem aux_eq_lem_1978 (τ : aux_sym_3628 g) : τ - aux_sym_2528 τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [aux_sym_2528, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem aux_eq_lem_5951 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) : τᴴ = aux_sym_2528 τ := by
  ext i j
  simp [aux_sym_2528, conjTranspose_apply, hτ.apply i j]

private theorem aux_lem_17433 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) : (aux_sym_2528 τ).IsSymm := by
  ext i j
  simp [aux_sym_2528, hτ.apply i j]

private theorem aux_eq_lem_14921 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) : (aux_sym_2528 τ)ᴴ = τ := by
  ext i j
  simp [aux_sym_2528, conjTranspose_apply, hτ.apply i j]

private theorem aux_lem_5758 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem aux_eq_lem_1725 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) :
    (τ₀ - aux_sym_2528 τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have aux_sym_6395 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [aux_eq_lem_1978]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (eq_of_matrix_det_lem_63 aux_sym_6395).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem complex_lem_344 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) - ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) := by
  have aux_sym_6395 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := eq_of_matrix_det_lem_63 aux_sym_6395
  have h_step_42939 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    of_matrix_lem_16 (aux_lem_5758 h₀.1).inv
  have hleft : ∀ M : aux_sym_3628 g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [aux_eq_lem_1725 h₀]
  simp only [conjTranspose_add, conjTranspose_smul, h_step_42939, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem aux_lem_25663 {τ₀ τ : aux_sym_3628 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - aux_sym_2528 τ₀)ᴴ - (τ - aux_sym_2528 τ₀)) := by
  rw [conjTranspose_sub, aux_eq_lem_5951 hτ, aux_eq_lem_14921 h₀]
  have e : aux_sym_2528 τ - τ₀ - (τ - aux_sym_2528 τ₀) = -((τ - aux_sym_2528 τ) + (τ₀ - aux_sym_2528 τ₀)) := by abel
  rw [e, aux_eq_lem_1978, aux_eq_lem_1978, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem of_det_lem_23 {τ₀ τ : aux_sym_3628 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - aux_sym_2528 τ₀).det) :
    (I / 2) • ((τ - aux_sym_2528 τ₀)⁻¹ - ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ) -
        ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - aux_sym_2528 τ₀)⁻¹ =
      ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - aux_sym_2528 τ₀)⁻¹ := by
  have h_step_43379 : (τ - aux_sym_2528 τ₀) * (τ - aux_sym_2528 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ * (τ - aux_sym_2528 τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, h_step_43379, conjTranspose_one]
  have hsum : ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - aux_sym_2528 τ₀)⁻¹ +
      ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - aux_sym_2528 τ₀)⁻¹ =
      (I / 2) • ((τ - aux_sym_2528 τ₀)⁻¹ - ((τ - aux_sym_2528 τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, aux_lem_25663 h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, h_step_43379, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem aux_lem_27831 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : ((τ.map im).map ofReal).PosDef :=
  iff_of_matrix_lem_47.mpr hτ.2

private theorem det_lem_7 {τ₀ τ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (hτ : τ ∈ aux_sym_5808 g) :
    IsUnit (τ - aux_sym_2528 τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine of_matrix_complex_lem_123 ((aux_lem_27831 hτ).add (aux_lem_27831 h₀)) fun v aux_sym_6589 => ?_
  rw [aux_lem_25663 h₀.1 hτ.1, smul_mulVec, sub_mulVec, aux_sym_6589, sub_zero, dotProduct_smul,
    eq_of_matrix_complex_lem_86, aux_sym_6589, star_zero, zero_dotProduct, smul_zero]

private theorem det_lem_3 {τ₀ s : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (hs : s ∈ aux_sym_8326 τ₀) :
    IsUnit ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [complex_lem_344 h₀] at hP
  refine of_matrix_complex_lem_123 hP fun v aux_sym_6589 => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6589,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    eq_of_matrix_complex_lem_86, aux_sym_6589]
  simp

private theorem aux_eq_lem_12884 {τ₀ τ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (hτ : τ ∈ aux_sym_5808 g) :
    co τ₀ τ ∈ aux_sym_8326 τ₀ ∧ auxDef_12087 τ₀ (co τ₀ τ) = τ := by
  have hu := det_lem_7 h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (aux_lem_17433 h₀.1)).inv.sub (h₀.1.sub (aux_lem_17433 h₀.1)).inv
  have hz : (τ₀ - aux_sym_2528 τ₀)⁻¹ + co τ₀ τ = (τ - aux_sym_2528 τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [complex_lem_344 h₀, hz, of_det_lem_23 h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - aux_sym_2528 τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (aux_lem_27831 hτ)
  · rw [auxDef_12087, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem aux_eq_lem_6938 {τ₀ s : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (hs : s ∈ aux_sym_8326 τ₀) :
    auxDef_12087 τ₀ s ∈ aux_sym_5808 g ∧ co τ₀ (auxDef_12087 τ₀ s) = s := by
  have hz := det_lem_3 h₀ hs
  have hsub : auxDef_12087 τ₀ s - aux_sym_2528 τ₀ = ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ := by
    rw [auxDef_12087]
    abel
  have h_step_46609 : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (aux_lem_17433 h₀.1)).inv.add hs.1
  have h_step_7712 : (auxDef_12087 τ₀ s).IsSymm := (aux_lem_17433 h₀.1).add h_step_46609.inv
  have hu : IsUnit (auxDef_12087 τ₀ s - aux_sym_2528 τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := of_det_lem_23 h₀.1 h_step_7712 hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [complex_lem_344 h₀, key] at hM
  refine ⟨⟨h_step_7712, iff_of_matrix_lem_47.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem convex_lem_3 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) : Convex ℝ (aux_sym_8326 τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have aux_sym_8526 : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [aux_sym_8526]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (aux_lem_27831 h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem aux_eq_lem_2943 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) :
    ∃ O, IsOpen O ∧ aux_sym_8326 τ₀ = O ∩ {s | s.IsSymm} := by
  have h_step_42939 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    of_matrix_lem_16 (aux_lem_5758 h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, of_matrix_continuous_lem ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (aux_lem_27831 h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, h_step_42939]
    norm_num
  · ext s
    simp only [aux_sym_8326, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem continuous_lem_54 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) :
    ContinuousOn (co τ₀) (aux_sym_5808 g) := by
  intro τ hτ
  have aux_sym_6395 := det_lem_7 h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - aux_sym_2528 τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ aux_sym_6395.ne_zero
  have hsub : ContinuousAt (fun x : aux_sym_3628 g => x - aux_sym_2528 τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : aux_sym_3628 g => x - aux_sym_2528 τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem continuous_lem_51 {τ₀ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) :
    ContinuousOn (auxDef_12087 τ₀) (aux_sym_8326 τ₀) := by
  intro s hs
  have aux_sym_6395 := det_lem_3 h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ aux_sym_6395.ne_zero
  have aux_sym_1264 : ContinuousAt (fun x : aux_sym_3628 g => (τ₀ - aux_sym_2528 τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : aux_sym_3628 g => (τ₀ - aux_sym_2528 τ₀)⁻¹ + x) hinv aux_sym_1264)).continuousWithinAt

theorem aux_lem_3374 : aux_sym_10416 := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => aux_eq_lem_12884 h₀ hτ,
    fun s hs => ⟨(aux_eq_lem_6938 h₀ hs).1, (aux_eq_lem_6938 h₀ hs).2,
      (isUnit_iff_ne_zero.mp (det_lem_3 h₀ hs))⟩,
    sub_self _, convex_lem_3 h₀, aux_eq_lem_2943 h₀, continuous_lem_54 h₀, continuous_lem_51 h₀⟩

end aux_sym_9078
