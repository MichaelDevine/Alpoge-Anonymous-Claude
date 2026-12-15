import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC

set_option autoImplicit false
namespace MatrixLinearNs2372

open Matrix Complex
open scoped ComplexOrder

section ArtinGaloisNs1996

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem matrix_linear_iff_of_matrix_lem_66 {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have h_step_hyp_38330 : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ h_step_hyp_38330] at h1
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
    have val_fld_6544 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have h_sum_hyp_320 : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have mvpoly_poly_coeff_eq_lem_106 : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ h_step_hyp_38330, h_sum_hyp_320]
      conv_lhs => rw [← val_fld_6544]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have h_step_hyp_50324 : (A.map ofReal).PosSemidef := by
      rw [mvpoly_poly_coeff_eq_lem_106]; exact posSemidef_conjTranspose_mul_self _
    rw [h_step_hyp_50324.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem abs_prop_of_cont_matrix_lem {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v core_arithmetic_eq_lem_15176 => ?_
    have abs_sum_le_lem_246 : v ≠ 0 := by
      rintro rfl
      simp at core_arithmetic_eq_lem_15176
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos abs_sum_le_lem_246)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr core_arithmetic_eq_lem_15176
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have core_arithmetic_eq_of_has_deriv_lem_2 : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨core_arithmetic_eq_of_has_deriv_lem_2, ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem := (hH x).im_star_dotProduct_mulVec_self v
  simpa using core_arithmetic_eq_of_has_deriv_lem.symm

omit [DecidableEq n] in
private theorem matrix_linear_eq_of_matrix_lem_418 (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem matrix_linear_prop_of_matrix_lem_266 {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra coeff_ne_zero_of_val_lem
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem matrix_linear_prop_of_matrix_lem_8 {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem matrix_linear_eq_of_matrix_det_lem_116 {A : Matrix n n ℝ} (hA : IsUnit A.det) :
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

end ArtinGaloisNs1996

variable {g : ℕ}

private theorem matrix_eq_lem_364 (τ : ArtinGaloisNs1088 g) : τ - IsPolynomialRingsExistsPred102 τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [IsPolynomialRingsExistsPred102, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem matrix_linear_eq_lem_5014 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) : τᴴ = IsPolynomialRingsExistsPred102 τ := by
  ext i j
  simp [IsPolynomialRingsExistsPred102, conjTranspose_apply, hτ.apply i j]

private theorem matrix_linear_eq_lem_7440 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) : (IsPolynomialRingsExistsPred102 τ).IsSymm := by
  ext i j
  simp [IsPolynomialRingsExistsPred102, hτ.apply i j]

private theorem matrix_linear_eq_lem_12638 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) : (IsPolynomialRingsExistsPred102 τ)ᴴ = τ := by
  ext i j
  simp [IsPolynomialRingsExistsPred102, conjTranspose_apply, hτ.apply i j]

private theorem matrix_linear_mem_lem_450 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem matrix_linear_eq_lem_1420 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) :
    (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [matrix_eq_lem_364]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (matrix_linear_eq_of_matrix_det_lem_116 diff_det_eq_of_matrix_lem_6).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem matrix_linear_eq_lem_12304 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) - ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := matrix_linear_eq_of_matrix_det_lem_116 diff_det_eq_of_matrix_lem_6
  have h_matrix_eq_hyp_24 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    matrix_linear_prop_of_matrix_lem_8 (matrix_linear_mem_lem_450 h₀.1).inv
  have hleft : ∀ M : ArtinGaloisNs1088 g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [matrix_linear_eq_lem_1420 h₀]
  simp only [conjTranspose_add, conjTranspose_smul, h_matrix_eq_hyp_24, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem matrix_linear_eq_lem_10846 {τ₀ τ : ArtinGaloisNs1088 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - IsPolynomialRingsExistsPred102 τ₀)ᴴ - (τ - IsPolynomialRingsExistsPred102 τ₀)) := by
  rw [conjTranspose_sub, matrix_linear_eq_lem_5014 hτ, matrix_linear_eq_lem_12638 h₀]
  have e : IsPolynomialRingsExistsPred102 τ - τ₀ - (τ - IsPolynomialRingsExistsPred102 τ₀) = -((τ - IsPolynomialRingsExistsPred102 τ) + (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) := by abel
  rw [e, matrix_eq_lem_364, matrix_eq_lem_364, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem matrix_linear_eq_of_det_lem_84 {τ₀ τ : ArtinGaloisNs1088 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - IsPolynomialRingsExistsPred102 τ₀).det) :
    (I / 2) • ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ - ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ) -
        ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ =
      ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ := by
  have h_eq_hyp_7570 : (τ - IsPolynomialRingsExistsPred102 τ₀) * (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ * (τ - IsPolynomialRingsExistsPred102 τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, h_eq_hyp_7570, conjTranspose_one]
  have hsum : ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ +
      ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ =
      (I / 2) • ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ - ((τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, matrix_linear_eq_lem_10846 h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, h_eq_hyp_7570, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem det_mem_lem_30 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : ((τ.map im).map ofReal).PosDef :=
  matrix_linear_iff_of_matrix_lem_66.mpr hτ.2

private theorem det_prop_lem_2 {τ₀ τ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (hτ : τ ∈ absDef_314 g) :
    IsUnit (τ - IsPolynomialRingsExistsPred102 τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine matrix_linear_prop_of_matrix_lem_266 ((det_mem_lem_30 hτ).add (det_mem_lem_30 h₀)) fun v core_arithmetic_eq_lem_15176 => ?_
  rw [matrix_linear_eq_lem_10846 h₀.1 hτ.1, smul_mulVec, sub_mulVec, core_arithmetic_eq_lem_15176, sub_zero, dotProduct_smul,
    matrix_linear_eq_of_matrix_lem_418, core_arithmetic_eq_lem_15176, star_zero, zero_dotProduct, smul_zero]

private theorem det_prop_lem {τ₀ s : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (hs : s ∈ matrix_linear_eq_lem_10600 τ₀) :
    IsUnit ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [matrix_linear_eq_lem_12304 h₀] at hP
  refine matrix_linear_prop_of_matrix_lem_266 hP fun v core_arithmetic_eq_lem_15176 => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_15176,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    matrix_linear_eq_of_matrix_lem_418, core_arithmetic_eq_lem_15176]
  simp

private theorem matrix_linear_mem_lem_2178 {τ₀ τ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (hτ : τ ∈ absDef_314 g) :
    co τ₀ τ ∈ matrix_linear_eq_lem_10600 τ₀ ∧ matrixLinearDef_1386 τ₀ (co τ₀ τ) = τ := by
  have hu := det_prop_lem_2 h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (matrix_linear_eq_lem_7440 h₀.1)).inv.sub (h₀.1.sub (matrix_linear_eq_lem_7440 h₀.1)).inv
  have hz : (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + co τ₀ τ = (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [matrix_linear_eq_lem_12304 h₀, hz, matrix_linear_eq_of_det_lem_84 h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (det_mem_lem_30 hτ)
  · rw [matrixLinearDef_1386, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem matrix_linear_mem_lem_1158 {τ₀ s : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (hs : s ∈ matrix_linear_eq_lem_10600 τ₀) :
    matrixLinearDef_1386 τ₀ s ∈ absDef_314 g ∧ co τ₀ (matrixLinearDef_1386 τ₀ s) = s := by
  have hz := det_prop_lem h₀ hs
  have hsub : matrixLinearDef_1386 τ₀ s - IsPolynomialRingsExistsPred102 τ₀ = ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ := by
    rw [matrixLinearDef_1386]
    abel
  have h_eq_hyp_8124 : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (matrix_linear_eq_lem_7440 h₀.1)).inv.add hs.1
  have h_eq_hyp_1330 : (matrixLinearDef_1386 τ₀ s).IsSymm := (matrix_linear_eq_lem_7440 h₀.1).add h_eq_hyp_8124.inv
  have hu : IsUnit (matrixLinearDef_1386 τ₀ s - IsPolynomialRingsExistsPred102 τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := matrix_linear_eq_of_det_lem_84 h₀.1 h_eq_hyp_1330 hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [matrix_linear_eq_lem_12304 h₀, key] at hM
  refine ⟨⟨h_eq_hyp_1330, matrix_linear_iff_of_matrix_lem_66.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem convex_eq_lem_4 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) : Convex ℝ (matrix_linear_eq_lem_10600 τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have coreArithmeticDef_2274 : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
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
  rw [coreArithmeticDef_2274]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (det_mem_lem_30 h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem abs_exists_lem_94 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) :
    ∃ O, IsOpen O ∧ matrix_linear_eq_lem_10600 τ₀ = O ∩ {s | s.IsSymm} := by
  have h_matrix_eq_hyp_24 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    matrix_linear_prop_of_matrix_lem_8 (matrix_linear_mem_lem_450 h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, abs_prop_of_cont_matrix_lem ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (det_mem_lem_30 h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, h_matrix_eq_hyp_24]
    norm_num
  · ext s
    simp only [matrix_linear_eq_lem_10600, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem cont_prop_lem_26 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) :
    ContinuousOn (co τ₀) (absDef_314 g) := by
  intro τ hτ
  have diff_det_eq_of_matrix_lem_6 := det_prop_lem_2 h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - IsPolynomialRingsExistsPred102 τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ diff_det_eq_of_matrix_lem_6.ne_zero
  have hsub : ContinuousAt (fun x : ArtinGaloisNs1088 g => x - IsPolynomialRingsExistsPred102 τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : ArtinGaloisNs1088 g => x - IsPolynomialRingsExistsPred102 τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem cont_prop_lem_22 {τ₀ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) :
    ContinuousOn (matrixLinearDef_1386 τ₀) (matrix_linear_eq_lem_10600 τ₀) := by
  intro s hs
  have diff_det_eq_of_matrix_lem_6 := det_prop_lem h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ diff_det_eq_of_matrix_lem_6.ne_zero
  have matrix_linear_le_lem_250 : ContinuousAt (fun x : ArtinGaloisNs1088 g => (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : ArtinGaloisNs1088 g => (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + x) hinv matrix_linear_le_lem_250)).continuousWithinAt

theorem matrix_linear_eq_lem_1422 : PolynomialRingsNs2206 := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => matrix_linear_mem_lem_2178 h₀ hτ,
    fun s hs => ⟨(matrix_linear_mem_lem_1158 h₀ hs).1, (matrix_linear_mem_lem_1158 h₀ hs).2,
      (isUnit_iff_ne_zero.mp (det_prop_lem h₀ hs))⟩,
    sub_self _, convex_eq_lem_4 h₀, abs_exists_lem_94 h₀, cont_prop_lem_26 h₀, cont_prop_lem_22 h₀⟩

end MatrixLinearNs2372
