import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDetDefs4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_3340
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

def aux_sym_9982 (i j : Fin G) : aux_sym_6959 G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem aux_eq_lem_7784 (v : complexDef_360 G) (i j : Fin G) : sym v i j = v (aux_sym_9982 i j) := by
  unfold sym aux_sym_9982; rw [of_apply]; split_ifs <;> rfl
theorem aux_lem_5282 (v : complexDef_360 G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem aux_eq_lem_13595 {τ : aux_sym_3628 G} (h : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem aux_eq_lem_14727 (v w : complexDef_360 G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [aux_eq_lem_7784]

section aux_sym_2185
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def AuxNs242 (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := matrixDef_329 ℝ f {x} ∧ ∀ z, aux_sym_1133 ℝ f x z = f' z
theorem AuxNs242.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : AuxNs242 f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem AuxNs242.aux_sym_241 {f f' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem AuxNs242.add {f f' k k' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (h' : AuxNs242 k x k') :
    AuxNs242 (fun y => f y + k y) x fun z => f' z + k' z := AuxNs242.mk' fun i j =>
  ⟨(h.aux_sym_241 i j).1.add (h'.aux_sym_241 i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.aux_sym_241 i j).2, ← (h'.aux_sym_241 i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.aux_sym_241 i j).1.differentiableAt (h'.aux_sym_241 i j).1.differentiableAt)⟩
theorem AuxNs242.smul {f f' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (c : ℝ) : AuxNs242 (fun y => c • f y) x fun z => c • f' z :=
  AuxNs242.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.aux_sym_241 i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.aux_sym_241 i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.aux_sym_241 i j).1.differentiableAt c)⟩
theorem AuxNs242.aux_sym_191 {f f' : E → Matrix m n ℝ} (h : AuxNs242 f x f') : AuxNs242 (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem AuxNs242.aux_sym_60 {f f' k k' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (h' : AuxNs242 k x k') :
    AuxNs242 (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.aux_sym_191
theorem AuxNs242.aux_sym_79 {f f' : E → Matrix m n ℝ} (h : AuxNs242 f x f') : AuxNs242 (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  AuxNs242.mk' fun i j => h.aux_sym_241 j i
theorem AuxNs242.aux_sym_6674 {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (h' : AuxNs242 k x k') :
    AuxNs242 (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := AuxNs242.mk' fun i j => by
  rcases i with i | i
  exacts [h.aux_sym_241 i j, h'.aux_sym_241 i j]
theorem AuxNs242.mul (u1 : aux_sym_4540) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : AuxNs242 f x f') (h' : AuxNs242 k x k') :
    AuxNs242 (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem AuxNs242.aux_decl_130 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : AuxNs242 f x f')
    (h0 : (f x).det ≠ 0) : AuxNs242 (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(aux_sym_8753 ℝ E n f x z h.1 h0).1, h.2]⟩
end aux_sym_2185

theorem of_complex_lem_837 {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : complexDef_360 G) :
    AuxNs242 (fun y : complexDef_360 G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := AuxNs242.mk' fun i j => by
  have e : (fun y : complexDef_360 G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : aux_sym_6959 G => ℂ) (aux_sym_9982 (a i) (b j))) :=
    funext fun y => congrArg φ (aux_eq_lem_7784 y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem aux_eq_lem_4489 {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : complexDef_360 G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [aux_eq_lem_7784]
theorem aux_eq_lem_11193 (T : aux_sym_3628 (g + r)) :
    (aux_sym_9323 T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))ᵀ * (aux_sym_5578 T).map re +
        ((aux_sym_5578 T).map re)ᵀ * (-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))) ∧
    (aux_sym_9323 T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))ᵀ * (aux_sym_5578 T).map im +
        ((aux_sym_5578 T).map im)ᵀ * (-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))) := by
  unfold aux_sym_9323 aux_sym_4028
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, aux_sym_267, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem aux_sym_299 {X Y h_step_24135 X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : AuxNs4330 r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (h_step_24135 * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : h_step_24135ᵀ = h_step_24135) :
    fromRows (-B' - (-Y' * (h_step_24135 * B) + X * (-(h_step_24135 * X' * h_step_24135) * B + h_step_24135 * A'))) (-(-(h_step_24135 * X' * h_step_24135) * B + h_step_24135 * A')) =
      -(fromBlocks (X * h_step_24135) (-(Y + X * h_step_24135 * X)) h_step_24135 (-(h_step_24135 * X)) *
        fromRows (A' - (X' * (h_step_24135 * B) + X * (-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))) (-(-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(h_step_24135 * X' * h_step_24135) * B + h_step_24135 * A'))ᵀ * B + (-(h_step_24135 * B))ᵀ * A' +
        (A'ᵀ * -(h_step_24135 * B) + Bᵀ * -(-(h_step_24135 * X' * h_step_24135) * B + h_step_24135 * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))ᵀ * A + (-(h_step_24135 * B))ᵀ * A' +
        (A'ᵀ * -(h_step_24135 * B) + Aᵀ * -(-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))) - (2 : ℝ)⁻¹ • aux_sym_6869 (fromRows (A - X * (h_step_24135 * B)) (-(h_step_24135 * B)))
        (fromRows (A' - (X' * (h_step_24135 * B) + X * (-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))) (-(-(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(h_step_24135 * Y' * h_step_24135) * B + h_step_24135 * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [aux_sym_6869, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem aux_lem_3243 (y : complexDef_360 (g + r)) : (aux_sym_358 (sym y)).IsSymm := (aux_lem_5282 y).submatrix _
theorem complex_analytic_lem_19 (x : complexDef_360 (g + r)) : AnalyticAt ℂ (fun y => aux_sym_1184 (aux_sym_358 (sym y))) x := AnalyticAt.pi fun p => by
  simp only [aux_sym_1184, aux_sym_358, submatrix_apply, aux_eq_lem_7784]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 (g + r) => ℂ) _).analyticAt x

theorem aux_lem_13254 : auxDef_7363 := by
  intro u1 aux_sym_8753 g r x hx
  have hd : ((aux_sym_358 (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := of_complex_lem_837 (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := of_complex_lem_837 (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := of_complex_lem_837 (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := of_complex_lem_837 (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := of_complex_lem_837 (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := of_complex_lem_837 (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.aux_decl_130 u1 aux_sym_8753 hd).mul u1 hB
  have aux_sym_6589 : AuxNs242 (fun y => aux_sym_4028 (sym y)) x _ := (hA.aux_sym_60 (hX.mul u1 hu)).aux_sym_6674 hu.aux_sym_191
  have h1 := hP.add (((hu.aux_sym_191.aux_sym_79.mul u1 hA).add (hA.aux_sym_79.mul u1 hu.aux_sym_191)).smul 2⁻¹)
  have h2 := hQ.add (((hu.aux_sym_191.aux_sym_79.mul u1 hB).add (hB.aux_sym_79.mul u1 hu.aux_sym_191)).smul 2⁻¹)
  rw [funext fun y => (aux_eq_lem_11193 (sym y)).1, funext fun y => (aux_eq_lem_11193 (sym y)).2]
  refine ⟨complex_analytic_lem_19 x, aux_sym_6589.1, h1.1, h2.1, fun z => ?_⟩
  rw [aux_sym_6589.2, aux_sym_6589.2]
  erw [h1.2, h2.2]
  simp only [(aux_eq_lem_4489 _ _ z).1, (aux_eq_lem_4489 _ _ z).2]
  refine aux_sym_299 _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((aux_lem_3243 x).map re) ((aux_lem_3243 z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((aux_lem_3243 x).map im)

theorem aux_lem_12023 {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem aux_lem_31984 : auxDef_11598 := by
  intro g r T hT
  have h0 : ((aux_sym_358 T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := aux_lem_12023 hT.2 (T.map re)
  have a2 := aux_lem_12023 hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [aux_sym_822, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((aux_sym_358 T).map re)ᵀ = (aux_sym_358 T).map re := (hT.1.submatrix _).map re
  have hK : ((aux_sym_358 T).map im)⁻¹ᵀ = ((aux_sym_358 T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((aux_sym_5578 T).map im)ᵀ * ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im +
    ((aux_sym_5578 T).map re)ᵀ * ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map re from ?_)
  simp only [aux_sym_9137, aux_sym_822, aux_sym_4028, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end aux_sym_2832.aux_sym_5475.aux_sym_3340
