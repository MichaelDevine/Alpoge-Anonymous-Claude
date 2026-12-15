import Proofs.MatrixLinear.MatrixLinearNs790LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_linear_lt_of_matrix_lem_10 {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem matrix_linear_eq_of_matrix_lem_282 (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * submoduleMatrixMatrixDef_2 x).map f = Y.map f * x ∧ (submoduleMatrixMatrixDef_2 x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, submoduleMatrixMatrixDef_2, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem matrix_linear_mem_of_submodule_matrix_lem_22 (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ submoduleMatrixMatrixDef (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (submoduleMatrixMatrixDef_2 B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (matrix_linear_eq_of_matrix_lem_282 f Y B).2]
    simp [Matrix.trace]
  rw [submodule_matrix_mem_lem_46]
  exact ⟨fun h f => (matrix_eq_of_submodule_lem_20 U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem schemes_curves_eq_lem_18 {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem matrix_mem_lem_266 (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ submoduleMatrixMatrixDef (C : Set (Matrix ι ι ℚ)))
    (IsConvexMeasureExistsPred82 : Z ∈ submoduleMatrixMatrixDef (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ submoduleMatrixMatrixDef (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY IsConvexMeasureExistsPred82
  rw [submoduleMatrixMatrixDef, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, matrix_eq_lem_2850 a b⟩

theorem MatrixLinearNs2040.sum_eq_lem_32 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : MatrixLinearNs2040 E J) :
    Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) = -(submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) * J) ∧ (Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E)).PosDef := by
  have e : ∀ x y, artinGaloisDef_26 E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, artinGaloisDef_26]
    congr 2
  have s : (Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E))ᵀ = Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E))ᵀ = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Eᵀ) from rfl, h.mvpolyPolySumDef_28, matrix_eq_lem_896,
    show submoduleMatrixMatrixDef_2 (-matrixMatrixDef_106 E) = -submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) from map_neg matrixDef_730 (matrixMatrixDef_106 E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem submodule_matrix_mem_lem_30 (J : Matrix ι ι ℝ) : J ∈ submoduleMatrixMatrixDef (ev J : Set (Matrix ι ι ℚ)) :=
  (matrix_linear_mem_of_submodule_matrix_lem_22 (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem submodule_matrix_mem_lem_38 {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : submoduleMatrixMatrixDef_2 x ∈ submoduleMatrixMatrixDef U := Submodule.subset_span ⟨x, h, rfl⟩

theorem matrix_eq_lem_1456 (J : Matrix ι ι ℝ) : InjTypeclass J = matrixLinearDef_916 (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => schemes_curves_eq_lem_18 fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (matrix_linear_eq_of_matrix_lem_282 f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (matrix_linear_eq_of_matrix_lem_282 f J x).1)
  · rw [(matrix_linear_eq_of_matrix_lem_282 f J x).1, (matrix_linear_eq_of_matrix_lem_282 f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem matrix_eq_lem_2886 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 E J) : IsMatrixMatrixEqZeroPred (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274.sum_eq_lem_32
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * matrixMatrixDef_106 E = matrixMatrixDef_106 E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(matrix_linear_eq_of_matrix_lem_282 f _ _).1, Matrix.map_neg _ (map_neg f), (matrix_linear_eq_of_matrix_lem_282 f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (submodule_matrix_mem_lem_46 (Subalgebra.toSubmodule (ev J)) _).1 (matrix_mem_lem_266 _ (submodule_matrix_mem_lem_30 J) (matrix_mem_lem_266 _ (submodule_matrix_mem_lem_38 hy) (submodule_matrix_mem_lem_30 J))) x h
  have e' : (submoduleMatrixMatrixDef_2 x)ᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) * submoduleMatrixMatrixDef_2 y := (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans (matrix_eq_lem_2850 _ _))
  have e2 : (submoduleMatrixMatrixDef_2 x)ᵀ * (Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E)) = -(Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) * (J * (submoduleMatrixMatrixDef_2 y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, matrix_linear_eq_of_mvpoly_poly_lem_274.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := matrix_linear_lt_of_matrix_lem_10 p2 p2.inv fun h : submoduleMatrixMatrixDef_2 x = 0 => x0 (matrix_eq_lem_520 (h.trans matrixDef_730.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (submoduleMatrixMatrixDef_2 x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def zmodDef_206 : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨polynomialRingsDef_562, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem matrix_mem_lem_170 (J : Matrix ι ι ℝ) : (submoduleMatrixMatrixDef (ev J : Set (Matrix ι ι ℚ))).map zmodDef_206 ∈
    ConvexMeasureNs1108 (IsMvpolyPolyCardExistsPred10 J) (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, submodule_matrix_mem_lem_38 ?_, (matrix_eq_lem_2726 _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := core_arithmetic_exists_lem_770 y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (submodule_matrix_mem_lem_38 hy)), polynomialRingsDef_562 z, ?_⟩)
    rw [matrix_eq_lem_2726, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, matrix_mem_lem_266 _ (submodule_matrix_mem_lem_30 J) hx, (matrix_eq_lem_242 J x).symm⟩
  · rw [two_smul, matrix_eq_lem_684, matrix_eq_lem_350]
    exact add_mem (one_mem _) (one_mem _)

theorem matrix_le_lem_240 (J : Matrix ι ι ℝ) {W} (h : W ∈ ConvexMeasureNs1108 (IsMvpolyPolyCardExistsPred10 J) (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ))))) :
    (submoduleMatrixMatrixDef (ev J : Set (Matrix ι ι ℚ))).map zmodDef_206 ≤ W := by
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 y) ∈ W :=
    ⟨((W.comap zmodDef_206).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (submoduleMatrixMatrixDef (U : Set (Matrix ι ι ℚ))).map zmodDef_206 := abelianHeightsDef_260.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : artinGaloisDef_98 a = _ := matrix_eq_lem_2726 (of fun i j => a (i, j))
    exact ⟨_, submodule_matrix_mem_lem_38 ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (complexAnalyticDef_38 _ ((hU y).1 hy))
      rw [matrix_eq_lem_242] at h2
      obtain rfl : Y = J * submoduleMatrixMatrixDef_2 y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (matrix_linear_eq_of_matrix_lem_282 f J y).1 ▸ (matrix_linear_mem_of_submodule_matrix_lem_22 U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [matrix_eq_lem_2726] at complexAnalyticDef_128
  have := k y hy _ ((hU _).2 complexAnalyticDef_128)
  rw [two_smul, matrix_eq_lem_684, matrix_eq_lem_350, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : EuclideanPlaneR2 := fun _ _ _ _ J matrix_linear_eq_of_mvpoly_poly_lem_274 => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (submodule_matrix_mem_lem_30 J), matrix_eq_lem_1456 J,
  matrix_eq_lem_2886 matrix_linear_eq_of_mvpoly_poly_lem_274, _, ⟨matrix_mem_lem_170 J, fun _ => matrix_le_lem_240 J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end MatrixLinearNs790
