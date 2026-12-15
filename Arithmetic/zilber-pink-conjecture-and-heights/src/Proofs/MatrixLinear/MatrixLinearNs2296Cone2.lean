import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs2296
open Matrix CoreArithmeticNs192 MatrixLinearNs642.B
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 artinGaloisDef_132 matrixLinearDef_666 PolynomialRingsNs660 coefficientNorm ConvexMeasureNs386)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2)

lemma cone_2 {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {E : Set (X × V)} (cl : IsClosed E) (matrix_linear_le_lem_2338 : ∀ x v (s : ℝ), (x, v) ∈ E → (x, s • v) ∈ E) {x₀ : X}
    (h : ∀ v, (x₀, v) ∈ E → v = 0) : ∀ᶠ x in nhds x₀, ∀ v, (x, v) ∈ E → v = 0 :=
  ((isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x v => (x, v) ∉ E)
    fun v core_arithmetic_eq_lem_15176 => cl.isOpen_compl.mem_nhds fun e => Metric.ne_of_mem_sphere core_arithmetic_eq_lem_15176 one_ne_zero (h v e)).mono
      fun x hx v e => by_contra fun v0 =>
        hx _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) v0)) (matrix_linear_le_lem_2338 x v _ e)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped MatrixOrder in
lemma matrix_linear_eq_zero_lem_894 {S Z : Matrix κ κ ℝ} (p : S.PosDef) (s : Zᵀ * S = S * Z) (t : (Z * Z).trace = 0) : Z = 0 := by
  obtain ⟨y, hy, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp p.isStrictlyPositive
  obtain ⟨v, a, b⟩ := isUnit_iff_exists.1 hy
  have c : vᵀ * yᵀ = 1 := by rw [← transpose_mul, a, transpose_one]
  change Zᵀ * (yᵀ * y) = yᵀ * y * Z at s
  have e : (y * Z * v)ᴴ = y * Z * v :=
    calc (y * Z * v)ᴴ = vᵀ * (Zᵀ * (yᵀ * y)) * v := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
          simp only [mul_assoc, a, mul_one]
      _ = _ := by rw [s, ← mul_assoc, ← mul_assoc, c, one_mul]
  have z : y * Z * v = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [e, show y * Z * v * (y * Z * v) = y * (Z * (v * y) * Z) * v by simp only [mul_assoc], trace_mul_cycle, b,
      one_mul, mul_one, t])
  calc Z = v * y * Z * (v * y) := by rw [b, one_mul, mul_one]
    _ = v * (y * Z * v) * y := by simp only [mul_assoc]
    _ = 0 := by rw [z, mul_zero, zero_mul]

def matrix_linear_le_of_matrix_lem_2 (Y A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * A - A * Y
def matrix_linear_ne_zero_lem_22 (Y Z A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * Z * A - A * (Y * Z) + (3 : ℝ) • (Y * A * Z - Z * A * Y)

lemma matrix_eq_lem_2214 (Y A : Matrix κ κ ℝ) : matrix_linear_ne_zero_lem_22 Y (Y * Y + 1) A = matrix_linear_le_of_matrix_lem_2 Y (matrix_linear_le_of_matrix_lem_2 Y (matrix_linear_le_of_matrix_lem_2 Y A)) + (4 : ℝ) • matrix_linear_le_of_matrix_lem_2 Y A := by
  simp only [matrix_linear_ne_zero_lem_22, matrix_linear_le_of_matrix_lem_2, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
  module

lemma matrix_linear_eq_lem_6698 (Y Z A : Matrix κ κ ℝ) (s : ℝ) : matrix_linear_ne_zero_lem_22 Y (s • Z) A = s • matrix_linear_ne_zero_lem_22 Y Z A := by
  simp only [matrix_linear_ne_zero_lem_22, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma matrix_linear_eq_of_matrix_lem_112 {Y Z A : Matrix κ κ ℝ} (h : Y * Y = -1) (c : Y * Z = Z * Y) (e : matrix_linear_ne_zero_lem_22 Y Z A = 0) :
    Y * Z * A = A * (Y * Z) := by
  have e1 : Y * (Y * Z * A - A * (Y * Z)) * Y = Y * A * Z - Z * A * Y :=
    calc _ = Y * Y * Z * A * Y - Y * A * Y * (Z * Y) := by noncomm_ring
      _ = Y * Y * Z * A * Y - Y * A * (Y * Y) * Z := by rw [← c]; noncomm_ring
      _ = _ := by rw [h]; noncomm_ring
  have e2 : Y * (Y * A * Z - Z * A * Y) * Y = Y * Z * A - A * (Y * Z) :=
    calc _ = Y * Y * A * (Z * Y) - Y * Z * A * (Y * Y) := by noncomm_ring
      _ = _ := by rw [h, ← c]; noncomm_ring
  have matrix_linear_eq_lem_9940 := congrArg (fun M => Y * M * Y) e
  simp only [matrix_linear_ne_zero_lem_22, mul_zero, zero_mul] at e matrix_linear_eq_lem_9940
  rw [mul_add, add_mul, e1, Matrix.mul_smul, Matrix.smul_mul, e2] at matrix_linear_eq_lem_9940
  refine sub_eq_zero.1 ?_
  generalize Y * Z * A - A * (Y * Z) = a at *
  generalize Y * A * Z - Z * A * Y = b at *
  calc a = (1 / 8 : ℝ) • ((3 : ℝ) • (b + (3 : ℝ) • a) - (a + (3 : ℝ) • b)) := by module
    _ = 0 := by rw [e, matrix_linear_eq_lem_9940, smul_zero, sub_zero, smul_zero]

theorem derivSumDef {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {Y : X → Matrix κ κ ℝ} (abelianHeightsDef_244 : Continuous Y)
    {W : Matrix κ κ ℝ} (abelianHeightsDef_260 : Wᵀ = -W) (complexAnalyticDef_38 : IsUnit W) (sp : ∀ x, (Y x)ᵀ * W + W * Y x = 0) (𝒜 : Set (Matrix κ κ ℝ))
    (mem : ∀ x, Y x ∈ 𝒜) (polyDef_8 : ∀ x, ∀ A ∈ 𝒜, matrix_linear_le_of_matrix_lem_2 (Y x) (matrix_linear_le_of_matrix_lem_2 (Y x) (matrix_linear_le_of_matrix_lem_2 (Y x) A)) + (4 : ℝ) • matrix_linear_le_of_matrix_lem_2 (Y x) A = 0)
    (tr : ∀ C, (∀ A ∈ 𝒜, C * A = A * C) → ∀ x y, (C * Y x).trace = (C * Y y).trace)
    {x₁ : X} (h1 : Y x₁ * Y x₁ = -1) (h2 : (-(W * Y x₁)).PosDef) (x : X) :
    Y x * Y x = -1 ∧ (-(W * Y x)).PosDef := by
  have h_exists_hyp_290 : ∀ x, (Y x)ᵀ * W = -(W * Y x) := fun x => eq_neg_of_add_eq_zero_left (sp x)
  have IsMatrixSumEqPred2 : ∀ x, (-(W * Y x))ᵀ = -(W * Y x) := fun x => by
    rw [transpose_neg, transpose_mul, abelianHeightsDef_260, mul_neg, neg_neg, h_exists_hyp_290]
  have un : ∀ x, Y x * Y x = -1 → IsUnit (Y x) := fun x h =>
    isUnit_iff_exists.2 ⟨-Y x, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩
  have pd : ∀ x, Y x * Y x = -1 → (∀ v, 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v) → (-(W * Y x)).PosDef := fun x h p =>
    (PosSemidef.of_dotProduct_mulVec_nonneg (IsMatrixSumEqPred2 x) p).posDef_iff_isUnit.2 (complexAnalyticDef_38.mul (un x h)).neg
  have cS : Continuous fun x => -(W * Y x) := (continuous_const.matrix_mul abelianHeightsDef_244).neg
  have k : IsClopen ({x | Y x * Y x = -1} ∩ ⋂ v, {x | 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v}) := by
    refine ⟨(isClosed_eq (abelianHeightsDef_244.matrix_mul abelianHeightsDef_244) continuous_const).inter (isClosed_iInter fun v => isClosed_le
      continuous_const (continuous_const.dotProduct (cS.matrix_mulVec continuous_const))),
      isOpen_iff_mem_nhds.2 fun x₀ ⟨a, b⟩ => ?_⟩
    have a : Y x₀ * Y x₀ = -1 := a
    have p := pd x₀ a (Set.mem_iInter.1 b)
    have c1 : Continuous fun q : X × (κ → κ → ℝ) => Y q.1 := abelianHeightsDef_244.comp continuous_fst
    have c2 : Continuous fun q : X × (κ → κ → ℝ) => of q.2 := continuous_snd
    have CoreArithmeticNs3744 := cone_2 (V := κ → ℝ) (E := {q | q.2 ⬝ᵥ (-(W * Y q.1)) *ᵥ q.2 ≤ 0})
      (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
      (fun x v s h => by
        change (s • v) ⬝ᵥ (-(W * Y x)) *ᵥ (s • v) ≤ 0
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h) (x₀ := x₀)
      fun v h => by_contra fun v0 => (p.dotProduct_mulVec_pos v0).not_ge h
    have E2 := cone_2 (V := κ → κ → ℝ) (E := ((⋂ A ∈ 𝒜, {q | matrix_linear_ne_zero_lem_22 (Y q.1) (of q.2) A = 0}) ∩
        {q | Y q.1 * of q.2 = of q.2 * Y q.1}) ∩ ({q | (of q.2)ᵀ * W = W * of q.2} ∩
        ⋂ C ∈ {C | ∀ A ∈ 𝒜, C * A = A * C}, {q | (C * of q.2 * adjugate (Y q.1 + Y x₀)).trace = 0}))
      (((isClosed_biInter fun A _ => isClosed_eq ((((c1.matrix_mul c2).matrix_mul continuous_const).sub
          (continuous_const.matrix_mul (c1.matrix_mul c2))).add ((((c1.matrix_mul continuous_const).matrix_mul c2).sub
          ((c2.matrix_mul continuous_const).matrix_mul c1)).const_smul (3 : ℝ))) continuous_const).inter
        (isClosed_eq (c1.matrix_mul c2) (c2.matrix_mul c1))).inter
        ((isClosed_eq (c2.matrix_transpose.matrix_mul continuous_const) (continuous_const.matrix_mul c2)).inter
        (isClosed_biInter fun C _ => isClosed_eq ((continuous_const.matrix_mul c2).matrix_mul
          (c1.add continuous_const).matrix_adjugate).matrix_trace continuous_const)))
      (fun x v s ⟨⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ => by
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, ← smul_of] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 ⊢
        refine ⟨⟨fun A h => by rw [matrix_linear_eq_lem_6698, core_arithmetic_le_lem_4728 A h, smul_zero], by rw [Matrix.mul_smul, Matrix.smul_mul, core_arithmetic_le_lem_2850]⟩,
          by rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, core_arithmetic_le_lem_3670], fun C h => ?_⟩
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, core_arithmetic_le_lem_3792 C h, smul_zero]) (x₀ := x₀)
      fun v ⟨⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ => by
        simp only [Set.mem_iInter, Set.mem_setOf_eq] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792
        change of v = 0
        generalize of v = Z at *
        refine matrix_linear_eq_zero_lem_894 p (by rw [mul_neg, ← mul_assoc, core_arithmetic_le_lem_3670, mul_assoc, ← core_arithmetic_le_lem_2850, neg_mul, mul_assoc]) ?_
        have := core_arithmetic_le_lem_3792 ((Y x₀ + Y x₀) * Z) fun A h => by rw [add_mul, add_mul, mul_add, matrix_linear_eq_of_matrix_lem_112 a core_arithmetic_le_lem_2850 (core_arithmetic_le_lem_4728 A h)]
        rw [mul_assoc (Y x₀ + Y x₀), trace_mul_cycle, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
          ← two_smul ℝ, det_smul] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ two_ne_zero)
          ((isUnit_iff_isUnit_det _).1 (un x₀ a)).ne_zero)
    filter_upwards [CoreArithmeticNs3744, E2] with x e1 e2
    refine ⟨eq_neg_of_add_eq_zero_left (e2 (of.symm (Y x * Y x + 1)) ?_), Set.mem_iInter.2 fun v => ?_⟩
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, Equiv.apply_symm_apply]
      refine ⟨⟨fun A h => by rw [matrix_eq_lem_2214, polyDef_8 x A h], by noncomm_ring⟩, ?_, fun C h => ?_⟩
      · rw [transpose_add, transpose_mul, transpose_one, add_mul, mul_assoc, h_exists_hyp_290, mul_neg, ← mul_assoc, h_exists_hyp_290]
        noncomm_ring
      · have c : C * (Y x + Y x₀) = (Y x + Y x₀) * C := by rw [mul_add, add_mul, h _ (mem x), h _ (mem x₀)]
        have z : Y x * Y x + 1 = Y x * (Y x + Y x₀) - (Y x + Y x₀) * Y x₀ := by rw [add_mul, a]; noncomm_ring
        rw [z]
        generalize Y x + Y x₀ = G at *
        rw [mul_sub, sub_mul, trace_sub, ← mul_assoc C G, c, mul_assoc G, trace_mul_cycle G, adjugate_mul, ← mul_assoc C,
          mul_assoc _ G, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, trace_smul, trace_smul,
          tr C h x x₀, sub_self]
    · change 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v
      rcases le_total 0 (v ⬝ᵥ (-(W * Y x)) *ᵥ v) with h | h
      · exact h
      · rw [e1 v h, zero_dotProduct]
  have := (k.eq_univ ⟨x₁, h1, Set.mem_iInter.2 fun v => h2.posSemidef.dotProduct_mulVec_nonneg v⟩).ge (Set.mem_univ x)
  exact ⟨this.1, pd x this.1 (Set.mem_iInter.1 this.2)⟩
end

variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

lemma exp_eq_lem_34 {Y : AbelianHeightsNs14 g ℝ} (h1 : Y * Y = -1) (h : (-(J (Fin g) ℝ * Y)).PosDef) : ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = Y := by
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s, Y = fromBlocks p q r s := ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [show -(J (Fin g) ℝ * fromBlocks p q r s) = fromBlocks r s (-p) (-q) by
    simp [J, fromBlocks_multiply, fromBlocks_neg]] at h
  have pr : r.PosDef := h.submatrix Sum.inl_injective
  have IsMatrixSumEqPred2 : (fromBlocks r s (-p) (-q))ᵀ = fromBlocks r s (-p) (-q) := h.1
  rw [fromBlocks_transpose, fromBlocks_inj] at IsMatrixSumEqPred2
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h1
  obtain ⟨a, -, b, -⟩ := h1
  obtain ⟨sr, rfl, -⟩ := IsMatrixSumEqPred2
  have u := (isUnit_iff_isUnit_det _).1 pr.isUnit
  have b' : r * p = pᵀ * r := by rw [transpose_neg, neg_mul, add_neg_eq_zero] at b; exact b
  have s1 : (r⁻¹)ᵀ = r⁻¹ := by rw [transpose_nonsing_inv, sr]
  have e1 : r * (p * r⁻¹) = pᵀ := by rw [← mul_assoc, b', mul_nonsing_inv_cancel_right _ _ u]
  have s2 : (p * r⁻¹)ᵀ = p * r⁻¹ := by rw [transpose_mul, s1, ← e1, nonsing_inv_mul_cancel_left _ _ u]
  refine ⟨of fun i j => ⟨(p * r⁻¹) i j, r⁻¹ i j⟩, ⟨IsSymm.ext fun i j =>
    Complex.ext (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), pr.inv⟩, ?_⟩
  change fromBlocks (p * r⁻¹ * r⁻¹⁻¹) (-(r⁻¹ + p * r⁻¹ * r⁻¹⁻¹ * (p * r⁻¹))) r⁻¹⁻¹ (-(r⁻¹⁻¹ * (p * r⁻¹))) = _
  rw [nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, e1, transpose_neg, ← mul_assoc,
    eq_sub_of_add_eq a, sub_mul, neg_mul, one_mul, mul_nonsing_inv_cancel_right _ _ u]
  congr 1; abel

lemma submodule_abs_exists_lem (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (e : ∀ x y, φ (ad L ℝ x *ᵥ y) = 0) (u : Fin n → ℝ) :
    φ u = 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, ∀ u, φ u = u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v := ⟨(matrix_linear_mem_lem_2370 L ℝ)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun u => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_14 h).isUnit, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _⟩
  have : v = 0 := matrix_linear_eq_zero_lem_210 h (mvpoly_poly_coeff_eq_lem_76 fun w y => congrArg _ (by
    rw [matrix_eq_lem_1910, zero_mulVec, neg_eq_zero]
    refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 (R := ℝ) h) (dotProduct_self_eq_zero.1 ?_)
    generalize hx : matrix_linear_mem_lem_2370 L ℝ *ᵥ ad L ℝ y *ᵥ v = x
    conv_lhs => rw [dotProduct_comm]; congr; rfl; rw [← hx]
    have := e x y
    rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996, sub_mul, trace_sub, trace_mul_cycle (ad L ℝ y), trace_mul_cycle (ad L ℝ v)] at this
    rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc]
    exact this))
  rw [core_arithmetic_eq_lem_15176, this, mulVec_zero, dotProduct_zero]

theorem combinatorics_graph_eq_lem_462 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) : IsMatrixLinearExistsPred158 := by
  intro g n m L J₀ c h x hx
  haveI : PreconnectedSpace (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨𝔰, s1, s2⟩ := (core_arithmetic_le_lem_2090 g).2.1
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (l1 g).1 _ c.mem
  rw [MatrixLinearNs2372.matrixMatrixDef_250] at core_arithmetic_eq_lem_9840
  rw [(matrix_linear_mem_lem_1350 c l1).2] at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := derivSumDef (X := matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (Y := fun x => c.matrixLinearDef_28 x.1)
    ((((contDef_18 ℝ c).continuous_of_finiteDimensional.const_smul (2 : ℝ)).add continuous_const).comp continuous_subtype_val)
    (J_transpose _ _) (isUnit_iff_exists.2 ⟨-J (Fin g) ℝ, by rw [mul_neg, J_squared, neg_neg],
      by rw [neg_mul, J_squared, neg_neg]⟩)
    (fun x => (s2 _).1 (Submodule.span_mono (Set.image_mono fun A a => (s1 A).2 (submodule_iff_lem_164 c core_arithmetic_le_lem_2090 A a)) (witt_teichmuller_ideal_mem_lem c x.1)))
    (matrixLinearDef_666 c.complexAnalyticDef_2) (fun x => witt_teichmuller_ideal_mem_lem c x.1) (fun x A a => by
      obtain ⟨y, w, rfl⟩ := (matrix_linear_iff_lem_1258 c A).1 a
      have matrix_linear_eq_lem_2250 := (connectedComponentIn_subset _ _ x.2).1
      have b : ∀ (s : ℝ) y, matrix_linear_le_of_matrix_lem_2 (c.matrixLinearDef_28 x.1) (s • contDef_18 ℝ c y) = (s * 2) • contDef_18 ℝ c (ad L ℝ x.1 *ᵥ y) := fun s y => by
        rw [matrix_linear_le_of_matrix_lem_2, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, matrix_linear_eq_lem_8294, smul_smul]
      rw [show matrix_linear_le_of_matrix_lem_2 (c.matrixLinearDef_28 x.1) (contDef_18 ℝ c y + submoduleZmodSubmoduleDef ℝ c w) = _ from matrix_linear_eq_lem_6360 c x.1 y w, b, b, mulVec_mulVec, mulVec_mulVec,
        ← pow_three' (ad L ℝ x.1), matrix_linear_eq_lem_2250, neg_mulVec, map_neg]
      module) (fun C hC x y => by
      have cm : ∀ u, C * contDef_18 ℝ c u = contDef_18 ℝ c u * C := fun u => hC _ ((matrix_linear_iff_lem_1258 c _).2 ⟨u, 0, by rw [map_zero, add_zero]⟩)
      have : ∀ u, (C * contDef_18 ℝ c u).trace = 0 :=
        submodule_abs_exists_lem h (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ C ∘ₗ contDef_18 ℝ c) fun x y => by
          change (C * contDef_18 ℝ c _).trace = 0
          rw [matrix_linear_eq_lem_8188, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle C (contDef_18 ℝ c y), cm x, sub_self]
      simp only [abs_exists_lem_170, mul_add, trace_add, Matrix.mul_smul, trace_smul, this])
    (x₁ := ⟨J₀, mem_connectedComponentIn h⟩) mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⟨x, hx⟩
  obtain ⟨τ, t1, t2⟩ := exp_eq_lem_34 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  exact ⟨τ, matrix_linear_eq_lem_10624 c l1 t1 t2⟩

end MatrixLinearNs642.MatrixLinearNs2296
