import Proofs.TensorLiouville.OptimalSubvarietiesConvexMeasureZmod
import Proofs.MatrixLinear.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem has_deriv_deriv_eq_of_diff_lem_14 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem cont_mem_lem_28 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : ∀ᶠ T' : ArtinGaloisNs1088 (g + r) in 𝓝 T, T'.IsSymm → T' ∈ absDef_574 g r := by
  have hc : Continuous fun z : ArtinGaloisNs1088 (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((tau_2 z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((tau_2 T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem tendsto_eq_lem_534 {T Δ : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[absDef_574 g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (cont_mem_lem_28 hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev diffDerivDef_2 (G : ℕ) := Fin G → Fin G → ℂ
theorem deriv_eq_of_diff_lem_36 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → diffDerivDef_2 G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem matrix_deriv_prop_of_diff_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → diffDerivDef_2 G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, deriv_eq_of_diff_lem_36 h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem tensor_liouville_prop_lem_198 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → ArtinGaloisNs1088 G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem matrix_linear_eq_lem_10366 (l : coreArithmeticDef_1042) {𝔩 : Lie (g + r)} {T Δ : ArtinGaloisNs1088 (g + r)} (h : ArtinGaloisNs1668 𝔩 T) (hΔ : Δ ∈ submodule_abs_mem_lem_20 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.val_fld_3120 g r 𝔩 T h
  obtain ⟨matrix_linear_le_lem_2040, -, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 core_arithmetic_le_lem_1400).2 Δ).1 (by rwa [core_arithmetic_le_lem_2942])
  exact matrix_deriv_prop_of_diff_lem (tensor_liouville_prop_lem_198 fun i j => c.matrix_linear_eq_lem_6810 i j 0 core_arithmetic_le_lem_1400).differentiableAt
    (Filter.mem_of_superset (matrix_linear_le_lem_2040.mem_nhds core_arithmetic_le_lem_1400) fun s hs => (core_arithmetic_le_lem_1704 ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ submoduleAbsDef 𝔩 T).1.1) y
theorem matrix_linear_eq_lem_4970 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (M : ℕ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (k : tensorLiouvilleDef_74 g r M) :
    AnalyticAt ℂ (fun T' : diffDerivDef_2 (g + r) => co M (Matrix.of T') k) T := ((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.1 _
theorem matrix_eq_lem_1788 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {c₀ : tensorLiouvilleDef_74 g r M} (h0 : co M T c₀ ≠ 0) (k : tensorLiouvilleDef_74 g r M) :
    AnalyticAt ℂ (fun T' : diffDerivDef_2 (g + r) => F.linear_recurrence_le_lem (co M) c₀ (Matrix.of T') k) T := (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 M hT k).div (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 M hT c₀) h0
theorem matrix_linear_eq_zero_lem_178 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {T : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) {c₀ : tensorLiouvilleDef_74 g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] tensorLiouvilleDef_74 g r M → ℂ,
    (∀ Δ, derivDef_6 (F.linear_recurrence_le_lem (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : diffDerivDef_2 (g + r) => F.linear_recurrence_le_lem (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (has_deriv_deriv_eq_of_diff_lem_14 (matrix_eq_lem_1788 mvpoly_poly_eq_lem_1986 hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => has_deriv_deriv_eq_of_diff_lem_14 (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 M hT k).differentiableAt Δ
  refine coreArithmeticDef_2492.core_arithmetic_eq_lem_19028 T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := has_deriv_deriv_eq_of_diff_lem_14 (matrix_eq_lem_1788 mvpoly_poly_eq_lem_1986 hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : diffDerivDef_2 (g + r) => F.linear_recurrence_le_lem (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def matrixLinearDef_1476 (g r : ℕ) : ArtinGaloisNs1088 r →ₗ[ℂ] ArtinGaloisNs1088 (g + r) where
  toFun := IsMatrixCoeffMatrixEqZeroPred g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [IsMatrixCoeffMatrixEqZeroPred]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [IsMatrixCoeffMatrixEqZeroPred]
theorem tensor_liouville_eq_lem_666 {S : ArtinGaloisNs1088 r} (h : IsMatrixCoeffMatrixEqZeroPred g S = 0) : S = 0 := by
  ext i j
  simpa [IsMatrixCoeffMatrixEqZeroPred] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def matrix_linear_eq_lem_11738 {M : ℕ} (S : MatrixLinearNs1734 r ℚ) (k : tensorLiouvilleDef_74 g r M) : ℚ := suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1
theorem matrix_linear_eq_lem_10318 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (c₀ : tensorLiouvilleDef_74 g r M) {S : MatrixLinearNs1734 r ℚ}
    (hS : S.IsSymm) (k : tensorLiouvilleDef_74 g r M) : derivDef_6 (F.linear_recurrence_le_lem (co M) c₀) T (IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S))) k =
      ((matrix_linear_eq_lem_11738 S k - matrix_linear_eq_lem_11738 S c₀ : ℚ) : ℂ) * F.linear_recurrence_le_lem (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S))) k = co M T k * cexp (matrix_linear_eq_lem_11738 S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_mem_lem_2696 l hT (S := t • (Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (suppCoeffDef k.1 j : ℂ)) ⬝ᵥ matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S) *ᵥ (fun j => (suppCoeffDef k.1 j : ℂ)) = matrix_linear_eq_lem_11738 S k := by
        simp [matrix_linear_eq_lem_11738, matrixMatrixDef_14, submoduleMatrixMatrixDef_2, dotProduct, mulVec]
      rw [show t • IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S)) = IsMatrixCoeffMatrixEqZeroPred g _ from ((matrixLinearDef_1476 g r).map_smul t _).symm,
        (((mvpoly_poly_eq_lem_1986 g r).1 _ c1).2.2.2 M k).1, (((mvpoly_poly_eq_lem_1986 g r).1 _ hT).2.2.2 M k).1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, add_mulVec, dotProduct_add,
        add_div, core_arithmetic_eq_lem_20760, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.linear_recurrence_le_lem (co M) c₀ (T + t • IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S))) k) =
      fun t => F.linear_recurrence_le_lem (co M) c₀ T k * cexp (((matrix_linear_eq_lem_11738 S k - matrix_linear_eq_lem_11738 S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.linear_recurrence_le_lem, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [derivDef_6, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end OptimalSubvarieties
