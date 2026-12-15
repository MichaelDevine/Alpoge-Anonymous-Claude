import Proofs.MatrixLinear.ArtinGaloisNs1838Abs12
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem submodule_ne_of_matrix_lem {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : submoduleMatrixSubmoduleDef K A ≤ submoduleMatrixSubmoduleDef K B := Submodule.span_mono (Set.image_mono h)
theorem matrix_linear_le_of_submodule_matrix_lem_2 {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : submoduleMatrixSubmoduleDef K U ≤ submoduleMatrixSubmoduleDef K A ⊔ submoduleMatrixSubmoduleDef K B :=
  matrix_linear_le_of_submodule_matrix_lem_4 K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem submodule_abs_eq_lem_4 {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ submoduleMatrixSubmoduleDef K L, Y.IsSymm :=
  matrix_linear_mem_of_submodule_matrix_lem_4 (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem matrix_linear_eq_of_matrix_lem_1036 (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) : IsNilpotent (linearRecurrenceDef 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (matrix_linear_eq_lem_9940 g r))
theorem matrix_linear_eq_zero_lem_106 (l1 : coefficientNorm) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (h : ∀ A ∈ 𝔩, artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ) :
    MatrixLinearNs2372.finrankDef_12 𝔩 τ = 0 := by
  have : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : artinGaloisDef_132 τ * Y = Y * artinGaloisDef_132 τ := matrix_linear_mem_of_submodule_matrix_lem_4 (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (artinGaloisDef_132 τ)) (LinearMap.mulRight ℝ (artinGaloisDef_132 τ))) LinearMap.id h Y hY.1
    have h2 : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (artinGaloisDef_132 τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [MatrixLinearNs2372.finrankDef_12, this, finrank_bot]
def artinGaloisDef_26 (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (MatrixLinearNs2262 g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem matrix_linear_eq_of_matrix_lem_992 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : artinGaloisDef_26 g r R x y = -artinGaloisDef_26 g r R y x := by
  simp only [artinGaloisDef_26, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_24942 {R : Type} [Field R] {a : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 a) (x y : MatrixLinearNs2262 g r R) :
    artinGaloisDef_26 g r R x (a * y) = -artinGaloisDef_26 g r R (a * x) y := by
  simp only [artinGaloisDef_26, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem matrix_linear_prop_of_submodule_lem_56 (l1 : coefficientNorm) {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    (h : ∀ b ∈ B, artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ B) : IsCompl B ((artinGaloisDef_26 g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [matrix_linear_eq_of_matrix_lem_992, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : artinGaloisDef_26 g r ℝ (submoduleMatrixMatrixDef_2 x) (artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 x) = 0 := matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ (artinGaloisDef_26 g r ℝ (submoduleMatrixMatrixDef_2 x)) (fun y hy => by
    have h2 : artinGaloisDef_26 g r ℚ x y = 0 := by rw [matrix_linear_eq_of_matrix_lem_992, show artinGaloisDef_26 g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← abs_lt_lem_434 ℚ, show (abs_mem_lem_412 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from matrix_abs_iff_lem_10 ℝ _,
      abs_lt_lem_434] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((submoduleMatrixMatrixDef_2 x)ᵀ * (matrixMatrixDef_250 τ * submoduleMatrixMatrixDef_2 x)) j j = 0 := by
    show ((submoduleMatrixMatrixDef_2 x)ᵀ * (matrixMatrixDef_250 τ * submoduleMatrixMatrixDef_2 x)).trace = 0
    rw [matrixMatrixDef_250, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra coeff_ne_zero_of_val_lem
  exact (hp.dotProduct_mulVec_pos (x := (submoduleMatrixMatrixDef_2 x)ᵀ j) fun e => coeff_ne_zero_of_val_lem (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((submoduleMatrixMatrixDef_2 x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem matrix_linear_exists_lem_378 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (t0 : MatrixLinearNs2180) (m1 : IsMatrixLinearIffPred110) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : ArtinGaloisNs1088 (g + r)} (hA : ConvexMeasureNs1540 𝔮 T) (hw : IsConvexMeasureLtPred g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : subsetEqualIndicator g 𝔲 ≤ 𝔟) :
    ∃ val_fld_1926 val_fld_1400, 𝔲 ≤ val_fld_1400 ∧ ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 ∧ ((∀ x ∈ submoduleAbsDef_2 𝔮, ∀ y ∈ submoduleAbsDef_2 𝔮, matrixLinearDef_962 x y ∈ 𝔲) → val_fld_1400 = 𝔲) := by
  have polynomialRingsDef_1072 := hA.2.1
  have pb : ∀ A ∈ 𝔟, IsTensorLiouvilleExistsPred10 A := fun A h => polynomialRingsDef_1072 A (h1 h)
  obtain ⟨artin_galois_eq_lem_1714, -, eq, -⟩ := (val_fld_4138 g r T hA.1).2.2.1 𝔮 polynomialRingsDef_1072 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, ConvexMeasureNs1540 𝔮 T → ArtinGaloisNs1668 𝔟 T := fun T h =>
    (((val_fld_5106 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((val_fld_5106 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, ConvexMeasureNs1540 𝔮 T → (MatrixLinearNs2372.ArtinGaloisNs1668 (tensorLiouvilleDef_20 𝔟) (tau_2 T) ∧ ∀ b ∈ submoduleAbsDef_2 𝔟, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 𝔟)) ∧ _ := fun T h =>
    have a := (val_fld_4138 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((val_fld_4138 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := matrix_linear_prop_of_submodule_lem_56 l1 hA.1.2 (gb T hA).1.2
  have matrix_linear_mem_lem_1976 : tensorLiouvilleDef_20 𝔟 ≤ tensorLiouvilleDef_20 𝔮 := fun _ h => (matrix_linear_iff_lem_96 m1 polynomialRingsDef_1072).2 (h1 ((matrix_linear_iff_lem_96 m1 pb).1 h))
  have witt_subspace_le_of_fin_place_ideal_lem_2 : submoduleAbsDef_2 𝔟 ≤ submoduleAbsDef_2 𝔮 := fun _ h => (submodule_abs_iff_lem_8 m1).2 (h1 ((submodule_abs_iff_lem_8 m1).1 h))
  have matrix_linear_le_lem_2210 : core_arithmetic_eq_lem_192 𝔟 ≤ core_arithmetic_eq_lem_192 𝔮 := fun _ h => (submodule_abs_iff_lem_4 m1).2 (h1 ((submodule_abs_iff_lem_4 m1).1 h))
  have h_le_hyp_5520 : 𝔲 ≤ core_arithmetic_eq_lem_192 𝔟 := fun S h => (submodule_abs_iff_lem_4 m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, ArtinGaloisNs1838, ConvexMeasureNs386, MatrixLinearNs992⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ core_arithmetic_eq_lem_192 𝔮 ∧ core_arithmetic_eq_lem_192 𝔮 ≤ L ⊔ core_arithmetic_eq_lem_192 𝔟 ∧ (∀ x ∈ submoduleAbsDef_2 𝔮, ∀ y ∈ submoduleAbsDef_2 𝔮, matrixLinearDef_962 x y ∈ L) ∧
      ((∀ x ∈ submoduleAbsDef_2 𝔮, ∀ y ∈ submoduleAbsDef_2 𝔮, matrixLinearDef_962 x y ∈ 𝔲) → L ⊓ core_arithmetic_eq_lem_192 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ submoduleAbsDef_2 𝔮, ∀ y ∈ submoduleAbsDef_2 𝔮, matrixLinearDef_962 x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq h_le_hyp_5520 matrix_linear_le_lem_2210
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, h_le_hyp_5520.trans matrix_linear_le_lem_2210, le_rfl, le_sup_left, artin_galois_eq_lem_1714.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (tensorLiouvilleDef_20 𝔟)
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have tr : CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L := ⟨fun a h => artin_galois_eq_lem_1714.1 a h.1, fun S h => artin_galois_eq_lem_1714.2.1 S (L2 h),
    fun a ha v core_arithmetic_eq_lem_15176 => ⟨artin_galois_eq_lem_1714.2.2.1 a ha.1 v core_arithmetic_eq_lem_15176.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((matrix_linear_iff_lem_96 m1 polynomialRingsDef_1072).1 ha.1)) _ ((submodule_abs_iff_lem_8 m1).1 hx)
      rw [matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (artin_galois_eq_lem_1714.1 a ha.1) tendsto_sum_mem_lem_12] at h4
      have h5 := (IsMatrixLinearIffPred80 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (core_arithmetic_eq_lem_24942 (artin_galois_eq_lem_1714.1 a ha.1) x v).trans (neg_eq_zero.2 (core_arithmetic_eq_lem_15176.2 _ h5))⟩, fun x hx y hy => ConvexMeasureNs386 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ artin_galois_eq_lem_1714).1 A).2 ⟨c, hc, a, ha.1, v, core_arithmetic_eq_lem_15176.1, S, L2 hS, e⟩)
  have hw' := matrix_linear_mem_of_submodule_lem_94 m1 tr true
  have matrix_det_le_of_cont_lem := fun T h => ((val_fld_4138 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (tensorLiouvilleDef_20 𝔮 ⊓ 𝔷) (submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟)) L = val_fld_1926 at *
  refine ⟨val_fld_1926, L ⊓ core_arithmetic_eq_lem_192 𝔟, le_inf L1 h_le_hyp_5520, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, MatrixLinearNs992⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(submodule_abs_iff_lem_4 m1).1 (e2.ge hS.1), (submodule_abs_iff_lem_4 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((val_fld_4138 g r T h.1).2.1 _ _ _ artin_galois_eq_lem_1714).1.1 (eq ▸ h :)
  obtain ⟨τ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (matrix_linear_le_of_submodule_matrix_lem_2 ℝ (A := submoduleAbsDef_2 𝔟) (B := submoduleAbsDef_2 𝔮 ⊓ (artinGaloisDef_26 g r ℚ).orthogonal (submoduleAbsDef_2 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ witt_subspace_le_of_fin_place_ideal_lem_2, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, sum_eq_lem_1098⟩ := Submodule.mem_sup.1 (matrix_linear_le_of_submodule_matrix_lem_2 ℂ ArtinGaloisNs1838 a2)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 τ' mvpoly_poly_eq_lem_1986.1 v' s' (submodule_abs_eq_lem_4 ℂ tr.2.1 _ hs')
  have d1 : ConvexMeasureNs1540 val_fld_1926 (IsConvexMeasureExistsPred2 τ' v' s') := matrix_det_le_of_cont_lem _ c1 (by
    rw [c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]
    refine ⟨⟨mvpoly_poly_eq_lem_1986.1, tr.1, ?_⟩, hv', hs'⟩
    have := (core_arithmetic_le_lem_2090 g).1 {tensorLiouvilleDef_20 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (artinGaloisDef_132 τ') (artinGaloisDef_132 (tau_2 T)) ▸ (matrixLinearDef_666 (tensorLiouvilleDef_20 𝔮)).add_mem (submodule_ne_of_matrix_lem ℝ (A := (tensorLiouvilleDef_20 𝔟).toSubmodule) matrix_linear_mem_lem_1976 mvpoly_poly_eq_lem_1986.2)
      a0.2.2, (matrix_linear_ne_zero_lem_38 _).2 polynomial_rings_eq_lem_4406⟩)
  have d2 : IsConvexMeasureExistsPred2 τ' v' s' ∈ submoduleAbsDef 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ mvpoly_poly_eq_lem_1986, ?_, ?_⟩
    · rw [matrix_linear_eq_lem_12938, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [combinatoricsGraphDef_634, ← sum_eq_lem_1098, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((val_fld_3294 g r _ _ (((val_fld_5106 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((val_fld_3294 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have core_arithmetic_le_lem_3474 := (((val_fld_4138 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(val_fld_1926.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : submoduleAbsDef_2 (val_fld_1926 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v core_arithmetic_eq_lem_15176 => cp.disjoint.le_bot
    ⟨(submodule_abs_iff_lem_8 m1).2 ((submodule_abs_iff_lem_8 m1).1 core_arithmetic_eq_lem_15176).2, (e1.le ((submodule_abs_iff_lem_8 m1).2 ((submodule_abs_iff_lem_8 m1).1 core_arithmetic_eq_lem_15176).1)).2⟩
  have f2 : core_arithmetic_eq_lem_192 (val_fld_1926 ⊓ 𝔟) = L ⊓ core_arithmetic_eq_lem_192 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, submodule_abs_iff_lem_4 m1, submodule_abs_iff_lem_4 m1, submodule_abs_iff_lem_4 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, matrix_linear_eq_zero_lem_106 l1 mvpoly_poly_eq_lem_1986.1 fun A hA => by
    have := (matrix_linear_iff_lem_96 m1 d3.2.1).1 hA
    exact polynomial_rings_eq_lem_3516 A ((matrix_linear_iff_lem_96 m1 pb).2 this.2) ((matrix_linear_mem_lem_1776 A).1 (e0.le ((matrix_linear_iff_lem_96 m1 d1.2.1).2 this.1)).2)] at core_arithmetic_le_lem_3474
  exact ⟨_, d2, d1, by omega⟩

theorem idealIdealDef (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (t0 : MatrixLinearNs2180) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62)
    (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := val_fld_4138 g r T hA.1
  have polynomialRingsDef_1072 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v₀ hs
  have hu := det_iff_lem_4 polynomialRingsDef_1072
  obtain ⟨pq', matrix_linear_eq_lem_2250, -, core_arithmetic_eq_lem_23628⟩ := val_fld_2816 g r _ polynomialRingsDef_1072
  obtain ⟨h_ideal_hyp_114, matrix_linear_prop_of_prime_lem_26⟩ := det_exists_lem_54 hu 𝔮
  obtain ⟨h_ideal_hyp_32, IsCoreArithmeticLtPred24⟩ := det_exists_lem_54 hu 𝔟
  have A1 := ((core_arithmetic_eq_lem_23628 _ _ matrix_linear_prop_of_prime_lem_26).2.2 T hA.1).2.1 hA
  obtain ⟨h_step_hyp_8440, val_fld_1400, linear_recurrence_eq_lem_486, ⟨⟨-, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, linear_recurrence_eq_lem_844⟩, linear_recurrence_eq_lem_372⟩ := matrix_linear_exists_lem_378 l1 core_arithmetic_le_lem_2090 t0 m1 abelian_heights_eq_lem_2914 val_fld_5106 val_fld_4138 val_fld_3294 A1
    (((val_fld_5106 g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((matrix_linear_iff_of_det_lem_4 hu IsCoreArithmeticLtPred24 matrix_linear_prop_of_prime_lem_26).1 h1) ((matrix_linear_iff_of_det_lem_4 hu matrix_linear_prop_of_prime_lem_26 (matrix_linear_prop_lem_706 hu IsCoreArithmeticLtPred24)).1 h2)
    ((matrix_linear_iff_of_det_lem_4 hu (matrix_linear_eq_lem_2250 𝔲) IsCoreArithmeticLtPred24).1 h3)
  obtain ⟨𝔨, coreArithmeticDef_926⟩ := matrix_linear_exists_lem_996 hu h_step_hyp_8440
  have ci : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 v₀ s₀) (𝔨 ⊓ 𝔟) (h_step_hyp_8440 ⊓ h_ideal_hyp_32) := fun A => and_congr (coreArithmeticDef_926 A) (IsCoreArithmeticLtPred24 A)
  refine ⟨𝔨, val_fld_1400, linear_recurrence_eq_lem_486, ⟨⟨h1, h2, (matrix_linear_iff_of_det_lem_4 hu coreArithmeticDef_926 matrix_linear_prop_of_prime_lem_26).2 linear_recurrence_eq_lem_500, (matrix_linear_iff_of_det_lem_4 hu (matrix_linear_eq_lem_2250 val_fld_1400) ci).2 linear_recurrence_eq_lem_320⟩, fun T h => ?_⟩,
    fun hP => linear_recurrence_eq_lem_372 fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := linear_recurrence_eq_lem_844 _ (((core_arithmetic_eq_lem_23628 _ _ matrix_linear_prop_of_prime_lem_26).2.2 T h.1).2.1 h)
    rw [← ((core_arithmetic_eq_lem_23628 _ _ IsCoreArithmeticLtPred24).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have polynomial_rings_le_lem_1128 := (((val_fld_2816 g r _ pq').2.2.2 _ _ (artin_galois_eq_lem_822 hu coreArithmeticDef_926)).2.2 _ a2.1).2.1 a2
    have polynomial_rings_le_lem_1056 := matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at polynomial_rings_le_lem_1056
    exact ⟨T', a1, polynomial_rings_le_lem_1056 ▸ polynomial_rings_le_lem_1128, ((core_arithmetic_eq_lem_23628 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ x ∈ submoduleAbsDef_2 h_ideal_hyp_114, ∃ S, linearRecurrenceDef 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem (one_mem _) v₀ hs hA.2.1 matrix_linear_prop_of_prime_lem_26 ((submodule_abs_iff_lem_8 m1).1 hx)
      rw [(polynomial_rings_eq_lem_4406 rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at mvpoly_poly_eq_lem_1986
      exact ⟨S', mvpoly_poly_eq_lem_1986⟩
    obtain ⟨S, hS⟩ := matrix_det_ne_zero_of_lin_indep_lem_4 x hx
    obtain ⟨S', hS'⟩ := matrix_det_ne_zero_of_lin_indep_lem_4 y hy
    obtain ⟨Z, IsConvexMeasureExistsPred82, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (matrix_linear_eq_of_matrix_lem_1036 _ _) (matrix_linear_eq_of_matrix_lem_1036 _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).1 ((matrix_linear_eq_lem_6970 0 0 x y S S' m1 tendsto_sum_mem_lem_12 tendsto_sum_mem_lem_12).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ IsConvexMeasureExistsPred82

end OptimalSubvarieties.ArtinGaloisNs1838
