module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLinearIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev wittSubspaceDef_454 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev prod_eq_lem_8 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem core_arithmetic_eq_of_matrix_lem_650 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥) :
    (matrix_linear_prop_lem_1388 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) S').map (wittSubspaceDef_454 (-g)) = matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, arithmeticAction A.M.W t' b = arithmeticAction A.M.W t (arithmeticAction A.M.W g b) := fun b hb => by
    have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (h₂ hb))
    rwa [matrix_eq_lem_788, core_arithmetic_eq_lem_24950, sub_eq_zero] at this
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_1444, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84,
    polynomial_rings_eq_lem_5172, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change arithmeticAction A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + arithmeticAction A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change arithmeticAction A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem card_le_of_matrix_lem_18 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : IsAbsMatrixLePred g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_868 S t + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := convex_measure_eq_lem_7706 (matrix_eq_lem_688 hS t) hS'
  have plus := d.matrix_eq_lem_1176 hS hS' t t' h₃.le
  have h_eq_hyp_2238 := matrix_eq_lem_1942 d hS hS' t t' h₃.ge
  have cut := matrix_card_le_lem_20 d (matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * wittSubspaceDef_454 (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := combinatorics_graph_eq_of_matrix_lem_88 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := wittSubspaceDef_454 (-g)) fun x hx => by
    have h₀ := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2)
    rw [snd, matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add] at h₀
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_248, matrix_eq_lem_1444, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have IsAbsExistsPred156 := card_le_of_matrix_lem_20 d hK (g := wittSubspaceDef_454 (-g)) (s := wittSubspaceDef_454 g)
    (by simp [fromBlocks_multiply])
    (combinatorics_graph_prop_of_matrix_lem_32 matrix_abs_lt_lem_80 (fun k i => by simpa using hg k i) matrix_eq_lem_1934 matrix_abs_lt_lem_80)
  rw [snd, matrix_eq_zero_lem_34 d (matrix_eq_lem_688 hS t) hS', core_arithmetic_eq_of_matrix_lem_650 h₁ h₂] at mul
  rw [Fintype.card_sum] at IsAbsExistsPred156
  linarith

theorem prod_eq_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : IsAbsMatrixLePred g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log N +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, h_step_hyp_16150, hgx⟩ := combinatorics_graph_le_of_matrix_lem_4 hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := card_le_of_matrix_lem_18 d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (matrix_exists_lem_298 (matrix_abs_le_lem_20 hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((core_arithmetic_le_lem_4274 _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [matrix_linear_eq_of_matrix_lem_842 hx.ne'.isUnit, h₃])
  rw [d.matrix_linear_eq_of_matrix_lem_562 hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' h_step_hyp_16150) (ConvexMeasureNs826.matrix_le_lem_220 (M := A.M) (S.map t))
  have := combinatorics_graph_le_lem_294 (Fintype.card ι + Fintype.card ι')
  linarith

theorem det_eq_lem_342 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixDef_868 S t₁ + d.matrixDef_868 S' t₂ - coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := matrix_eq_lem_688 hS' t₂
  have combinatorics_graph_eq_lem_462 : (matrix_linear_prop_lem_1388 S S').map (fromBlocks t₁ t₃ 0 t₂) = matrix_linear_prop_lem_1388 ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨submodule_iff_lem_4 _, submodule_iff_lem_4 _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ submodule_iff_lem_4 _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arithmeticAction A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ submodule_iff_lem_4 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [matrix_eq_lem_1444, matrix_eq_zero_lem_84, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, abs_lt_lem_270]
  have det_exists_lem_30 : matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥) :=
    submodule_iff_lem_212 fun x => by
      simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, and_assoc]
  have top : d.matrixDef_868 (matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← matrix_eq_lem_2692 d (κ' := κ') (convex_measure_eq_lem_7706 hS hK) (fromCols t₁ t₃)]
    refine d.matrix_linear_eq_of_matrix_lem_1066 (convex_measure_eq_lem_7706 hS hK) fun x hx => ?_
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, matrix_eq_lem_1444, matrix_eq_lem_2080, matrix_eq_lem_122, matrix_eq_zero_lem_84, matrix_eq_zero_lem_84,
      submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (matrix_linear_iff_lem_678.1 hx).2.2), add_zero, sub_self]
  have mul := d.matrix_linear_eq_of_matrix_lem_1330 (convex_measure_eq_lem_7706 hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matrix_eq_lem_1176 hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := matrix_card_le_lem_12 d (matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [det_exists_lem_30, top, combinatorics_graph_eq_lem_462, matrix_eq_zero_lem_34 d convex_measure_eq_lem_3958 convex_measure_eq_lem_3958, matrix_eq_lem_694 d hS hS'] at mul
  linarith

theorem core_arithmetic_eq_of_matrix_lem_690 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥).map (prod_eq_lem_8 ι ι' x) =
      matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * prod_eq_lem_8 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← submodule_matrix_abs_lt_lem, submodule_matrix_eq_lem_14, matrix_eq_lem_878, matrix_linear_eq_of_matrix_lem_842 hx.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem,
    CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t (x • t')) ≤ d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t t') +
      ConvexMeasureNs826.matrixLinearDef_900 S' * Real.log |(x : ℝ)| + coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hS') (fromCols t t')
  have plus := d.matrix_eq_lem_1176 hS hS' t t' h
  have h_eq_hyp_2660 := d.matrix_eq_lem_1176 hS hS' t (x • t') ((core_arithmetic_le_lem_4274 _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * prod_eq_lem_8 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := combinatorics_graph_eq_of_matrix_lem_88 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := prod_eq_lem_8 ι ι' x⁻¹) fun y hy => by
    have h₀ := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hy.2)
    rw [snd, convex_measure_eq_lem_5700, matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_248, matrix_eq_lem_1444, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := core_arithmetic_eq_of_matrix_lem_690 (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have IsAbsExistsPred156 := card_le_of_matrix_lem_20 d hK (g := prod_eq_lem_8 ι ι' x⁻¹) (s := prod_eq_lem_8 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (combinatorics_graph_prop_of_matrix_lem_32 matrix_abs_lt_lem_80 matrix_eq_lem_1934 matrix_eq_lem_1934 (matrix_exists_lem_298 (matrix_abs_le_lem_20 matrix_abs_lt_lem_80 _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have log_le_lem_776 : ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) ((matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ ConvexMeasureNs826.matrixLinearDef_900 S' := ConvexMeasureNs826.core_arithmetic_le_lem_1328 <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right log_le_lem_776 (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.matrix_linear_eq_of_matrix_lem_562 hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at IsAbsExistsPred156
  linarith

theorem log_abs_eq_lem_6 [DecidableEq ι] [DecidableEq ι'] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {x : ℚ} (hx : x ≠ 0) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (prod_eq_lem_8 ι ι' x) =
      ConvexMeasureNs826.matrixLinearDef_900 S' * Real.log |(x : ℝ)| := by
  rw [d.matrix_eq_lem_2146 hS hS', d.matrix_linear_eq_of_matrix_lem_562 hS' _ hx, d.matrix_eq_zero_lem_36 hS, d.matrix_eq_zero_lem_36 hS', CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add, zero_add]

theorem matrix_eq_lem_1224 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t (x • t')) +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t t') +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have matrix_linear_mem_lem_64 := d.matrix_linear_eq_of_matrix_lem_1330 (convex_measure_eq_lem_7706 hS hS') (fromCols t t') (prod_eq_lem_8 ι ι' x)
  have mvpoly_poly_sum_eq_zero_lem_14 := d.matrix_linear_eq_of_matrix_lem_1330 (matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (prod_eq_lem_8 ι ι' x)
  have det_exists_lem_30 : (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥) ⊓
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = matrix_linear_prop_lem_1388 ⊥ (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) :=
    submodule_iff_lem_212 fun y => by
      simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, add_zero, convex_measure_eq_lem_5700]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at matrix_linear_mem_lem_64 mvpoly_poly_sum_eq_zero_lem_14
  rw [matrix_eq_lem_878, matrix_linear_eq_of_matrix_lem_842 hx.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, log_abs_eq_lem_6 d hS hS' hx] at matrix_linear_mem_lem_64
  rw [det_exists_lem_30, core_arithmetic_eq_of_matrix_lem_690 t t' hx, log_abs_eq_lem_6 d convex_measure_eq_lem_6724 (matrix_eq_lem_688 hS' t') hx] at mvpoly_poly_sum_eq_zero_lem_14
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t' S'] at matrix_linear_mem_lem_64
  linarith

end CoreArithmeticNs2276
end PlacedTensorLiouville
