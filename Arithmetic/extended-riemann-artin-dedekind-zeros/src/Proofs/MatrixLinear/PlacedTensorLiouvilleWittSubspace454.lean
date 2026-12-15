module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev wittSubspaceDef_454 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev prod_eq_lem_8 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem matrix_linear_eq_of_matrix_lem_1094 [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    wittSubspaceDef_454 g * wittSubspaceDef_454 (-g) = 1 := by
  simp [wittSubspaceDef_454, fromBlocks_multiply, ← fromBlocks_one]

private theorem matrix_linear_eq_lem_11760 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    prod_eq_lem_8 ι ι' x * prod_eq_lem_8 ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem matrix_linear_eq_of_matrix_lem_1414 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * prod_eq_lem_8 ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem matrix_linear_eq_lem_12914 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (matrix_linear_prop_lem_1388 S S').map (prod_eq_lem_8 ι ι' x) = matrix_linear_prop_lem_1388 S S' := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_878, matrix_linear_eq_of_matrix_lem_842 hx.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_matrix_lem_650 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥) :
    (matrix_linear_prop_lem_1388 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) S').map (wittSubspaceDef_454 (-g)) =
      matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, arithmeticAction A.M.W g v ∈ S.1 := fun v core_arithmetic_eq_lem_15176 => h₁ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have ht : ∀ v ∈ S'.1, arithmeticAction A.M.W t' v = arithmeticAction A.M.W t (arithmeticAction A.M.W g v) := fun v core_arithmetic_eq_lem_15176 => by
    have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (h₂ core_arithmetic_eq_lem_15176))
    rwa [matrix_eq_lem_788, core_arithmetic_eq_lem_24950, sub_eq_zero] at this
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (by simpa using matrix_linear_eq_of_matrix_lem_1094 (-g)) (matrix_linear_eq_of_matrix_lem_1094 g)]
  refine submodule_iff_lem_212 fun z => ?_
  simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_1444, matrix_eq_lem_122, core_arithmetic_eq_lem_248,
    matrix_eq_zero_lem_84, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, core_arithmetic_eq_lem_15176⟩
    have h := S.1.sub_mem hu (hg _ core_arithmetic_eq_lem_15176)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, core_arithmetic_eq_lem_15176⟩, by rwa [ht _ core_arithmetic_eq_lem_15176, ← map_add]⟩
  · rintro ⟨⟨hu, core_arithmetic_eq_lem_15176⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ core_arithmetic_eq_lem_15176), by rwa [map_add, ← ht _ core_arithmetic_eq_lem_15176]⟩, core_arithmetic_eq_lem_15176⟩

theorem card_le_of_matrix_lem_18 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : IsAbsMatrixLePred g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_868 S t + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := matrix_eq_lem_688 hS t
  have h_step_hyp_52528 := convex_measure_eq_lem_7706 hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * wittSubspaceDef_454 (-g) = fromCols 0 1 := by
    simp [wittSubspaceDef_454, fromCols_mul_fromBlocks]
  have hfix := combinatorics_graph_eq_of_matrix_lem_88 d h_step_hyp_52528 (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := wittSubspaceDef_454 (-g)) (by
      rw [hp]
      intro z hz
      rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, core_arithmetic_eq_lem_248] at hz
      rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_248, matrix_eq_lem_1444, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, core_arithmetic_eq_of_matrix_lem_650 h₁ h₂, matrix_eq_zero_lem_34 d hK hS'] at hfix
  have h_step_hyp_6472 := card_le_of_matrix_lem_20 d h_step_hyp_52528 (matrix_linear_eq_of_matrix_lem_1094 g)
    (combinatorics_graph_prop_of_matrix_lem_32 matrix_abs_lt_lem_80 (fun k i => by simpa using hg k i) matrix_eq_lem_1934 matrix_abs_lt_lem_80)
  have h_step_hyp_15458 := d.matrix_eq_lem_1176 hS hS' t t' h₃.le
  have h_step_hyp_5820 := matrix_eq_lem_1942 d hS hS' t t' h₃.ge
  have hfst := matrix_card_le_lem_20 d (matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at h_step_hyp_6472
  linarith

theorem prod_eq_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : IsAbsMatrixLePred g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log N +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, h_step_hyp_16150, hgx⟩ := combinatorics_graph_le_of_matrix_lem_4 hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : IsAbsMatrixLePred (x⁻¹ • g) 1 := matrix_exists_lem_298 (matrix_abs_le_lem_20 hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := card_le_of_matrix_lem_18 d hS hS' (t := x • t) hg₁
    (by rwa [matrix_linear_eq_of_matrix_lem_842 (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [matrix_linear_eq_of_matrix_lem_842 hx0.ne'.isUnit])
  rw [d.matrix_linear_eq_of_matrix_lem_562 hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR h_step_hyp_16150) (ConvexMeasureNs826.matrix_le_lem_220 (M := A.M) (S.map t))
  linarith [combinatorics_graph_le_lem_294 (Fintype.card ι + Fintype.card ι')]

theorem det_eq_lem_342 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixDef_868 S t₁ + d.matrixDef_868 S' t₂ - coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := matrix_eq_lem_688 hS' t₂
  have hSK := convex_measure_eq_lem_7706 hS hK₂
  have det_exists_lem_30 : matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥) := submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, and_assoc]
  have h_le_hyp_286 : (matrix_linear_prop_lem_1388 S S').map (fromBlocks t₁ t₃ 0 t₂) = matrix_linear_prop_lem_1388 (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine submodule_iff_lem_212 fun y => ⟨fun _ => ⟨submodule_iff_lem_4 _, submodule_iff_lem_4 _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, artin_galois_le_lem_2990⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact submodule_iff_lem_4 _
    obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ : (fun k => y (.inl k)) - arithmeticAction A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact submodule_iff_lem_4 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [matrix_eq_lem_1444, matrix_eq_zero_lem_84, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
  have hmul := d.matrix_linear_eq_of_matrix_lem_1330 (convex_measure_eq_lem_7706 hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [matrix_eq_lem_694 d hS hS', det_exists_lem_30, h_le_hyp_286, matrix_eq_zero_lem_34 d convex_measure_eq_lem_3958 convex_measure_eq_lem_3958] at hmul
  have hcong : d.matrixDef_868 (matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.matrix_linear_eq_of_matrix_lem_1066 hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      matrix_eq_lem_2692 d hSK]
    intro z hz
    rw [matrix_linear_iff_lem_678, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2] at hz
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, matrix_eq_lem_1444, matrix_eq_lem_2080, matrix_eq_lem_122]
    funext k
    cases k <;> simp [matrix_eq_zero_lem_84, hz.2.2]
  have h_step_hyp_15458 := d.matrix_eq_lem_1176 hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := matrix_card_le_lem_12 d (matrix_eq_lem_688 hSK (fromCols t₁ t₃))
  linarith

theorem core_arithmetic_eq_of_matrix_lem_690 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥).map (prod_eq_lem_8 ι ι' x) =
      matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥ := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_linear_eq_lem_11760 hx) (by simpa using matrix_linear_eq_lem_11760 (inv_ne_zero hx))]
  refine submodule_iff_lem_212 fun z => ?_
  simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_1444, matrix_eq_lem_122, core_arithmetic_eq_lem_248,
    matrix_eq_zero_lem_84, convex_measure_eq_lem_5700, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t (x • t')) ≤ d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t t') +
      ConvexMeasureNs826.matrixLinearDef_900 S' * Real.log |(x : ℝ)| + coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := convex_measure_eq_lem_7706 hS hS'
  have hinv : IsAbsMatrixLePred (prod_eq_lem_8 ι ι' x⁻¹) 1 := combinatorics_graph_prop_of_matrix_lem_32 matrix_abs_lt_lem_80 matrix_eq_lem_1934 matrix_eq_lem_1934
    (matrix_exists_lem_298 (matrix_abs_le_lem_20 matrix_abs_lt_lem_80 x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := matrix_eq_lem_688 hX (fromCols t (x • t'))
  have e := d.matrix_linear_eq_of_matrix_lem_1330 hK (prod_eq_lem_8 ι ι' x⁻¹) (prod_eq_lem_8 ι ι' x)
  rw [(by simpa using matrix_linear_eq_lem_11760 (inv_ne_zero hx0) : prod_eq_lem_8 ι ι' x⁻¹ * prod_eq_lem_8 ι ι' x = 1),
    d.matrix_eq_zero_lem_36 hK, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, d.matrix_linear_eq_zero_of_matrix_lem_46 convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _)] at e
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := card_le_of_matrix_lem_20 d (matrix_eq_lem_2464 (prod_eq_lem_8 ι ι' x) hK) (matrix_linear_eq_lem_11760 hx0) hinv
  have hmul := d.matrix_linear_eq_of_matrix_lem_1330 hX (fromCols t t') (prod_eq_lem_8 ι ι' x)
  rw [matrix_linear_eq_of_matrix_lem_1414, matrix_linear_eq_lem_12914 hx0, prod_eq_lem_8, d.matrix_eq_lem_2146 hS hS', d.matrix_eq_zero_lem_36 hS,
    d.matrix_linear_eq_of_matrix_lem_562 hS' _ hx0, d.matrix_eq_zero_lem_36 hS',
    CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at polynomial_rings_le_of_mvpoly_poly_lem_152
  linarith

theorem log_abs_eq_lem_6 [DecidableEq ι] [DecidableEq ι'] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {x : ℚ}
    (hx : x ≠ 0) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (prod_eq_lem_8 ι ι' x) =
      ConvexMeasureNs826.matrixLinearDef_900 S' * Real.log |(x : ℝ)| := by
  rw [prod_eq_lem_8, d.matrix_eq_lem_2146 hS hS', d.matrix_eq_zero_lem_36 hS, d.matrix_linear_eq_of_matrix_lem_562 hS' _ hx, d.matrix_eq_zero_lem_36 hS', CoreArithmeticNs170.Sub.matrix_eq_lem,
    zero_add, zero_add]

theorem matrix_eq_lem_1224 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t (x • t')) +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t t') +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := convex_measure_eq_lem_7706 hS hS'
  have h1 := d.matrix_linear_eq_of_matrix_lem_1330 hX (fromCols t t') (prod_eq_lem_8 ι ι' x)
  rw [matrix_linear_eq_of_matrix_lem_1414, matrix_linear_eq_lem_12914 hx, log_abs_eq_lem_6 d hS hS' hx] at h1
  have det_exists_lem_30 : matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (x • t')) ⊥ ⊓
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        matrix_linear_prop_lem_1388 (⊥ : A.M.Sub ι) (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) := by
    refine submodule_iff_lem_212 fun z => ?_
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, convex_measure_eq_lem_5700,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, core_arithmetic_eq_lem_15176⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, core_arithmetic_eq_lem_15176, h0⟩
      simp_all
  have h2 := d.matrix_linear_eq_of_matrix_lem_1330 (matrix_eq_lem_688 hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (prod_eq_lem_8 ι ι' x)
  rw [matrix_linear_eq_of_matrix_lem_1414, smul_zero, det_exists_lem_30, core_arithmetic_eq_of_matrix_lem_690 t t' hx,
    log_abs_eq_lem_6 d convex_measure_eq_lem_6724 (matrix_eq_lem_688 hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := A.M) t' S'
end CoreArithmeticNs2276
end PlacedTensorLiouville
