module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have h_step_hyp_62290 : ∀ z : ι → A.M.W, arithmeticAction A.M.W (matrixDef_274 ℚ e) z = fun k => z (e.symm k) := fun z =>
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) (fun k i h => by simp [matrixDef_274, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [h_step_hyp_62290] using hz
  · exact fun h => ⟨_, h, by simp [h_step_hyp_62290]⟩

theorem matrix_linear_iff_lem_502 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf]
  refine core_arithmetic_iff_lem_1006.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (matrix_linear_iff_of_matrix_lem.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (matrix_linear_eq_of_matrix_lem_370 (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem abs_lt_lem_270 {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := combinatoricsGraphDef_24 (Equiv.sumComm ι ι') X

theorem matrix_eq_lem_778 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 S' S :=
  submodule_iff_lem_212 fun _ => by rw [matrix_linear_iff_lem_1054]; exact and_comm

theorem combinatorics_graph_eq_of_matrix_lem_54 (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥) = matrix_linear_prop_lem_1388 S' S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t' t) ⊥ :=
  submodule_iff_lem_212 fun _ => by
    simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem matrix_eq_lem_688 {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) : A.ConvexMeasureNs104 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) :=
  convex_measure_eq_lem_690 hS (matrix_eq_lem_860 t convex_measure_eq_lem_6724)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem combinatorics_graph_prop_of_matrix_lem_32 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : IsAbsMatrixLePred a N) (hb : IsAbsMatrixLePred b N) (hc : IsAbsMatrixLePred c N) (he : IsAbsMatrixLePred e N) : IsAbsMatrixLePred (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem matrix_eq_lem_1934 : IsAbsMatrixLePred (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem matrix_abs_lt_lem_80 [DecidableEq ι] : IsAbsMatrixLePred (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrix_abs_le_lem_20 {g : Matrix κ ι ℚ} {N : ℝ} (hg : IsAbsMatrixLePred g N) (x : ℚ) : IsAbsMatrixLePred (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem matrix_exists_lem_298 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : IsAbsMatrixLePred g N) (h : N ≤ N') : IsAbsMatrixLePred g N' :=
  fun k i => (hg k i).trans h

theorem combinatorics_graph_le_of_matrix_lem_4 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : IsAbsMatrixLePred g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ IsAbsMatrixLePred g x := by
  obtain ⟨q, hq₀, h_dvd_hyp_110⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact h_dvd_hyp_110.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem log_abs_le_lem_126 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [coreArithmeticDef_2634]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem log_card_le_of_matrix_lem_4 (g : Matrix ι ι ℤ) : matrixLogPrimeDef g ≤ coreArithmeticDef_2634 (Fintype.card ι) := by
  classical
  rw [matrixLogPrimeDef, coreArithmeticDef_2634, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_le_of_matrix_lem_6 {g : Matrix κ ι ℚ} (hg : IsAbsMatrixLePred g 1) :
    Real.log (matrixMatrixDef_2 (matrixMatrixDef_140 g)) ≤ Real.log (matrixProdMatrixDef_6 g) := by
  have hd := matrix_lt_lem_60 g
  have le : matrixMatrixDef_2 (matrixMatrixDef_140 g) ≤ matrixProdMatrixDef_6 g := Finset.sup_le fun p _ => by
    have e : ((matrixMatrixDef_140 g p.1 p.2 : ℤ) : ℚ) = matrixProdMatrixDef_6 g * g p.1 p.2 := congrFun (congrFun (matrix_linear_eq_of_matrix_lem_1218 g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((matrixMatrixDef_140 g p.1 p.2 : ℤ) : ℚ)| ≤ matrixProdMatrixDef_6 g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (matrixMatrixDef_2 (matrixMatrixDef_140 g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : ConvexMeasureNs62 A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem card_le_of_matrix_lem_20 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : IsAbsMatrixLePred g 1) :
    d.matrixDef_868 S g ≤ coreArithmeticDef_2634 (Fintype.card ι) := by
  have hd : (matrixProdMatrixDef_6 g : ℚ) ≠ 0 := by exact_mod_cast (matrix_lt_lem_60 g).ne'
  have hs' : ((matrixProdMatrixDef_6 g : ℚ)⁻¹ • s) * matrixMatrixDef_262 ℚ (matrixMatrixDef_140 g) = 1 := by
    rw [matrix_linear_eq_of_matrix_lem_1218, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (matrixMatrixDef_140 g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (matrixMatrixDef_262 ℚ (matrixMatrixDef_140 g)).mulVec (fun i => (z i : ℚ)) = fun k => ((matrixMatrixDef_140 g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((matrixProdMatrixDef_6 g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have det_exists_lem_30 : card_eq_lem_12 (matrixMatrixDef_140 g) S = ⊥ := by rw [card_eq_lem_12, core_arithmetic_eq_of_matrix_lem_10 hs', inf_bot_eq]
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map g) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 g S, core_arithmetic_eq_of_matrix_lem_10 hs, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]
  have := d.IsAbsExistsPred156 (matrixMatrixDef_140 g) S hS inj
  have := log_card_le_of_matrix_lem_4 (matrixMatrixDef_140 g)
  have := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_6 hg) (ConvexMeasureNs826.matrix_le_lem_220 S)
  rw [ConvexMeasureNs62.matrixDef_868, ConvexMeasureNs62.convex_measure_eq_lem_7024, det_exists_lem_30, d.matrix_linear_eq_zero_lem_1686, hlg]
  linarith

theorem matrix_card_le_lem_20 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.ConvexMeasureNs104 X) :
    d.matrixDef_868 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  have cast : matrixMatrixDef_262 ℚ (matrixDef_212 ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [matrixDef_212, one_apply, eq_comm]
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ x : ι' → A.M.W, arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixDef_774]
  have det_exists_lem_30 : card_eq_lem_12 (matrixDef_212 ι ι') X = matrix_linear_prop_lem_1388 ⊥ (flat X) := submodule_iff_lem_212 fun x => by
    simp only [card_eq_lem_12, cast, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero, matrix_linear_exists_of_mvpoly_poly_lem_80]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, abs_lt_lem_270]
  have := d.cut X hX
  have := log_abs_le_lem_126 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.matrix_linear_eq_of_matrix_lem_1194 hX, ConvexMeasureNs62.convex_measure_eq_lem_7024, det_exists_lem_30, d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 (matrix_eq_lem_860 _ hX), d.matrix_linear_eq_zero_lem_1686,
    ← Fintype.card_sum]
  linarith

theorem combinatorics_graph_eq_of_matrix_lem_94 {X : A.M.Sub (ι ⊕ ι')} (hX : A.ConvexMeasureNs104 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.matrixDef_868 (swap X) (fromCols t' t) = d.matrixDef_868 X (fromCols t t') := by
  rw [← d.matrix_linear_eq_of_matrix_lem_244 (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem matrix_card_le_lem_12 [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.ConvexMeasureNs104 X) :
    d.matrixDef_868 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  rw [← combinatorics_graph_eq_of_matrix_lem_94 d hX, add_comm]
  exact matrix_card_le_lem_20 d (matrix_eq_lem_2464 _ hX)

theorem matrix_eq_lem_1942 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols t t') = d.matrixDef_868 S' t' -
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← combinatorics_graph_eq_of_matrix_lem_94 d (convex_measure_eq_lem_7706 hS hS'), matrix_eq_lem_778, d.matrix_eq_lem_1176 hS' hS t' t h, ← combinatorics_graph_eq_of_matrix_lem_54,
    combinatorics_graph_eq_of_matrix_lem_94 d (matrix_eq_lem_688 (convex_measure_eq_lem_7706 hS hS') _)]

theorem matrix_eq_zero_lem_34 [DecidableEq ι'] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.ConvexMeasureNs104 X → d.matrixDef_868 X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.matrix_linear_eq_zero_of_matrix_lem_46 hX (le_bot_iff.1 (submodule_matrix_iff_lem_4.2 (by rw [matrix_abs_lt_lem]; exact le_top)))
  have := d.matrix_eq_lem_1176 hS hS' (0 : Matrix Unit ι ℚ) 0
    ((submodule_matrix_iff_lem_4.2 (by rw [matrix_abs_lt_lem]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (convex_measure_eq_lem_7706 hS hS'), zero hS, matrix_abs_lt_lem, inf_top_eq] at this
  linarith

theorem matrix_eq_zero_lem_112 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← combinatorics_graph_eq_of_matrix_lem_94 d (convex_measure_eq_lem_7706 hS hS'), matrix_eq_lem_778, matrix_eq_zero_lem_34 d hS' hS]

theorem combinatorics_graph_eq_of_matrix_lem_88 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (p * g) ⊥ ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (g - 1) ⊥) :
    d.matrixDef_868 S (p * g) = d.matrixDef_868 S g + d.matrixDef_868 (S.map g : A.M.Sub ι) p := by
  have hK := matrix_eq_lem_688 hS (p * g)
  rw [← d.matrix_linear_eq_of_matrix_lem_1330 hS p g, d.matrix_linear_eq_of_matrix_lem_1066 hK h, d.matrix_eq_zero_lem_36 hK, add_zero]

theorem matrix_eq_lem_694 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t' : Matrix κ ι' ℚ) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.matrixDef_868 S' t' := by
  classical
  have := d.matrix_linear_eq_of_matrix_lem_1330 (convex_measure_eq_lem_7706 hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have det_exists_lem_30 : matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = matrix_linear_prop_lem_1388 S (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) :=
    submodule_iff_lem_212 fun x => by
      simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, and_assoc]
  have mvpoly_poly_coeff_eq_lem_106 : (matrix_linear_prop_lem_1388 S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, sup_eq_right]
    exact submodule_matrix_iff_lem_4.2 (by rw [matrix_abs_lt_lem]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, det_exists_lem_30, mvpoly_poly_coeff_eq_lem_106, matrix_eq_zero_lem_34 d hS hS',
    matrix_eq_zero_lem_34 d hS (matrix_eq_lem_688 hS' _), add_zero, zero_add] at this

theorem matrix_eq_lem_2692 (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) :
    d.matrixDef_868 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.matrixDef_868 S t := by
  classical
  have := d.matrix_linear_eq_of_matrix_lem_1330 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have mvpoly_poly_coeff_eq_lem_106 : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = matrix_linear_prop_lem_1388 (S.map t) ⊥ := submodule_iff_lem_212 fun y => by
    simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_eq_lem_2080, matrix_eq_zero_lem_84]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', abs_lt_lem_270]⟩
  have witt_subspace_eq_zero_lem_174 : d.matrixDef_868 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.matrix_linear_eq_zero_of_matrix_lem_46 (matrix_eq_lem_688 hS t) <| le_bot_iff.1 <| submodule_matrix_iff_lem_4.2 fun x hx => by
      rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_2080, matrix_eq_zero_lem_84, submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, witt_subspace_eq_zero_lem_174, mvpoly_poly_coeff_eq_lem_106,
    matrix_eq_zero_lem_112 d (matrix_eq_lem_2464 t hS) convex_measure_eq_lem_6724] at this
  linarith

end CoreArithmeticNs2276
end PlacedTensorLiouville
