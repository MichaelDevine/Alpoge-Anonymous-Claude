module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSumPart4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

noncomputable def euclidDef_2 (l : CoreArithmeticNs2748) : EuclideanPlaneR2 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace CoreArithmeticNs1708

variable {m : ℕ}

def tensorLiouvilleDef_98 (m : ℕ) (e b : Bool) : CoreArithmeticNs2422 m := IsMatrixCoeffMatrixEqZeroPred m (!b) (e != b)

def prod_eq_lem_8 (m : ℕ) (A : Type) [DecidableEq A] : (CoreArithmeticNs2422 m → Bool → A) → ℚ :=
  log_card_sum_eq_lem_8 (tensorLiouvilleDef_98 m) fun _ => A

def combinatorics_graph_lt_lem_2 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (CoreArithmeticNs2422 m → (TensorLiouvilleTellNs (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorKronecker (push coreArithmeticDef_1678 (polynomial_rings_exists_of_prime_lem (2 * m) A)) (prod_eq_lem_8 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem log_card_eq_lem_28 [Nonempty A] (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) :
    F.val (core_arithmetic_eq_lem_4396 (prod_eq_lem_8 m A) id) = coreArithmeticDef_1420 F.d * Real.log (Fintype.card A) := by
  simp [prod_eq_lem_8, F.log_card_sum_eq_lem_8, Fintype.sum_bool, tensorLiouvilleDef_98, coreArithmeticDef_1420, add_mul]

theorem log_card_le_lem_20 [Nonempty A] {g : ℕ} (F : LogPlacedTensorCost P) (y : TensorLiouvilleTellNs g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (core_arithmetic_eq_lem_4396 (polynomial_rings_exists_of_prime_lem g A) y) := by
  have h :=
    F.log_card_sum_eq_lem_8 (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : TensorLiouvilleTellNs g)) (fun _ => A) y
  exact h.symm.trans_le <| F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun (v : TensorLiouvilleTellNs g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem tensor_liouville_eq_lem_68 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (coreArithmeticDef_968 (coreArithmeticDef_1678 (i, false, j))) (coreArithmeticDef_968 (coreArithmeticDef_1678 (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, coreArithmeticDef_968, coreArithmeticDef_1678, Real.dist_eq] <;> field_simp <;> norm_num

theorem tensor_liouville_eq_lem_730 (hm : 0 < m) (a b : Bool) :
    dist (coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m a b)) (coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, coreArithmeticDef_968, IsMatrixCoeffMatrixEqZeroPred, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem log_card_le_lem_2 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (combinatorics_graph_lt_lem_2 m A B) id) := by
  have hl : polynomial_rings_exists_of_prime_lem (2 * m) A ≠ 0 := fun h => by
    simpa [polynomial_rings_exists_of_prime_lem] using congrFun h fun _ => Classical.arbitrary A
  have hd : prod_eq_lem_8 m B ≠ 0 := fun h => by
    simpa [prod_eq_lem_8, log_card_sum_eq_lem_8] using congrFun h fun _ _ => Classical.arbitrary B
  rw [combinatorics_graph_lt_lem_2, (F.tensorLiouvilleDef_10 coreArithmeticDef_968).mul _ _ _ (core_arithmetic_ne_zero_lem_100 hl coreArithmeticDef_1678) hd, LogPlacedTensorCost.push', log_card_eq_lem_28]
  refine add_le_add ((le_of_eq ?_).trans (log_card_le_lem_20 _ _)) (le_of_eq ?_)
  · simp [F.prop_fld_1792, tensor_liouville_eq_lem_68 hm]
    ring
  · have h1 := tensor_liouville_eq_lem_730 hm true true
    have h2 := tensor_liouville_eq_lem_730 hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [coreArithmeticDef_1420, LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem matrix_eq_lem_1502 [Nonempty Q] (D : (CoreArithmeticNs2748 → Q) → ℚ) :
    ∃ D' : (CoreArithmeticNs2748 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : LogPlacedTensorCost P) (y : CoreArithmeticNs2748 → P), F.val (core_arithmetic_eq_lem_4396 D' y) = F.val (core_arithmetic_eq_lem_4396 D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.tensor_liouville_le_lem_6 _)
    have := F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (S := (fun _ => 1 : (CoreArithmeticNs2748 → Q) → ℚ))
      (T := core_arithmetic_prop_lem_1934 (A := Unit) (univ : Finset CoreArithmeticNs2748)) (fun _ _ => ()) fun x => by simp [core_arithmetic_prop_lem_1934]) y
    rw [F.tensor_liouville_prop_lem_2] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := core_arithmetic_lt_lem_66 D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def card_le_lem_4 (m : ℕ) (D : (CoreArithmeticNs2748 → Q) → ℚ) : (CoreArithmeticNs2422 m → Σ _ : ConvexMeasureIncNs (2 * m), CoreArithmeticNs2748 → Q) → ℚ :=
  sum_eq_of_has_deriv_lem (X := fun (_ : ConvexMeasureIncNs (2 * m)) (_ : CoreArithmeticNs2422 m) => CoreArithmeticNs2748 → Q) fun α => push (target α) D

theorem tensor_liouville_ne_zero_lem_18 {D : (CoreArithmeticNs2748 → Q) → ℚ} (h : Integral D) : Integral (card_le_lem_4 m D) := by
  exact Integral.sum_eq_of_has_deriv_lem fun α => h.push (target α)

theorem tensor_liouville_ne_zero_lem_4 (hm : 0 < m) {D : (CoreArithmeticNs2748 → Q) → ℚ} (h : D ≠ 0) : card_le_lem_4 m D ≠ 0 := by
  have α : ConvexMeasureIncNs (2 * m) := fun _ => ⟨0, by omega⟩
  exact (CoreArithmeticNs1646.sum_eq_lem_510 _ α).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_100 h _)

theorem tensor_liouville_le_lem_144 (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (D : (CoreArithmeticNs2748 → Q) → ℚ) (α : ConvexMeasureIncNs (2 * m)) :
    F.val (core_arithmetic_eq_lem_4396 D (target α)) ≤ F.val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.tensor_liouville_le_lem_38 (fun α : ConvexMeasureIncNs (2 * m) => push (target α) D) id α)

theorem tensor_liouville_eq_lem_898 (hm : 0 < m) (α : ConvexMeasureIncNs (2 * m)) (l : CoreArithmeticNs2748) :
    coreArithmeticDef_968 (target α l) = euclidDef_2 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [coreArithmeticDef_968, target, euclidDef_2, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def IsAbsIffPred6 (m : ℕ) : Finset (CoreArithmeticNs2422 m × CoreArithmeticNs2422 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (IsMatrixCoeffMatrixEqZeroPred m a b, IsMatrixCoeffMatrixEqZeroPred m (!a) (!b))}

noncomputable def IsTensorLiouvilleLtPred6 (e : CoreArithmeticNs2422 m × CoreArithmeticNs2422 m) : ℝ := dist (coreArithmeticDef_968 e.1) (coreArithmeticDef_968 e.2)

theorem tensor_liouville_ne_zero_lem_46 (hm : 0 < m) : ∀ e ∈ IsAbsIffPred6 m, 0 < IsTensorLiouvilleLtPred6 e := by
  intro e he
  simp only [IsAbsIffPred6, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : EuclideanPlaneR2 => v i) h
  simp [coreArithmeticDef_968, hm.ne'] at this
  exact_mod_cast this

theorem core_arithmetic_ne_zero_lem_218 (hm : 0 < m) : (IsAbsIffPred6 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [IsAbsIffPred6, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [IsMatrixCoeffMatrixEqZeroPred, Fin.ext_iff] at this <;> omega

theorem tensor_liouville_prop_lem_210 (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ IsAbsIffPred6 m, F.d e.1 e.2 ≤ s * IsTensorLiouvilleLtPred6 e) :
    IsCoreArithmeticNePred (F.tensorLiouvilleDef_6 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.tensor_liouville_eq_zero_lem_36]
  · exact h (p, q) (by simpa [IsAbsIffPred6, he] using hpq)

theorem witt_subspace_prop_lem_4 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CoreArithmeticNs2748 → Q) → ℚ),
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (expDef_2 (IsAbsIffPred6 m) IsTensorLiouvilleLtPred6 u) id) ≤ u + c := by
  set K := ∑ v : CoreArithmeticNs2422 m, dist (coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m false false)) (coreArithmeticDef_968 v)
  set L := ∑ e ∈ IsAbsIffPred6 m, IsTensorLiouvilleLtPred6 e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have h_le_hyp_4022 : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (ConvexMeasureIncNs (2 * m)))
  have hO := Real.log_natCast_nonneg (IsAbsIffPred6 m).card
  refine ⟨K * Real.log (Fintype.card (ConvexMeasureIncNs (2 * m))) + L + K * Real.log (IsAbsIffPred6 m).card,
    fun F => ?_⟩
  have hg : (F.tensorLiouvilleDef_10 coreArithmeticDef_968).g id ≤ K :=
    ((F.tensorLiouvilleDef_10 coreArithmeticDef_968).sum_le_lem_1246 id (IsMatrixCoeffMatrixEqZeroPred m false false)).trans (le_of_eq (by simp [F.prop_fld_1792, K]))
  have h_step_hyp_29270 := mul_nonneg hK0 hO
  have h_step_hyp_52528 := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : ConvexMeasureIncNs (2 * m),
        (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (push (target α) D) id) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) := fun α => by
      rw [LogPlacedTensorCost.push', LogPlacedTensorCost.tensor_liouville_eq_lem_760]
      simp only [Function.comp_def, id_eq, tensor_liouville_eq_lem_898 hm]
      exact (F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 D euclidDef_2) _).le
    have h1 := (F.tensorLiouvilleDef_10 coreArithmeticDef_968).log_card_le_lem_12 _ id (F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 D euclidDef_2)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [card_le_lem_4]
    linarith
  · have h2 := (F.tensorLiouvilleDef_10 coreArithmeticDef_968).log_le_lem_6 hu h_le_hyp_4022 (E := IsAbsIffPred6 m) (len := IsTensorLiouvilleLtPred6) fun e he =>
      ⟨tensor_liouville_ne_zero_lem_46 hm e he, Finset.single_le_sum (f := IsTensorLiouvilleLtPred6) (fun _ _ => dist_nonneg) he,
        by simp [F.prop_fld_1792, IsTensorLiouvilleLtPred6]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end CoreArithmeticNs1708

end PlacedTensorLiouville
