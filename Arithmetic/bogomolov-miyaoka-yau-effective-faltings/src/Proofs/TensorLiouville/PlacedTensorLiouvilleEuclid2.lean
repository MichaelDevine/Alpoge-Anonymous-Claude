module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSumPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

noncomputable def euclidDef_2 (l : CoreArithmeticNs2748) : EuclideanPlaneR2 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace CoreArithmeticNs1708

variable {m : ℕ}

def tensorLiouvilleDef_98 (m : ℕ) (e b : Bool) : CoreArithmeticNs2422 m := IsMatrixCoeffMatrixEqZeroPred m (!b) (e != b)

def prod_eq_lem_8 (m : ℕ) (A : Type) [DecidableEq A] : (CoreArithmeticNs2422 m → Bool → A) → ℚ := log_card_sum_eq_lem_8 (tensorLiouvilleDef_98 m) fun _ => A

def combinatorics_graph_lt_lem_2 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (CoreArithmeticNs2422 m → (TensorLiouvilleTellNs (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorKronecker (push coreArithmeticDef_1678 (polynomial_rings_exists_of_prime_lem (2 * m) A)) (prod_eq_lem_8 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem log_card_eq_lem_28 [Nonempty A] (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) :
    F.val (core_arithmetic_eq_lem_4396 (prod_eq_lem_8 m A) id) = coreArithmeticDef_1420 F.d * Real.log (Fintype.card A) := by
  rw [prod_eq_lem_8, F.log_card_sum_eq_lem_8]
  simp only [Fintype.sum_bool, tensorLiouvilleDef_98, coreArithmeticDef_1420, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem log_card_le_lem_20 [Nonempty A] {g : ℕ} (F : LogPlacedTensorCost P) (y : TensorLiouvilleTellNs g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (core_arithmetic_eq_lem_4396 (polynomial_rings_exists_of_prime_lem g A) y) := by
  rw [← F.log_card_sum_eq_lem_8 (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : TensorLiouvilleTellNs g)) (fun _ => A) y]
  refine F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [log_card_sum_eq_lem_8, polynomial_rings_exists_of_prime_lem, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem tensor_liouville_eq_lem_68 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (coreArithmeticDef_968 (coreArithmeticDef_1678 (i, false, j))) (coreArithmeticDef_968 (coreArithmeticDef_1678 (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [coreArithmeticDef_968, coreArithmeticDef_1678, Real.dist_eq] <;> field_simp <;> ring

theorem tensor_liouville_eq_lem_730 (hm : 0 < m) (a b : Bool) :
    dist (coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m a b)) (coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [coreArithmeticDef_968, IsMatrixCoeffMatrixEqZeroPred, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem log_card_le_lem_2 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (combinatorics_graph_lt_lem_2 m A B) id) := by
  have h1 : polynomial_rings_exists_of_prime_lem (2 * m) A ≠ 0 := fun h => by
    simpa [polynomial_rings_exists_of_prime_lem] using congrFun h fun _ => Classical.arbitrary A
  have h2 : prod_eq_lem_8 m B ≠ 0 := fun h => by
    simpa [prod_eq_lem_8, log_card_sum_eq_lem_8] using congrFun h fun _ _ => Classical.arbitrary B
  rw [combinatorics_graph_lt_lem_2, LogPlacedTensorCost.mul _ _ _ _ (core_arithmetic_ne_zero_lem_100 h1 _) h2, log_card_eq_lem_28, LogPlacedTensorCost.push']
  refine add_le_add (le_trans (le_of_eq ?_) (log_card_le_lem_20 _ _)) (le_of_eq ?_)
  · simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, Function.comp, id, tensor_liouville_eq_lem_68 hm]
    simp
    ring
  · have h3 := tensor_liouville_eq_lem_730 hm true true
    have h4 := tensor_liouville_eq_lem_730 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [coreArithmeticDef_1420, LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem matrix_eq_lem_1502 [Nonempty Q] (D : (CoreArithmeticNs2748 → Q) → ℚ) : ∃ D' : (CoreArithmeticNs2748 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : LogPlacedTensorCost P) (y : CoreArithmeticNs2748 → P), F.val (core_arithmetic_eq_lem_4396 D' y) = F.val (core_arithmetic_eq_lem_4396 D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.tensor_liouville_le_lem_6 _)
    have h := F.tensor_liouville_le_lem_2 (S := fun _ : CoreArithmeticNs2748 → Q => 1) (T := core_arithmetic_prop_lem_1934 (A := Unit) univ)
      (TensorRestricts.sub' (fun _ _ => ()) fun _ => by simp [core_arithmetic_prop_lem_1934]) y
    simpa [F.tensor_liouville_prop_lem_2] using h
  · obtain ⟨q, hq, hint⟩ := core_arithmetic_lt_lem_66 D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def card_le_lem_4 (m : ℕ) (D : (CoreArithmeticNs2748 → Q) → ℚ) : (CoreArithmeticNs2422 m → Σ _ : ConvexMeasureIncNs (2 * m), CoreArithmeticNs2748 → Q) → ℚ :=
  sum_eq_of_has_deriv_lem (X := fun (_ : ConvexMeasureIncNs (2 * m)) (_ : CoreArithmeticNs2422 m) => CoreArithmeticNs2748 → Q) fun α => push (target α) D

theorem tensor_liouville_ne_zero_lem_18 {D : (CoreArithmeticNs2748 → Q) → ℚ} (h : Integral D) : Integral (card_le_lem_4 m D) :=
  Integral.sum_eq_of_has_deriv_lem fun _ => h.push _

theorem tensor_liouville_ne_zero_lem_4 (hm : 0 < m) {D : (CoreArithmeticNs2748 → Q) → ℚ} (h : D ≠ 0) : card_le_lem_4 m D ≠ 0 :=
  (CoreArithmeticNs1646.sum_eq_lem_510 _ fun _ => ⟨0, by omega⟩).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_100 h _)

theorem tensor_liouville_le_lem_144 (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (D : (CoreArithmeticNs2748 → Q) → ℚ) (α : ConvexMeasureIncNs (2 * m)) :
    F.val (core_arithmetic_eq_lem_4396 D (target α)) ≤ F.val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) := by
  refine le_trans (le_of_eq ?_) (F.tensor_liouville_le_lem_38 _ id α)
  rw [F.push']
  rfl

theorem tensor_liouville_eq_lem_898 (hm : 0 < m) (α : ConvexMeasureIncNs (2 * m)) (l : CoreArithmeticNs2748) :
    coreArithmeticDef_968 (target α l) = euclidDef_2 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [coreArithmeticDef_968, target, euclidDef_2] <;> field_simp <;> ring
  · simp [coreArithmeticDef_968, target, euclidDef_2, h]
    field_simp
    ring

end

def IsAbsIffPred6 (m : ℕ) : Finset (CoreArithmeticNs2422 m × CoreArithmeticNs2422 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (IsMatrixCoeffMatrixEqZeroPred m a b, IsMatrixCoeffMatrixEqZeroPred m (!a) (!b))}

noncomputable def IsTensorLiouvilleLtPred6 (e : CoreArithmeticNs2422 m × CoreArithmeticNs2422 m) : ℝ := dist (coreArithmeticDef_968 e.1) (coreArithmeticDef_968 e.2)

theorem tensor_liouville_ne_zero_lem_46 (hm : 0 < m) : ∀ e ∈ IsAbsIffPred6 m, 0 < IsTensorLiouvilleLtPred6 e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : EuclideanPlaneR2 => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem core_arithmetic_ne_zero_lem_218 (hm : 0 < m) : (IsAbsIffPred6 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [IsMatrixCoeffMatrixEqZeroPred] at this
    omega

theorem tensor_liouville_prop_lem_210 (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ IsAbsIffPred6 m, F.d e.1 e.2 ≤ s * IsTensorLiouvilleLtPred6 e) :
    IsCoreArithmeticNePred (F.tensorLiouvilleDef_6 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.tensor_liouville_eq_zero_lem_36, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem witt_subspace_prop_lem_4 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CoreArithmeticNs2748 → Q) → ℚ),
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (expDef_2 (IsAbsIffPred6 m) IsTensorLiouvilleLtPred6 u) id) ≤ u + c := by
  set G : ℝ := ∑ v : CoreArithmeticNs2422 m, dist (coreArithmeticDef_968 (0 : CoreArithmeticNs2422 m)) (coreArithmeticDef_968 v)
  set L : ℝ := ∑ e : CoreArithmeticNs2422 m × CoreArithmeticNs2422 m, IsTensorLiouvilleLtPred6 e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (ConvexMeasureIncNs (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(IsAbsIffPred6 m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (ConvexMeasureIncNs (2 * m))) + (L + G * Real.log #(IsAbsIffPred6 m)), fun F => ?_⟩
  have hg : (F.tensorLiouvilleDef_10 coreArithmeticDef_968).g (id : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m) ≤ G := by
    simpa [F.prop_fld_1792] using (F.tensorLiouvilleDef_10 coreArithmeticDef_968).sum_le_lem_1246 (id : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.tensorLiouvilleDef_10 coreArithmeticDef_968).log_card_le_lem_12 _ id (F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 D euclidDef_2)) fun α => le_of_eq ?_).trans ?_
    · rw [LogPlacedTensorCost.push', LogPlacedTensorCost.tensor_liouville_eq_lem_760,
        ← F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 D euclidDef_2) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => tensor_liouville_eq_lem_898 hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.tensorLiouvilleDef_10 coreArithmeticDef_968).log_le_lem_6 hu hL fun e he => ⟨tensor_liouville_ne_zero_lem_46 hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := IsTensorLiouvilleLtPred6) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end CoreArithmeticNs1708

end PlacedTensorLiouville
