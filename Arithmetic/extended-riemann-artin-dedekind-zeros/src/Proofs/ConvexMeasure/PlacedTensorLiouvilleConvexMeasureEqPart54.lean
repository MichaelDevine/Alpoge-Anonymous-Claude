module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart45
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasureEqPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_measure_eq_of_convex_lem_2 : ConvexOn ℝ Set.univ fun y : V → EuclideanPlaneR2 => F.g y := by
  convert (F.convex_measure_eq_of_convex_lem (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [LogPlacedTensorCost.g, div_eq_inv_mul]

private theorem log_eq_lem_42 (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) y) c)

private theorem convex_measure_le_lem_596 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2} {w : W → EuclideanPlaneR2} {z : Z → EuclideanPlaneR2}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, core_arithmetic_eq_lem_15176⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.tensor_liouville_le_lem_202 ?_) (F.tensor_liouville_le_lem_202 ?_))
    ((F.core_arithmetic_eq_lem_2548 u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.tensor_liouville_le_lem_202 ?_) (F.tensor_liouville_le_lem_202 ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, core_arithmetic_eq_lem_15176⟩ | ⟨v, core_arithmetic_eq_lem_15176⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, core_arithmetic_eq_lem_15176⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, core_arithmetic_eq_lem_15176⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, core_arithmetic_eq_lem_15176⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, core_arithmetic_eq_lem_15176⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, core_arithmetic_eq_lem_15176 ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, core_arithmetic_eq_lem_15176 ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem convex_measure_le_lem_4064 {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.convex_measure_eq_of_convex_lem_2).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem sum_le_lem_746 (n : ℕ) (v : ℕ → EuclideanPlaneR2) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.tensor_liouville_le_lem_202 (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.tensor_liouville_eq_zero_lem_36] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.core_arithmetic_le_lem_4778 (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.prop_fld_1792 _ _
    rw [F.prop_fld_1792, F.prop_fld_1792, F.prop_fld_1792] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.convex_measure_le_lem_596 ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

private noncomputable def IsConvexMeasureLePred18 (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem convex_measure_le_lem_558 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) :
    F.IsConvexMeasureLePred18 y s (n + 2) + F.IsConvexMeasureLePred18 y s n ≤ 2 * F.IsConvexMeasureLePred18 y s (n + 1) := by
  have h : F.IsConvexMeasureLePred18 y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.IsConvexMeasureLePred18 y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.convex_measure_le_lem_596 (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.IsConvexMeasureLePred18 y s (n + 1) :=
    F.log_eq_lem_42 _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.IsConvexMeasureLePred18 y s n :=
    F.log_eq_lem_42 _ s
  linarith

private theorem convex_measure_le_lem_4068 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) :
    F.IsConvexMeasureLePred18 y s n ≤ F.IsConvexMeasureLePred18 y s 0 + n * (F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0) := by
  suffices h : F.IsConvexMeasureLePred18 y s (n + 1) - F.IsConvexMeasureLePred18 y s n ≤ F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0 ∧
      F.IsConvexMeasureLePred18 y s n ≤ F.IsConvexMeasureLePred18 y s 0 + n * (F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.convex_measure_le_lem_558 y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem norm_le_lem_272 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) :
    n * ‖s‖ ≤ F.IsConvexMeasureLePred18 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.sum_le_lem_1030 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.prop_fld_1792] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem convex_measure_eq_of_norm_lem_24 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.IsConvexMeasureLePred18 y s 0 := F.tensor_liouville_le_lem_202 (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.IsConvexMeasureLePred18 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.tensor_liouville_le_lem_202 ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.IsConvexMeasureLePred18 y s 0 / (‖s‖ - (F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.norm_le_lem_272 y s n, F.convex_measure_le_lem_4068 y s n]
  linarith

theorem sum_eq_of_norm_lem_2 {n : ℕ} (c : EuclideanPlaneR2) (s : Fin n → EuclideanPlaneR2) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.log_le_lem_16 _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.convex_measure_eq_of_norm_lem_24 _ (s 0)
      _ ≤ _ := F.tensor_liouville_le_lem_202 (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem convex_measure_le_lem_3584 [Nonempty V] [Nonempty V'] (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.convex_measure_eq_of_convex_lem_2 (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem convex_measure_le_lem_806 [Nonempty V] (y : V → EuclideanPlaneR2) : F.g y ≤ PolynomialRingsNs1990 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, core_arithmetic_eq_lem_15176⟩ := sum_exists_lem_102 y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.convex_measure_le_lem_4064 hy, F.sum_le_lem_746 n v]

theorem convex_measure_eq_lem_3028 [Nonempty V] (y : V → EuclideanPlaneR2) : F.g y = PolynomialRingsNs1990 y := by
  refine le_antisymm (F.convex_measure_le_lem_806 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := norm_sum_exists_lem_6 y (half_pos hε)
  have h2 := F.convex_measure_le_lem_4064 (Set.range_subset_iff.2 hs)
  have h4 := F.convex_measure_le_lem_806 fun v => -y v
  rw [convex_measure_eq_lem_7522] at h4
  linarith [F.sum_eq_of_norm_lem_2 c s, F.convex_measure_le_lem_3584 y fun v => -y v]

end Flat

end PlacedTensorLiouville
