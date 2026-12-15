module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_measure_eq_of_convex_lem_2 : ConvexOn ℝ Set.univ fun y : V → EuclideanPlaneR2 => F.g y := by
  have h := (F.convex_measure_eq_of_convex_lem (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [LogPlacedTensorCost.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem log_eq_lem_42 (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) y) c)

private theorem convex_measure_le_lem_596 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2} {w : W → EuclideanPlaneR2} {z : Z → EuclideanPlaneR2} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → EuclideanPlaneR2 := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have h_exists_hyp_82 : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, core_arithmetic_eq_lem_15176⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (core_arithmetic_eq_lem_15176 ▸ h' :)⟩, core_arithmetic_eq_lem_15176⟩
  have coeff_ne_zero_of_val_lem : (S ∩ T).Nonempty := (h_exists_hyp_82 (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.tensor_liouville_le_lem_202 fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.tensor_liouville_le_lem_202 <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := h_exists_hyp_82 c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.tensor_liouville_le_lem_202 <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.tensor_liouville_le_lem_202 <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.core_arithmetic_eq_lem_2548 u S T coeff_ne_zero_of_val_lem]

theorem convex_measure_le_lem_4064 {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → EuclideanPlaneR2)) | F.g z ≤ F.g y'} := F.convex_measure_eq_of_convex_lem_2.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → EuclideanPlaneR2)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem sum_le_lem_746 (n : ℕ) (v : ℕ → EuclideanPlaneR2) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.tensor_liouville_eq_zero_lem_36] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have h_step_hyp_4224 : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.convex_measure_le_lem_596 (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have h_eq_hyp_6180 := F.core_arithmetic_le_lem_4778 (v 0) (v n) (v (n + 1))
    simp only [F.prop_fld_1792] at h_step_hyp_4224 h_eq_hyp_6180
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def IsConvexMeasureLePred18 (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem convex_measure_le_lem_558 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) :
    F.IsConvexMeasureLePred18 y s (n + 2) + F.IsConvexMeasureLePred18 y s n ≤ 2 * F.IsConvexMeasureLePred18 y s (n + 1) := by
  have core_arithmetic_exists_lem_630 : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.convex_measure_le_lem_596 (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), core_arithmetic_exists_lem_630 v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (core_arithmetic_exists_lem_630 v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.log_eq_lem_42, F.log_eq_lem_42] at h
  rw [two_mul]
  exact h

private theorem convex_measure_le_lem_4068 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) :
    F.IsConvexMeasureLePred18 y s n ≤ F.IsConvexMeasureLePred18 y s 0 + n * (F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0) := by
  have h_eq_hyp_534 : ∀ k, F.IsConvexMeasureLePred18 y s (k + 1) - F.IsConvexMeasureLePred18 y s k ≤ F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.convex_measure_le_lem_558 y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [h_eq_hyp_534 n]

private theorem norm_le_lem_272 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) (n : ℕ) : n * ‖s‖ ≤ F.IsConvexMeasureLePred18 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.sum_le_lem_1030 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.prop_fld_1792] at h
  simpa [norm_smul, IsConvexMeasureLePred18] using h

theorem convex_measure_eq_of_norm_lem_24 [Nonempty V] (y : V → EuclideanPlaneR2) (s : EuclideanPlaneR2) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.IsConvexMeasureLePred18 y s 0 := F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.IsConvexMeasureLePred18 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.tensor_liouville_le_lem_202 <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have h_step_hyp_49996 : ‖s‖ ≤ F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.IsConvexMeasureLePred18 y s 0 / (‖s‖ - (F.IsConvexMeasureLePred18 y s 1 - F.IsConvexMeasureLePred18 y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.norm_le_lem_272 y s n, F.convex_measure_le_lem_4068 y s n]
  linarith

theorem sum_eq_of_norm_lem_2 {n : ℕ} (c : EuclideanPlaneR2) (s : Fin n → EuclideanPlaneR2) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.log_le_lem_16 _
  | succ n ih =>
    have matrix_linear_le_lem_250 := F.convex_measure_eq_of_norm_lem_24 (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (matrix_linear_le_lem_250.trans (F.tensor_liouville_le_lem_202 ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem convex_measure_le_lem_3584 [Nonempty V] [Nonempty V'] (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.convex_measure_eq_of_convex_lem_2.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.tensor_liouville_le_lem_202 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem convex_measure_le_lem_806 [Nonempty V] (y : V → EuclideanPlaneR2) : F.g y ≤ PolynomialRingsNs1990 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := sum_exists_lem_102 y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.convex_measure_le_lem_4064 (e ▸ h1), F.sum_le_lem_746 n v]

theorem convex_measure_eq_lem_3028 [Nonempty V] (y : V → EuclideanPlaneR2) : F.g y = PolynomialRingsNs1990 y := by
  refine le_antisymm (F.convex_measure_le_lem_806 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := norm_sum_exists_lem_6 y (half_pos hε)
  have h3 := F.convex_measure_le_lem_4064 (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.sum_eq_of_norm_lem_2 c s, F.convex_measure_le_lem_3584 y fun v => -y v, F.convex_measure_le_lem_806 fun v => -y v, convex_measure_eq_lem_7522 y]

end Flat

end PlacedTensorLiouville
