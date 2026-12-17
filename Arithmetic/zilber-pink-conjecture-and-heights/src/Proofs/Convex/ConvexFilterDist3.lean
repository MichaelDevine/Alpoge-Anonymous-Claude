module

public import Proofs.Convex.ConvexLinearMapTendstoLe
public import Proofs.Convex.ConvexIntegralFilterEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_lem_5 : ConvexOn ℝ Set.univ fun y : V → AuxNs119 => F.g y := by
  convert (F.convex_lem (finset_aux (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [AuxStruct18.g, div_eq_inv_mul]

private theorem aux_eq_lem_3266 (y : V → AuxNs119) (c : AuxNs119) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.aux_decl_183 (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset V)) y) c)

private theorem aux_le_lem_1491 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → AuxNs119} {y' : V' → AuxNs119} {w : W → AuxNs119} {z : Z → AuxNs119}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, aux_sym_6589⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.aux_lem_22657 ?_) (F.aux_lem_22657 ?_))
    ((F.finset_le_lem_6 u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.aux_lem_22657 ?_) (F.aux_lem_22657 ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, aux_sym_6589⟩ | ⟨v, aux_sym_6589⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, aux_sym_6589⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, aux_sym_6589⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, aux_sym_6589⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, aux_sym_6589⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, aux_sym_6589 ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, aux_sym_6589 ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem le_of_convex_lem_3 {y : V → AuxNs119} {y' : V' → AuxNs119} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.convex_lem_5).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.aux_lem_22657 (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem dist_sum_le_lem_19 (n : ℕ) (v : ℕ → AuxNs119) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.aux_lem_22657 (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.aux_sym_5506] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.aux_le_lem_7394 (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.aux_sym_8423 _ _
    rw [F.aux_sym_8423, F.aux_sym_8423, F.aux_sym_8423] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.aux_le_lem_1491 ?_ ?_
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

private noncomputable def aux_sym_1233 (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem aux_le_lem_1364 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) :
    F.aux_sym_1233 y s (n + 2) + F.aux_sym_1233 y s n ≤ 2 * F.aux_sym_1233 y s (n + 1) := by
  have h : F.aux_sym_1233 y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.aux_sym_1233 y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.aux_le_lem_1491 (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.aux_sym_1233 y s (n + 1) :=
    F.aux_eq_lem_3266 _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.aux_sym_1233 y s n :=
    F.aux_eq_lem_3266 _ s
  linarith

private theorem aux_lem_31116 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) :
    F.aux_sym_1233 y s n ≤ F.aux_sym_1233 y s 0 + n * (F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0) := by
  suffices h : F.aux_sym_1233 y s (n + 1) - F.aux_sym_1233 y s n ≤ F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0 ∧
      F.aux_sym_1233 y s n ≤ F.aux_sym_1233 y s 0 + n * (F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.aux_le_lem_1364 y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem norm_le_lem_70 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) :
    n * ‖s‖ ≤ F.aux_sym_1233 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.aux_le_lem_7145 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.aux_sym_8423] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem norm_le_lem_270 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.aux_sym_1233 y s 0 := F.aux_lem_22657 (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.aux_sym_1233 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.aux_lem_22657 ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.aux_sym_1233 y s 0 / (‖s‖ - (F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.norm_le_lem_70 y s n, F.aux_lem_31116 y s n]
  linarith

theorem norm_sum_le_lem_8 {n : ℕ} (c : AuxNs119) (s : Fin n → AuxNs119) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.aux_sym_342 _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.norm_le_lem_270 _ (s 0)
      _ ≤ _ := F.aux_lem_22657 (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem aux_le_lem_8770 [Nonempty V] [Nonempty V'] (y : V → AuxNs119) (y' : V' → AuxNs119) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.convex_lem_5 (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.aux_lem_22657 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.aux_lem_22657 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem aux_le_lem_1953 [Nonempty V] (y : V → AuxNs119) : F.g y ≤ aux_sym_9435 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, aux_sym_6589⟩ := convex_dist_le_lem y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.le_of_convex_lem_3 hy, F.dist_sum_le_lem_19 n v]

theorem aux_eq_lem_6618 [Nonempty V] (y : V → AuxNs119) : F.g y = aux_sym_9435 y := by
  refine le_antisymm (F.aux_le_lem_1953 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := convex_norm_le_lem y (half_pos hε)
  have h2 := F.le_of_convex_lem_3 (Set.range_subset_iff.2 hs)
  have h4 := F.aux_le_lem_1953 fun v => -y v
  rw [aux_eq_lem_16273] at h4
  linarith [F.norm_sum_le_lem_8 c s, F.aux_le_lem_8770 y fun v => -y v]

end Flat

end aux_sym_4249
