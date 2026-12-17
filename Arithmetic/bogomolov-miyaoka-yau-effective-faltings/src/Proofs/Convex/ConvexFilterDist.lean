module

public import Proofs.Convex.ConvexTendstoNhdsLe
public import Proofs.Convex.ConvexIntegralFilterEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_lem_5 : ConvexOn ℝ Set.univ fun y : V → AuxNs119 => F.g y := by
  have h := (F.convex_lem (finset_aux (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [AuxStruct18.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem aux_eq_lem_3266 (y : V → AuxNs119) (c : AuxNs119) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.aux_decl_183 (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset V)) y) c)

private theorem aux_le_lem_1491 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → AuxNs119} {y' : V' → AuxNs119} {w : W → AuxNs119} {z : Z → AuxNs119} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → AuxNs119 := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have h_step_7444 : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, aux_sym_6589⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (aux_sym_6589 ▸ h' :)⟩, aux_sym_6589⟩
  have aux_sym_8036 : (S ∩ T).Nonempty := (h_step_7444 (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.aux_lem_22657 fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.aux_lem_22657 <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := h_step_7444 c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.aux_lem_22657 <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.aux_lem_22657 <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.finset_le_lem_6 u S T aux_sym_8036]

theorem le_of_convex_lem_3 {y : V → AuxNs119} {y' : V' → AuxNs119} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → AuxNs119)) | F.g z ≤ F.g y'} := F.convex_lem_5.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → AuxNs119)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.aux_lem_22657 (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem dist_sum_le_lem_19 (n : ℕ) (v : ℕ → AuxNs119) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.aux_lem_22657 (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.aux_sym_5506] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have h_step_3722 : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.aux_le_lem_1491 (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have h_step_35581 := F.aux_le_lem_7394 (v 0) (v n) (v (n + 1))
    simp only [F.aux_sym_8423] at h_step_3722 h_step_35581
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def aux_sym_1233 (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem aux_le_lem_1364 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) :
    F.aux_sym_1233 y s (n + 2) + F.aux_sym_1233 y s n ≤ 2 * F.aux_sym_1233 y s (n + 1) := by
  have aux_sym_5024 : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.aux_le_lem_1491 (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), aux_sym_5024 v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (aux_sym_5024 v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.aux_eq_lem_3266, F.aux_eq_lem_3266] at h
  rw [two_mul]
  exact h

private theorem aux_lem_31116 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) :
    F.aux_sym_1233 y s n ≤ F.aux_sym_1233 y s 0 + n * (F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0) := by
  have h_step_3314 : ∀ k, F.aux_sym_1233 y s (k + 1) - F.aux_sym_1233 y s k ≤ F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.aux_le_lem_1364 y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [h_step_3314 n]

private theorem norm_le_lem_70 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) (n : ℕ) : n * ‖s‖ ≤ F.aux_sym_1233 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.aux_le_lem_7145 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.aux_sym_8423] at h
  simpa [norm_smul, aux_sym_1233] using h

theorem norm_le_lem_270 [Nonempty V] (y : V → AuxNs119) (s : AuxNs119) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.aux_sym_1233 y s 0 := F.aux_lem_22657 (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.aux_sym_1233 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.aux_lem_22657 <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have h_step_44231 : ‖s‖ ≤ F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.aux_sym_1233 y s 0 / (‖s‖ - (F.aux_sym_1233 y s 1 - F.aux_sym_1233 y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.norm_le_lem_70 y s n, F.aux_lem_31116 y s n]
  linarith

theorem norm_sum_le_lem_8 {n : ℕ} (c : AuxNs119) (s : Fin n → AuxNs119) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.aux_sym_342 _
  | succ n ih =>
    have aux_sym_1264 := F.norm_le_lem_270 (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (aux_sym_1264.trans (F.aux_lem_22657 ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem aux_le_lem_8770 [Nonempty V] [Nonempty V'] (y : V → AuxNs119) (y' : V' → AuxNs119) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.convex_lem_5.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.aux_lem_22657 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.aux_lem_22657 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem aux_le_lem_1953 [Nonempty V] (y : V → AuxNs119) : F.g y ≤ aux_sym_9435 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := convex_dist_le_lem y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.le_of_convex_lem_3 (e ▸ h1), F.dist_sum_le_lem_19 n v]

theorem aux_eq_lem_6618 [Nonempty V] (y : V → AuxNs119) : F.g y = aux_sym_9435 y := by
  refine le_antisymm (F.aux_le_lem_1953 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := convex_norm_le_lem y (half_pos hε)
  have h3 := F.le_of_convex_lem_3 (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.norm_sum_le_lem_8 c s, F.aux_le_lem_8770 y fun v => -y v, F.aux_le_lem_1953 fun v => -y v, aux_eq_lem_16273 y]

end Flat

end aux_sym_4249
