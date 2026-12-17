module

public import Proofs.Polynomial.PolyFilterLogNe2
import Proofs.Polynomial.PolyFilterLog6

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs423

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : AuxStruct18 P)

noncomputable def finsetDef_89 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem aux_eq_lem_5395 (y : V → P) : finsetDef_89 F y univ = F.g y :=
  F.aux_eq_lem_2826 (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def aux_sym_4809 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem eq_of_finset_lem_246 {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : aux_sym_4809 S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, h_step_22970⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ h_step_22970).symm.trans (h' u₀ h_step_22970), fun e u hu => e ▸ h u hu⟩
  simp [aux_sym_4809, e]

theorem eq_zero_of_finset_lem_4 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (aux_sym_6589 : v ∈ S) (h : (z u).2 ≠ (z v).2) : aux_sym_4809 S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v aux_sym_6589).symm)

theorem log_card_le_of_finset_lem_19 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (aux_sym_2072 (aux_sym_4809 (insert q S) T) y) ≤
      F.val (aux_sym_2072 (aux_sym_4809 S T) y) +
        (finsetDef_89 F y (insert q S) - finsetDef_89 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, aux_sym_4809 S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v aux_sym_6589 => by_contra fun h => hx (eq_zero_of_finset_lem_4 T hu aux_sym_6589 h)
  refine le_trans ?_ (F.log_finset_le_lem_29 (aux_sym_4809 S T) y S hS (fun _ a => a.2) hc q)
  refine F.aux_sym_81 (AuxNs451.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold aux_sym_4809
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem log_card_le_of_finset_lem_3 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (aux_sym_2072 (aux_sym_4809 (B ∪ S) T) y) ≤
      F.val (aux_sym_2072 (aux_sym_4809 S T) y) +
        (finsetDef_89 F y (B ∪ S) - finsetDef_89 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := log_card_le_of_finset_lem_19 F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem aux_lem_26591 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    AuxNs451 (aux_sym_6806 (finset_aux (A := Equiv.Perm M) univ) (aux_decl_529 (X := fun _ : M => X) T))
      (aux_decl_529 (X := fun (_ : M) v => X v × M) fun _ => aux_sym_4809 univ T) := by
  refine AuxNs451.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [aux_sym_6806, aux_decl_529, finset_aux]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [eq_of_finset_lem_246 univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (eq_zero_of_finset_lem_4 T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem log_le_lem_645 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem log_card_le_lem_103 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (aux_sym_2072 (aux_sym_4809 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : aux_sym_4809 univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (eq_of_finset_lem_246 univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.aux_sym_81 (aux_lem_26591 T) y
  rw [F.mul _ _ y (ne_zero_of_finset_lem_31 _) (aux_ne_zero_lem_475 hT), F.log_card_eq_of_finset_lem_3, F.aux_decl_529 _ hT,
    F.aux_decl_529 _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from aux_eq_lem_5395 F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (aux_sym_2072 (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (aux_sym_2072 (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (log_le_lem_645 (Fintype.card M)) (F.aux_sym_342 y)]

theorem aux_lem_11054 [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    AuxNs451 (aux_sym_4809 univ fun w : Fin n → M => aux_decl_529 (X := fun _ : Fin n => X) fun i => T (w i))
      (aux_sym_9569 n (aux_sym_4809 univ T)) := by
  refine AuxNs451.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [eq_of_finset_lem_246 univ_nonempty _ fun u _ => h u]
    dsimp only [aux_decl_529, aux_sym_9569]
    exact prod_congr rfl fun i _ =>
      (eq_of_finset_lem_246 univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [eq_zero_of_finset_lem_4 _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [aux_sym_9569]
    refine Eq.symm (prod_eq_zero (mem_univ i) (eq_zero_of_finset_lem_4 T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem log_card_le_lem_118 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 (aux_sym_4809 univ T) y) := by
  refine AuxNs2246.aux_le_lem_605 (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, aux_decl_529 (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (aux_sym_2072 (aux_decl_529 (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨aux_ne_zero_lem_475 fun i => (h (w i)).1, ?_⟩
    rw [F.aux_decl_529 _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (aux_sym_2072 (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := log_card_le_lem_103 F _ y hw
  have h2 := F.aux_sym_81 (aux_lem_11054 T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem log_card_le_of_finset_lem_18 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + finsetDef_89 F y S * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 (aux_sym_4809 S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := log_card_le_of_finset_lem_3 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), aux_eq_lem_5395] at h1
  linarith [log_card_le_lem_118 F T y h]

end aux_sym_4249.AuxNs423
