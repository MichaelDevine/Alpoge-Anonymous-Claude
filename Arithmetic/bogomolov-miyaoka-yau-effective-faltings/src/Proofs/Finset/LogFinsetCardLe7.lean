module

public import Proofs.Polynomial.PolyFilterLogNe

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs423

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : AuxStruct18 P)

theorem aux_le_lem_154 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def finsetDef_89 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem aux_eq_lem_5395 (y : V → P) : finsetDef_89 F y univ = F.g y := by
  refine F.aux_eq_lem_2826 (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def aux_sym_4809 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem eq_of_finset_lem_246 {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : aux_sym_4809 S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [aux_sym_4809, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem eq_zero_of_finset_lem_4 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (aux_sym_6589 : v ∈ S) (h : (z u).2 ≠ (z v).2) : aux_sym_4809 S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v aux_sym_6589).symm)

theorem log_card_le_of_finset_lem_19 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (aux_sym_2072 (aux_sym_4809 (insert q S) T) y) ≤
      F.val (aux_sym_2072 (aux_sym_4809 S T) y) + (finsetDef_89 F y (insert q S) - finsetDef_89 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, aux_sym_4809 S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v aux_sym_6589 => by_contra fun h => hz (eq_zero_of_finset_lem_4 T hu aux_sym_6589 h)
  refine le_trans (F.aux_sym_81 (AuxNs451.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.log_finset_le_lem_29 (aux_sym_4809 S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, eq_of_finset_lem_246 hS T h, eq_of_finset_lem_246 (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, aux_sym_8036⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact eq_zero_of_finset_lem_4 T (mem_insert_of_mem hu) (mem_insert_self q S) aux_sym_8036

theorem log_card_le_of_finset_lem_3 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (aux_sym_2072 (aux_sym_4809 (B ∪ S) T) y) ≤
      F.val (aux_sym_2072 (aux_sym_4809 S T) y) + (finsetDef_89 F y (B ∪ S) - finsetDef_89 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := log_card_le_of_finset_lem_19 F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem aux_lem_26591 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    AuxNs451 (aux_sym_6806 (finset_aux (A := Equiv.Perm M) univ) (aux_decl_529 (X := fun _ : M => X) T))
      (aux_decl_529 (X := fun (_ : M) v => X v × M) fun _ => aux_sym_4809 univ T) := by
  refine AuxNs451.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [aux_sym_6806, aux_decl_529, finset_aux]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [eq_of_finset_lem_246 univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, aux_sym_8036⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (eq_zero_of_finset_lem_4 T (mem_univ u) (mem_univ v) aux_sym_8036)).symm

theorem log_le_lem_645 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem log_card_le_lem_103 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (aux_sym_2072 (aux_sym_4809 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : aux_sym_4809 univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (AuxNs451.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (eq_of_finset_lem_246 univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).aux_sym_356 (hT m)
  have h1 := F.aux_sym_81 (aux_lem_26591 T) y
  rw [F.mul _ _ y (ne_zero_of_finset_lem_31 _) (aux_ne_zero_lem_475 hT), F.aux_sym_303, F.aux_decl_529 _ hT, F.aux_decl_529 _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (aux_sym_2072 (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (aux_sym_2072 (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (log_le_lem_645 (Fintype.card M)) (F.aux_sym_342 y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem aux_lem_11054 [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    AuxNs451 (aux_sym_4809 univ fun w : Fin n → M => aux_decl_529 (X := fun _ : Fin n => X) fun i => T (w i))
      (aux_sym_9569 n (aux_sym_4809 univ T)) := by
  refine AuxNs451.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [eq_of_finset_lem_246 univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (eq_of_finset_lem_246 univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [eq_zero_of_finset_lem_4 _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (eq_zero_of_finset_lem_4 T (mem_univ u) (mem_univ o) hi)).symm

theorem log_card_le_lem_118 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 (aux_sym_4809 univ T) y) := by
  refine aux_le_lem_154 (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := log_card_le_lem_103 F (fun w : Fin n → M => aux_decl_529 (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨aux_ne_zero_lem_475 fun i => hT (w i), by
      rw [F.aux_decl_529 _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (aux_sym_2072 (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.aux_sym_81 (aux_lem_11054 T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem log_card_le_of_finset_lem_18 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) :
    s + finsetDef_89 F y S * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 (aux_sym_4809 S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := log_card_le_lem_118 F T y h
  have h2 := log_card_le_of_finset_lem_3 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), aux_eq_lem_5395] at h2
  linarith

end aux_sym_4249.AuxNs423
