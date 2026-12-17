module

public import Proofs.Topology.SubringFilterLog

@[expose] public section


open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def AuxNs3608 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ AuxNs2818 ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem AuxNs2818.aux_lem_3160 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : AuxNs2818 ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact AuxNs2818.aux_sym_60 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem AuxNs3608.aux_sym_95 (h : AuxNs3608 H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem AuxNs2818.aux_lem_9591 (h : AuxNs2818 S T) (hH : 1 ≤ H) : AuxNs3608 H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem AuxNs451.aux_exists_lem_72 [Nonempty V] (h : AuxNs451 S T) : ∃ H, AuxNs3608 H S T := by
  obtain ⟨q, hq, h⟩ := h.card_lt_lem
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem AuxNs3608.mono (h : AuxNs3608 H S T) (hH : H ≤ H') : AuxNs3608 H' S T := by
  obtain ⟨q, hq, h_step_47210, h⟩ := h
  exact ⟨q, hq, h_step_47210.trans hH, h⟩

protected theorem AuxNs3608.trans (h : AuxNs3608 H S T) (h' : AuxNs3608 H' T U) : AuxNs3608 (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', h_step_47210, h'⟩ := h'
  have h1 : AuxNs2818 ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, aux_eq_lem_8927, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_step_47210 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem AuxNs3608.aux_lem_4719 (h : AuxNs3608 H S T) (h' : AuxNs2818 T U) : AuxNs3608 H S U := by
  simpa using h.trans (h'.aux_lem_9591 le_rfl)

theorem AuxNs2818.aux_lem_7599 (h : AuxNs2818 S T) (h' : AuxNs3608 H T U) : AuxNs3608 H S U := by
  simpa using (h.aux_lem_9591 le_rfl).trans h'

protected theorem AuxNs3608.aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : AuxNs3608 H S T) (h' : AuxNs3608 H' S' T') :
    AuxNs3608 (H * H') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', h_step_47210, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_step_47210 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert AuxNs2818.aux_sym_6806 h h' using 1
    funext z
    simp [aux_sym_6806]
    ring

protected theorem AuxNs3608.aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, AuxNs3608 (H i) (S i) (T i)) :
    AuxNs3608 (∏ i, H i) (aux_decl_529 S) (aux_decl_529 T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert AuxNs2818.aux_decl_529 h using 1
    funext z
    simp [aux_decl_529, Finset.prod_mul_distrib]

protected theorem AuxNs3608.aux_sym_9569 (h : AuxNs3608 H S T) (n : ℕ) : AuxNs3608 (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  have := AuxNs3608.aux_decl_529 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem AuxNs3608.aux_lem_14589 [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : AuxNs3608 (H ^ (n - m)) (aux_sym_9569 m T) (aux_sym_9569 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have h_step_27222 : AuxNs2818 ((t : ℚ) ^ k • aux_sym_9569 m T) (aux_sym_6806 (aux_sym_9569 m T) (aux_sym_9569 k T)) :=
    AuxNs2818.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [aux_sym_6806, aux_sym_9569, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr aux_sym_9449) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (AuxNs2818.aux_lem_3160 _ _).trans (h_step_27222.trans (aux_lem_19528 T m k).2)

theorem sum_eq_lem_208 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    aux_decl_727 B (aux_sym_6806 (finset_aux (A := A) univ) T) x = ∑ a, aux_decl_727 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [aux_decl_727, aux_sym_6806]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun aux_sym_3246 => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (aux_sym_3246 o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [finset_aux, hc, ite_false, zero_mul, mul_zero]
  · simp [finset_aux]

theorem AuxNs2818.aux_lem_233 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : AuxNs2818 S (aux_sym_6806 (finset_aux (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, AuxNs2818 (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => aux_decl_727 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, sum_eq_lem_208, Finset.sum_apply]

end aux_sym_4249
