module

public import Proofs.Topology.SubringFilterLog

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def AuxNs3608 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ AuxNs2818 ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem AuxNs2818.aux_lem_15876 (h : AuxNs2818 S T) (c : ℚ) : AuxNs2818 (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [aux_eq_lem_8927, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem AuxNs2818.aux_lem_3160 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : AuxNs2818 ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine AuxNs2818.aux_sym_60 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem AuxNs3608.aux_sym_95 (h : AuxNs3608 H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem AuxNs2818.aux_lem_9591 (h : AuxNs2818 S T) (hH : 1 ≤ H) : AuxNs3608 H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem AuxNs451.aux_exists_lem_72 [Nonempty V] (h : AuxNs451 S T) : ∃ H, AuxNs3608 H S T := by
  obtain ⟨q, hq, h⟩ := h.card_lt_lem
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem AuxNs3608.mono (h : AuxNs3608 H S T) (hH : H ≤ H') : AuxNs3608 H' S T :=
  let ⟨q, hq, h_step_370, h⟩ := h
  ⟨q, hq, h_step_370.trans hH, h⟩

protected theorem AuxNs3608.trans (h : AuxNs3608 H S T) (h' : AuxNs3608 H' T U) : AuxNs3608 (H * H') S U := by
  obtain ⟨q, hq, h_step_370, h⟩ := h
  obtain ⟨q', hq', h_step_22891, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_step_370 h_step_22891 (by positivity) ((Nat.cast_nonneg q).trans h_step_370)
  · have := (h.aux_lem_15876 q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem AuxNs3608.aux_lem_4719 (h : AuxNs3608 H S T) (h' : AuxNs2818 T U) : AuxNs3608 H S U := by
  simpa using h.trans (h'.aux_lem_9591 le_rfl)

theorem AuxNs2818.aux_lem_7599 (h : AuxNs2818 S T) (h' : AuxNs3608 H T U) : AuxNs3608 H S U := by
  simpa using (h.aux_lem_9591 le_rfl).trans h'

protected theorem AuxNs3608.aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : AuxNs3608 H S T) (h' : AuxNs3608 H' S' T') : AuxNs3608 (H * H') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨q, hq, h_step_370, h⟩ := h
  obtain ⟨q', hq', h_step_22891, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_step_370 h_step_22891 (by positivity) ((Nat.cast_nonneg q).trans h_step_370)
  · convert h.aux_sym_6806 h' using 1
    funext z
    simp only [aux_sym_6806, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem AuxNs3608.aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, AuxNs3608 (H i) (S i) (T i)) :
    AuxNs3608 (∏ i, H i) (aux_decl_529 S) (aux_decl_529 T) := by
  choose q hq h_step_370 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h_step_370 i
  · convert AuxNs2818.aux_decl_529 h using 1
    funext z
    simp [aux_decl_529, prod_mul_distrib]

protected theorem AuxNs3608.aux_sym_9569 (h : AuxNs3608 H S T) (n : ℕ) : AuxNs3608 (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  simpa [aux_eq_lem_10077] using AuxNs3608.aux_decl_529 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem AuxNs3608.aux_lem_14589 [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : AuxNs3608 (H ^ (n - m)) (aux_sym_9569 m T) (aux_sym_9569 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have h_step_9845 : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 aux_sym_9449) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) h_step_9845 k
  · have h1 : AuxNs2818 ((t : ℚ) ^ k • aux_sym_9569 m T) (aux_sym_6806 (aux_sym_9569 m T) (aux_sym_9569 k T)) :=
      AuxNs2818.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [aux_sym_6806, aux_sym_9569, ht, mul_comm]
    have h2 := ((AuxNs2818.aux_lem_3160 (t.sign ^ k) _).trans h1).trans (aux_lem_19528 T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem sum_eq_lem_208 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    aux_decl_727 B (aux_sym_6806 (finset_aux (A := A) univ) T) x = ∑ a, aux_decl_727 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [aux_decl_727]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [aux_sym_6806, finset_aux, this]
  · intro p
    simp [aux_sym_6806, finset_aux]

theorem AuxNs2818.aux_lem_233 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : AuxNs2818 S (aux_sym_6806 (finset_aux (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, AuxNs2818 (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => aux_decl_727 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, sum_eq_lem_208, Finset.sum_apply]

end aux_sym_4249
