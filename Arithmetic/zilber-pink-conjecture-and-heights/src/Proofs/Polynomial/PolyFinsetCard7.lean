import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_4970
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def aux_decl_224 : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => aux_decl_224 k S ∪ image2 (· + ·) (aux_decl_224 k S) (aux_decl_224 k S) ∪ image2 (· * ·) (aux_decl_224 k S) (aux_decl_224 k S) ∪ (- ·) '' aux_decl_224 k S ∪ (·⁻¹) '' aux_decl_224 k S
theorem up (h : a ∈ aux_decl_224 j S) (l : j ≤ k := by omega) : a ∈ aux_decl_224 k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem aux_sym_65 : 0 ∈ aux_decl_224 k S := up (j := 0) (.inl rfl)
theorem aux_sym_173 : 1 ∈ aux_decl_224 k S := up (j := 0) (.inr (.inl rfl))
theorem aux_sym_363 (h : a ∈ S) : a ∈ aux_decl_224 k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ aux_decl_224 k S) (q : b ∈ aux_decl_224 k S) : a + b ∈ aux_decl_224 (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ aux_decl_224 k S) (q : b ∈ aux_decl_224 k S) : a * b ∈ aux_decl_224 (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem aux_sym_191 (p : a ∈ aux_decl_224 k S) : -a ∈ aux_decl_224 (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem aux_decl_130 (p : a ∈ aux_decl_224 k S) : a⁻¹ ∈ aux_decl_224 (k + 1) S := .inr ⟨a, p, rfl⟩
theorem aux_sym_60 (p : a ∈ aux_decl_224 k S) (q : b ∈ aux_decl_224 k S) : a - b ∈ aux_decl_224 (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (aux_sym_191 q)
theorem aux_lem_26977 (h : S ⊆ aux_decl_224 j S') : aux_decl_224 k S ⊆ aux_decl_224 (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [aux_sym_65, aux_sym_173, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), aux_sym_191 (t p), aux_decl_130 (t p)]
theorem aux_lem_29683 (h : S ⊆ S') : aux_decl_224 k S ⊆ aux_decl_224 k S' := fun _ a => up (aux_lem_26977 (j := 0) (fun _ b => aux_sym_363 (h b)) a)
theorem aux_lem_7109 (h : S.Finite) : (aux_decl_224 k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem aux_sym_39 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ aux_decl_224 k S) : ∑ i ∈ s, x i ∈ aux_decl_224 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_65
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem aux_decl_100 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ aux_decl_224 k S) : ∏ i ∈ s, x i ∈ aux_decl_224 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_173
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ aux_decl_224 k S) (n : ℕ) : a ^ n ∈ aux_decl_224 (k + n) S := by simpa using aux_decl_100 (s := .range n) fun _ _ => h
theorem aux_sym_121 (n : ℕ) : (n : A) ∈ aux_decl_224 n S := by simpa using aux_sym_39 (k := 0) (S := S) (s := .range n) fun _ _ => aux_sym_173
omit [Inv A] in
def aux_sym_123 (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem aux_sym_123.mono (h : f ∈ aux_sym_123 d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ aux_sym_123 e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem aux_sym_123.fin (h : S.Finite) : (aux_sym_123 d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace aux_sym_123
theorem up (h : f ∈ aux_sym_123 d (aux_decl_224 j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ aux_sym_123 e (aux_decl_224 k S) := mono h (fun _ a => aux_sym_4970.up a l') l
theorem aux_sym_176 (h : a ∈ aux_decl_224 k S) (l : i ≤ d := by omega) : monomial i a ∈ aux_sym_123 d (aux_decl_224 k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, aux_sym_65]⟩
theorem C (h : a ∈ aux_decl_224 k S) : C a ∈ aux_sym_123 d (aux_decl_224 k S) := aux_sym_176 h
theorem aux_sym_256 : (0 : A[X]) ∈ aux_sym_123 d (aux_decl_224 k S) := ⟨Nat.zero_le _, fun _ => aux_sym_65⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ aux_sym_123 d (aux_decl_224 k S) := aux_sym_176 aux_sym_173
variable (p : f ∈ aux_sym_123 d (aux_decl_224 k S))
include p
theorem add (q : g ∈ aux_sym_123 d (aux_decl_224 k S)) : f + g ∈ aux_sym_123 d (aux_decl_224 (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ aux_sym_4970.add (p.2 i) (q.2 i)⟩
theorem aux_sym_191 : -f ∈ aux_sym_123 d (aux_decl_224 (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ aux_sym_4970.aux_sym_191 (p.2 i)⟩
theorem aux_sym_60 (q : g ∈ aux_sym_123 d (aux_decl_224 k S)) : f - g ∈ aux_sym_123 d (aux_decl_224 (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (aux_sym_191 q)
theorem aux_decl_411 (h : a ∈ aux_decl_224 k S) : Polynomial.C a * f ∈ aux_sym_123 d (aux_decl_224 (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ aux_sym_4970.mul h (p.2 i)⟩
theorem mul (q : g ∈ aux_sym_123 e (aux_decl_224 k S)) : f * g ∈ aux_sym_123 (d + e) (aux_decl_224 (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact aux_sym_4970.up (aux_sym_39 fun x _ => aux_sym_4970.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact aux_sym_65⟩
theorem aux_sym_1508 : derivative f ∈ aux_sym_123 (d - 1) (aux_decl_224 (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact aux_sym_4970.mul (aux_sym_4970.up (p.2 _)) (aux_sym_4970.up (aux_sym_121 _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact aux_sym_65⟩
theorem ev (h : a ∈ aux_decl_224 k S) : f.eval a ∈ aux_decl_224 (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact aux_sym_4970.up (aux_sym_39 (k := k + d + 1) fun i m => aux_sym_4970.mul (aux_sym_4970.up (p.2 i)) (aux_sym_4970.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem aux_sym_378 (q : g ∈ aux_sym_123 1 (aux_decl_224 k S)) : f.comp g ∈ aux_sym_123 d (aux_decl_224 (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (aux_sym_4970.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem aux_decl_448 [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ aux_sym_123 d (aux_decl_224 k S) → f ∈ aux_sym_123 d (aux_decl_224 k S) → f.degree < n →
    ∃ q ∈ aux_sym_123 d (aux_decl_224 (k + 4 * n) S), ∃ r ∈ aux_sym_123 d (aux_decl_224 (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, aux_sym_256, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, aux_sym_256, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact aux_sym_4970.aux_sym_60 (aux_sym_4970.up (p.2 i)) (aux_sym_4970.mul (p.2 _) (by split_ifs; exacts [a.2 _, aux_sym_65]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (aux_sym_176 (aux_sym_4970.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end aux_sym_123
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.aux_decl_130 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.aux_decl_332 (h : Z S) (p : f ∈ aux_sym_123 d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.aux_decl_130 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem aux_sym_5830 (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem aux_sym_2598 (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure aux_sym_9391 {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem aux_sym_9391.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : aux_sym_9391 G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem aux_sym_4111 {G : ℕ → Set (K × K')} (g : aux_sym_9391 G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ aux_decl_224 k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have aux_sym_8753 : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (aux_sym_8753 a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, aux_sym_6438⟩ := t _ a
    · exact ⟨p, aux_sym_8753 a1, q, aux_sym_8753 a2, a3, aux_sym_6438⟩
    · obtain ⟨p', aux_sym_8407, q', aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 aux_sym_6691)).2.2 _ (m aux_sym_8407 a2)).1, _, (g.st _ _ (m a2 aux_sym_6691)).1, a3.mul aux_sym_5404, by rw [← aux_sym_6438, ← aux_sym_9087]; ring⟩
    · obtain ⟨p', aux_sym_8407, q', aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 aux_sym_8407)).1, _, (g.st _ _ (m a2 aux_sym_6691)).1, a3.mul aux_sym_5404, by rw [← aux_sym_6438, ← aux_sym_9087]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, aux_sym_8753 a2, a3, by rw [← aux_sym_6438]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, aux_sym_8753 a1, q, aux_sym_8753 a2, a3, by rw [a3.mul_left_eq_zero.1 aux_sym_6438]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.aux_decl_130 (aux_sym_8753 a1) o)
    refine ⟨q, aux_sym_8753 a2, p, aux_sym_8753 a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (aux_sym_6438 ▸ this))
    rw [← aux_sym_6438]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure aux_sym_3505 (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def AuxNs149 (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → AuxNs149 r r' (aux_decl_224 (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', AuxNs149 r r' (eval (b, b') '' aux_sym_123 d (aux_decl_224 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem AuxNs149.mono (h : AuxNs149 r r' S') (s : S ⊆ S') : AuxNs149 r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : aux_sym_3505 r) (ρ' : aux_sym_3505 r')
include ρ ρ'
theorem AuxNs149.z (h : AuxNs149 r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem AuxNs149.aux_sym_4111 {G : ℕ → Set (K × K')} (g : aux_sym_9391 G) (s : S ⊆ G 0) (h : AuxNs149 r r' (G (2 * k + 2))) : AuxNs149 r r' (aux_decl_224 k S) := fun u a v b => by
  have t := aux_sym_4970.aux_sym_4111 g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, aux_sym_8407, q', aux_sym_6691, aux_sym_5404, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m aux_sym_6691 aux_sym_6691)) _ (m (m aux_sym_8407 aux_sym_6691) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul aux_sym_5404)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem AuxNs149.aux_sym_374 {β : K × K'} (h : AuxNs149 r r' (eval β '' aux_sym_123 (2 ^ (2 * k + 2)) (aux_decl_224 (8 ^ (2 * k + 2)) S))) : AuxNs149 r r' (aux_decl_224 k (insert β S)) := by
  refine AuxNs149.aux_sym_4111 ρ ρ' (G := fun j => eval β '' aux_sym_123 (2 ^ j) (aux_decl_224 (8 ^ j) S)) ⟨⟨⟨_, aux_sym_123.C aux_sym_65, eval_C⟩, _, aux_sym_123.C aux_sym_173, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, aux_sym_123.up p, rfl⟩, ⟨_, aux_sym_123.up (aux_sym_123.aux_sym_191 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, aux_sym_123.up (aux_sym_123.add p q), eval_add⟩, _, aux_sym_123.up (aux_sym_123.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, aux_sym_123.X, eval_X⟩, ⟨_, aux_sym_123.C (aux_sym_363 a), eval_C⟩]
end
end aux_sym_4729.aux_sym_4970
