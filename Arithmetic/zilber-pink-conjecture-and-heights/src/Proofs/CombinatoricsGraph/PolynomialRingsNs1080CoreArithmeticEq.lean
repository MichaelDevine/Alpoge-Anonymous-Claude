import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1080
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def core_arithmetic_eq_lem_154 : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => core_arithmetic_eq_lem_154 k S ∪ image2 (· + ·) (core_arithmetic_eq_lem_154 k S) (core_arithmetic_eq_lem_154 k S) ∪ image2 (· * ·) (core_arithmetic_eq_lem_154 k S) (core_arithmetic_eq_lem_154 k S) ∪ (- ·) '' core_arithmetic_eq_lem_154 k S ∪ (·⁻¹) '' core_arithmetic_eq_lem_154 k S
theorem up (h : a ∈ core_arithmetic_eq_lem_154 j S) (l : j ≤ k := by omega) : a ∈ core_arithmetic_eq_lem_154 k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem coeff_eq_lem_2 : 0 ∈ core_arithmetic_eq_lem_154 k S := up (j := 0) (.inl rfl)
theorem coreArithmeticDef_42 : 1 ∈ core_arithmetic_eq_lem_154 k S := up (j := 0) (.inr (.inl rfl))
theorem ArtinGaloisStruct12 (h : a ∈ S) : a ∈ core_arithmetic_eq_lem_154 k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ core_arithmetic_eq_lem_154 k S) (q : b ∈ core_arithmetic_eq_lem_154 k S) : a + b ∈ core_arithmetic_eq_lem_154 (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ core_arithmetic_eq_lem_154 k S) (q : b ∈ core_arithmetic_eq_lem_154 k S) : a * b ∈ core_arithmetic_eq_lem_154 (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem mvpoly_poly_eq_lem_14 (p : a ∈ core_arithmetic_eq_lem_154 k S) : -a ∈ core_arithmetic_eq_lem_154 (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem core_arithmetic_eq_lem_90 (p : a ∈ core_arithmetic_eq_lem_154 k S) : a⁻¹ ∈ core_arithmetic_eq_lem_154 (k + 1) S := .inr ⟨a, p, rfl⟩
theorem core_arithmetic_prop_lem_12 (p : a ∈ core_arithmetic_eq_lem_154 k S) (q : b ∈ core_arithmetic_eq_lem_154 k S) : a - b ∈ core_arithmetic_eq_lem_154 (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (mvpoly_poly_eq_lem_14 q)
theorem abs_le_lem_2022 (h : S ⊆ core_arithmetic_eq_lem_154 j S') : core_arithmetic_eq_lem_154 k S ⊆ core_arithmetic_eq_lem_154 (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [coeff_eq_lem_2, coreArithmeticDef_42, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), mvpoly_poly_eq_lem_14 (t p), core_arithmetic_eq_lem_90 (t p)]
theorem matrix_linear_subset_lem_88 (h : S ⊆ S') : core_arithmetic_eq_lem_154 k S ⊆ core_arithmetic_eq_lem_154 k S' := fun _ a => up (abs_le_lem_2022 (j := 0) (fun _ b => ArtinGaloisStruct12 (h b)) a)
theorem card_abs_sum_mem_lem_4 (h : S.Finite) : (core_arithmetic_eq_lem_154 k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ core_arithmetic_eq_lem_154 k S) : ∑ i ∈ s, x i ∈ core_arithmetic_eq_lem_154 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact coeff_eq_lem_2
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ core_arithmetic_eq_lem_154 k S) : ∏ i ∈ s, x i ∈ core_arithmetic_eq_lem_154 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact coreArithmeticDef_42
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ core_arithmetic_eq_lem_154 k S) (n : ℕ) : a ^ n ∈ core_arithmetic_eq_lem_154 (k + n) S := by simpa using sum_prod_mem_of_mvpoly_poly_lem (s := .range n) fun _ _ => h
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (n : ℕ) : (n : A) ∈ core_arithmetic_eq_lem_154 n S := by simpa using core_arithmetic_prop_lem_8 (k := 0) (S := S) (s := .range n) fun _ _ => coreArithmeticDef_42
omit [Inv A] in
def CombinatoricsGraphNs8 (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem CombinatoricsGraphNs8.mono (h : f ∈ CombinatoricsGraphNs8 d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ CombinatoricsGraphNs8 e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem CombinatoricsGraphNs8.fin (h : S.Finite) : (CombinatoricsGraphNs8 d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace CombinatoricsGraphNs8
theorem up (h : f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ CombinatoricsGraphNs8 e (core_arithmetic_eq_lem_154 k S) := mono h (fun _ a => PolynomialRingsNs1080.up a l') l
theorem prod_eq_lem_2 (h : a ∈ core_arithmetic_eq_lem_154 k S) (l : i ≤ d := by omega) : monomial i a ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, coeff_eq_lem_2]⟩
theorem C (h : a ∈ core_arithmetic_eq_lem_154 k S) : C a ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) := prod_eq_lem_2 h
theorem mvpoly_poly_eq_lem_20 : (0 : A[X]) ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) := ⟨Nat.zero_le _, fun _ => coeff_eq_lem_2⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) := prod_eq_lem_2 coreArithmeticDef_42
variable (p : f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S))
include p
theorem add (q : g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S)) : f + g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ PolynomialRingsNs1080.add (p.2 i) (q.2 i)⟩
theorem mvpoly_poly_eq_lem_14 : -f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ PolynomialRingsNs1080.mvpoly_poly_eq_lem_14 (p.2 i)⟩
theorem core_arithmetic_prop_lem_12 (q : g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S)) : f - g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (mvpoly_poly_eq_lem_14 q)
theorem sum_iff_lem (h : a ∈ core_arithmetic_eq_lem_154 k S) : Polynomial.C a * f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ PolynomialRingsNs1080.mul h (p.2 i)⟩
theorem mul (q : g ∈ CombinatoricsGraphNs8 e (core_arithmetic_eq_lem_154 k S)) : f * g ∈ CombinatoricsGraphNs8 (d + e) (core_arithmetic_eq_lem_154 (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact PolynomialRingsNs1080.up (core_arithmetic_prop_lem_8 fun x _ => PolynomialRingsNs1080.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact coeff_eq_lem_2⟩
theorem deriv_sum_eq_of_coeff_lem : derivative f ∈ CombinatoricsGraphNs8 (d - 1) (core_arithmetic_eq_lem_154 (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact PolynomialRingsNs1080.mul (PolynomialRingsNs1080.up (p.2 _)) (PolynomialRingsNs1080.up (polynomial_rings_eq_of_mvpoly_poly_lem_4 _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact coeff_eq_lem_2⟩
theorem ev (h : a ∈ core_arithmetic_eq_lem_154 k S) : f.eval a ∈ core_arithmetic_eq_lem_154 (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact PolynomialRingsNs1080.up (core_arithmetic_prop_lem_8 (k := k + d + 1) fun i m => PolynomialRingsNs1080.mul (PolynomialRingsNs1080.up (p.2 i)) (PolynomialRingsNs1080.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (q : g ∈ CombinatoricsGraphNs8 1 (core_arithmetic_eq_lem_154 k S)) : f.comp g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (PolynomialRingsNs1080.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem core_arithmetic_eq_lem_300 [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) → f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S) → f.degree < n →
    ∃ q ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 4 * n) S), ∃ r ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, mvpoly_poly_eq_lem_20, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, mvpoly_poly_eq_lem_20, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact PolynomialRingsNs1080.core_arithmetic_prop_lem_12 (PolynomialRingsNs1080.up (p.2 i)) (PolynomialRingsNs1080.mul (p.2 _) (by split_ifs; exacts [a.2 _, coeff_eq_lem_2]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (prod_eq_lem_2 (PolynomialRingsNs1080.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end CombinatoricsGraphNs8
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.core_arithmetic_eq_lem_90 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.coeff_le_lem_2 (h : Z S) (p : f ∈ CombinatoricsGraphNs8 d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.core_arithmetic_eq_lem_90 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem matrix_linear_prop_of_mvpoly_poly_lem_276 (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure PolynomialRingsNs1974 {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem PolynomialRingsNs1974.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : PolynomialRingsNs1974 G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem mvpoly_poly_exists_lem_126 {G : ℕ → Set (K × K')} (g : PolynomialRingsNs1974 G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ core_arithmetic_eq_lem_154 k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have core_arithmetic_eq_lem_20322 : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (core_arithmetic_eq_lem_20322 a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, polynomial_rings_le_lem_1128⟩ := t _ a
    · exact ⟨p, core_arithmetic_eq_lem_20322 a1, q, core_arithmetic_eq_lem_20322 a2, a3, polynomial_rings_le_lem_1128⟩
    · obtain ⟨p', mvpoly_poly_eq_lem_1986, q', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 polynomial_rings_eq_lem_4406)).2.2 _ (m mvpoly_poly_eq_lem_1986 a2)).1, _, (g.st _ _ (m a2 polynomial_rings_eq_lem_4406)).1, a3.mul polynomial_rings_eq_lem_3516, by rw [← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; ring⟩
    · obtain ⟨p', mvpoly_poly_eq_lem_1986, q', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 mvpoly_poly_eq_lem_1986)).1, _, (g.st _ _ (m a2 polynomial_rings_eq_lem_4406)).1, a3.mul polynomial_rings_eq_lem_3516, by rw [← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, core_arithmetic_eq_lem_20322 a2, a3, by rw [← polynomial_rings_le_lem_1128]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, core_arithmetic_eq_lem_20322 a1, q, core_arithmetic_eq_lem_20322 a2, a3, by rw [a3.mul_left_eq_zero.1 polynomial_rings_le_lem_1128]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.core_arithmetic_eq_lem_90 (core_arithmetic_eq_lem_20322 a1) o)
    refine ⟨q, core_arithmetic_eq_lem_20322 a2, p, core_arithmetic_eq_lem_20322 a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (polynomial_rings_le_lem_1128 ▸ this))
    rw [← polynomial_rings_le_lem_1128]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure PolynomialRingsNs756 (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def ConvexMeasureSitesNs2 (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → ConvexMeasureSitesNs2 r r' (core_arithmetic_eq_lem_154 (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', ConvexMeasureSitesNs2 r r' (eval (b, b') '' CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem ConvexMeasureSitesNs2.mono (h : ConvexMeasureSitesNs2 r r' S') (s : S ⊆ S') : ConvexMeasureSitesNs2 r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : PolynomialRingsNs756 r) (ρ' : PolynomialRingsNs756 r')
include ρ ρ'
theorem ConvexMeasureSitesNs2.z (h : ConvexMeasureSitesNs2 r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem ConvexMeasureSitesNs2.mvpoly_poly_exists_lem_126 {G : ℕ → Set (K × K')} (g : PolynomialRingsNs1974 G) (s : S ⊆ G 0) (h : ConvexMeasureSitesNs2 r r' (G (2 * k + 2))) : ConvexMeasureSitesNs2 r r' (core_arithmetic_eq_lem_154 k S) := fun u a v b => by
  have t := PolynomialRingsNs1080.mvpoly_poly_exists_lem_126 g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, mvpoly_poly_eq_lem_1986, q', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406)) _ (m (m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul polynomial_rings_eq_lem_3516)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem ConvexMeasureSitesNs2.matrix_linear_eq_lem_220 {β : K × K'} (h : ConvexMeasureSitesNs2 r r' (eval β '' CombinatoricsGraphNs8 (2 ^ (2 * k + 2)) (core_arithmetic_eq_lem_154 (8 ^ (2 * k + 2)) S))) : ConvexMeasureSitesNs2 r r' (core_arithmetic_eq_lem_154 k (insert β S)) := by
  refine ConvexMeasureSitesNs2.mvpoly_poly_exists_lem_126 ρ ρ' (G := fun j => eval β '' CombinatoricsGraphNs8 (2 ^ j) (core_arithmetic_eq_lem_154 (8 ^ j) S)) ⟨⟨⟨_, CombinatoricsGraphNs8.C coeff_eq_lem_2, eval_C⟩, _, CombinatoricsGraphNs8.C coreArithmeticDef_42, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, CombinatoricsGraphNs8.up p, rfl⟩, ⟨_, CombinatoricsGraphNs8.up (CombinatoricsGraphNs8.mvpoly_poly_eq_lem_14 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, CombinatoricsGraphNs8.up (CombinatoricsGraphNs8.add p q), eval_add⟩, _, CombinatoricsGraphNs8.up (CombinatoricsGraphNs8.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, CombinatoricsGraphNs8.X, eval_X⟩, ⟨_, CombinatoricsGraphNs8.C (ArtinGaloisStruct12 a), eval_C⟩]
end
end PureShimuraBounds.PolynomialRingsNs1080
