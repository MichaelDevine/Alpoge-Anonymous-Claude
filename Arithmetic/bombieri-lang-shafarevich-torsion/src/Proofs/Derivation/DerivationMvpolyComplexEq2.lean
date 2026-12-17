import Proofs.Measure.MeasureIntegrableIntegral
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701.AuxNs452
open Finset
variable {R σ ι : Type} [Ring R] [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

omit [DecidableEq σ] in
theorem gen (e f a b : σ → R) (h : ∀ s t, Commute (f t) (a s)) (h' : ∀ s t, Commute (e s) (b t)) :
    (∑ s, e s * a s) * (∑ t, f t * b t) + (∑ t, f t * b t) * (∑ s, e s * a s) =
      ∑ s, ∑ t, (e s * f t + f t * e s) * (b t * a s) + ∑ s, ∑ t, e s * f t * (a s * b t - b t * a s) := by
  rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun t s => f t * b t * (e s * a s)), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [(h s t).symm.mul_mul_mul_comm, (h' s t).symm.mul_mul_mul_comm]
  noncomm_ring

theorem aux_sym_4646 (e f a b : σ → R) (c : ∀ s t, e s * f t + f t * e s = if s = t then 1 else 0) (h : ∀ s t, Commute (f t) (a s)) (h' : ∀ s t, Commute (e s) (b t)) :
    (∑ s, e s * a s) * (∑ t, f t * b t) + (∑ t, f t * b t) * (∑ s, e s * a s) = ∑ s, b s * a s + ∑ s, ∑ t, e s * f t * (a s * b t - b t * a s) := by
  rw [gen e f a b h h']
  simp [c]

variable [Algebra ℂ R]
theorem aux_sym_8482 {x : R} (h : x + x = 0) : x = 0 := (smul_eq_zero.1 ((two_smul ℂ x).trans h)).resolve_left two_ne_zero

omit [DecidableEq σ] in
theorem aux_sym_1626 (e a b : σ → R) (c : ∀ s t, e s * e t + e t * e s = 0) (h : ∀ s t, Commute (e t) (a s)) (h' : ∀ s t, Commute (e s) (b t))
    (y : ∀ s t, a s * b t - b t * a s = a t * b s - b s * a t) : (∑ s, e s * a s) * (∑ t, e t * b t) + (∑ t, e t * b t) * (∑ s, e s * a s) = 0 := by
  rw [gen e e a b h h']
  simp only [c, zero_mul, sum_const_zero, zero_add]
  refine aux_sym_8482 ?_
  nth_rewrite 2 [sum_comm]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [y t s, ← add_mul, c, zero_mul]

structure aux_sym_3505 (e e' : ι ⊕ ι → R) (p p' u u' : ι → R) (h h' : ι → ι → R) : Prop where
  anti : ∀ s t, e s * e t + e t * e s = 0
  aux_sym_3280 : ∀ s t, e' s * e' t + e' t * e' s = 0
  aux_sym_1814 : ∀ s t, e s * e' t + e' t * e s = if s = t then 1 else 0
  aux_sym_538 : ∀ s i, Commute (e s) (u i) ∧ Commute (e s) (u' i) ∧ Commute (e' s) (u i) ∧ Commute (e' s) (u' i)
  aux_sym_2 : ∀ s i, Commute (e s) (p i) ∧ Commute (e s) (p' i) ∧ Commute (e' s) (p i) ∧ Commute (e' s) (p' i)
  aux_sym_10153 : ∀ i j, Commute (u i) (u j) ∧ Commute (u i) (u' j) ∧ Commute (u' i) (u' j)
  pp : ∀ i j, Commute (p i) (p j) ∧ Commute (p i) (p' j) ∧ Commute (p' i) (p' j)
  pu : ∀ i j, p i * u j - u j * p i = h i j ∧ Commute (p' i) (u j) ∧ Commute (p i) (u' j) ∧ u' j * p' i - p' i * u' j = h' i j
  aux_sym_4960 : ∀ i j, h i j = h j i ∧ h' i j = h' j i

theorem all {e e' : ι ⊕ ι → R} {p p' u u' : ι → R} {h h' : ι → ι → R} (r : aux_sym_3505 e e' p p' u u' h h') {D D' P P' L : R}
    (hD : D = ∑ i, e (.inl i) * u i - ∑ i, e (.inr i) * p' i) (hD' : D' = ∑ i, e' (.inl i) * u' i - ∑ i, e' (.inr i) * p i)
    (hP : P = ∑ i, e (.inl i) * p i + ∑ i, e (.inr i) * u' i) (hP' : P' = ∑ i, e' (.inl i) * p' i + ∑ i, e' (.inr i) * u i)
    (hL : L = ∑ i, p' i * p i + ∑ i, u' i * u i + ∑ i, ∑ j, (e (.inl i) * e' (.inr j) * h i j + e (.inr i) * e' (.inl j) * h' i j)) :
    (D * D' + D' * D = L ∧ P * P' + P' * P = L) ∧ (D * D = 0 ∧ P * P = 0 ∧ D' * D' = 0 ∧ P' * P' = 0) ∧
      D * P + P * D = 0 ∧ D * P' + P' * D = 0 ∧ P * D' + D' * P = 0 ∧ D' * P' + P' * D' = 0 := by
  have m : ∀ (e : ι ⊕ ι → R) (a b : ι → R), ∑ i, e (.inl i) * a i - ∑ i, e (.inr i) * b i = ∑ s, e s * Sum.elim a (fun i => -b i) s := fun e a b => by
    simp [sub_eq_add_neg]
  have q : ∀ (e : ι ⊕ ι → R) (a b : ι → R), ∑ i, e (.inl i) * a i + ∑ i, e (.inr i) * b i = ∑ s, e s * Sum.elim a b s := fun e a b => by simp
  rw [m] at hD hD'
  rw [q] at hP hP'
  have k : ∀ {x : R} {a b : ι → R}, (∀ i, Commute x (a i)) → (∀ i, Commute x (b i)) → ∀ s, Commute x (Sum.elim a b s) := fun ha hb s => by
    cases s; exacts [ha _, hb _]
  have a1 := fun t => k (fun i => (r.aux_sym_538 t i).1) fun i => (r.aux_sym_2 t i).2.1.neg_right
  have a2 := fun t => k (fun i => (r.aux_sym_538 t i).2.2.1) fun i => (r.aux_sym_2 t i).2.2.2.neg_right
  have aux_sym_8407 := fun t => k (fun i => (r.aux_sym_538 t i).2.1) fun i => (r.aux_sym_2 t i).1.neg_right
  have aux_sym_6691 := fun t => k (fun i => (r.aux_sym_538 t i).2.2.2) fun i => (r.aux_sym_2 t i).2.2.1.neg_right
  have c1 := fun t => k (fun i => (r.aux_sym_2 t i).1) fun i => (r.aux_sym_538 t i).2.1
  have c2 := fun t => k (fun i => (r.aux_sym_2 t i).2.2.1) fun i => (r.aux_sym_538 t i).2.2.2
  have d1 := fun t => k (fun i => (r.aux_sym_2 t i).2.1) fun i => (r.aux_sym_538 t i).1
  have d2 := fun t => k (fun i => (r.aux_sym_2 t i).2.2.2) fun i => (r.aux_sym_538 t i).2.2.1
  have e1 : ∀ i j, u i * u' j = u' j * u i := fun i j => (r.aux_sym_10153 i j).2.1
  have e2 : ∀ i j, p i * p' j = p' j * p i := fun i j => (r.pp i j).2.1
  have aux_sym_7858 : ∀ i j, p' i * u j = u j * p' i := fun i j => (r.pu i j).2.1
  have aux_sym_755 : ∀ i j, p i * u' j = u' j * p i := fun i j => (r.pu i j).2.2.1
  have aux_sym_6595 : ∀ i j, p i * u j = u j * p i + h i j := fun i j => by rw [← (r.pu i j).1, add_sub_cancel]
  have aux_sym_8197 : ∀ i j, p' i * u' j = u' j * p' i - h' i j := fun i j => by rw [← (r.pu i j).2.2.2, sub_sub_cancel]
  have s1 : ∑ i, ∑ j, e (.inl i) * e' (.inr j) * h j i = ∑ i, ∑ j, e (.inl i) * e' (.inr j) * h i j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [(r.aux_sym_4960 i j).1]
  have s2 : ∑ i, ∑ j, e (.inr i) * e' (.inl j) * h' j i = ∑ i, ∑ j, e (.inr i) * e' (.inl j) * h' i j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [(r.aux_sym_4960 i j).2]
  subst hD hD' hP hP' hL
  refine ⟨⟨?_, ?_⟩, ⟨aux_sym_8482 (aux_sym_1626 _ _ _ r.anti (fun s t => a1 t s) a1 ?_), aux_sym_8482 (aux_sym_1626 _ _ _ r.anti (fun s t => c1 t s) c1 ?_),
    aux_sym_8482 (aux_sym_1626 _ _ _ r.aux_sym_3280 (fun s t => aux_sym_6691 t s) aux_sym_6691 ?_), aux_sym_8482 (aux_sym_1626 _ _ _ r.aux_sym_3280 (fun s t => d2 t s) d2 ?_)⟩, aux_sym_1626 _ _ _ r.anti (fun s t => a1 t s) c1 ?_, ?_, ?_,
    aux_sym_1626 _ _ _ r.aux_sym_3280 (fun s t => aux_sym_6691 t s) d2 ?_⟩
  · rw [aux_sym_4646 _ _ _ _ r.aux_sym_1814 (fun s t => a2 t s) aux_sym_8407]
    simp [e1, e2, aux_sym_6595, aux_sym_8197, s1, sum_add_distrib, add_comm]
  · rw [aux_sym_4646 _ _ _ _ r.aux_sym_1814 (fun s t => c2 t s) d1]
    simp [e1, e2, aux_sym_6595, aux_sym_8197, s2, sum_add_distrib, add_comm]
  · rintro (i | i) (j | j) <;> simp [aux_sym_7858, (r.aux_sym_10153 i j).1.eq, (r.pp i j).2.2.eq]
  · rintro (i | i) (j | j) <;> simp [aux_sym_755, (r.aux_sym_10153 i j).2.2.eq, (r.pp i j).1.eq]
  · rintro (i | i) (j | j) <;> simp [aux_sym_755, (r.aux_sym_10153 i j).2.2.eq, (r.pp i j).1.eq]
  · rintro (i | i) (j | j) <;> simp [aux_sym_7858, (r.aux_sym_10153 i j).1.eq, (r.pp i j).2.2.eq]
  · rintro (i | i) (j | j) <;> simp [e1, e2, aux_sym_6595, aux_sym_8197, (r.aux_sym_4960 i j).1, (r.aux_sym_4960 i j).2]
  · rw [aux_sym_4646 _ _ _ _ r.aux_sym_1814 (fun s t => a2 t s) d1, sum_eq_zero (s := univ) (f := fun s => ∑ t, e s * e' t * _) fun s _ => sum_eq_zero fun t _ => by
      rcases s with i | i <;> rcases t with j | j <;> simp [aux_sym_7858, (r.aux_sym_10153 i j).1.eq, (r.pp i j).2.2.eq]]
    simp [aux_sym_7858]
  · rw [aux_sym_4646 _ _ _ _ r.aux_sym_1814 (fun s t => c2 t s) aux_sym_8407, sum_eq_zero (s := univ) (f := fun s => ∑ t, e s * e' t * _) fun s _ => sum_eq_zero fun t _ => by
      rcases s with i | i <;> rcases t with j | j <;> simp [aux_sym_755, (r.aux_sym_10153 i j).2.2.eq, (r.pp i j).1.eq]]
    simp [aux_sym_755]
  · rintro (i | i) (j | j) <;> simp [e1, e2, aux_sym_6595, aux_sym_8197, (r.aux_sym_4960 i j).1, (r.aux_sym_4960 i j).2]

omit [Fintype σ] in
theorem aux_decl_266 (i j : σ) (F : MvPolynomial σ ℂ) : MvPolynomial.pderiv i (MvPolynomial.pderiv j F) = MvPolynomial.pderiv j (MvPolynomial.pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g a b => simp only [map_add, a, b]
  | mul_X f k a =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, a, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ring
end aux_sym_4033.aux_sym_8701.AuxNs452

namespace aux_sym_4033.aux_sym_8701
open MvPolynomial
theorem AuxNs452.aux_sym_1168 {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {M : AuxNs400 n S} (l : M.MvpolyComplexNormStruct2) (F : aux_sym_7951 n) :
    AuxNs452.aux_sym_3505 M.e M.e' M.p M.p' (fun i => M.m (pderiv i F)) (fun i => M.m' (pderiv i F)) (fun i j => M.m (pderiv i (pderiv j F))) fun i j => M.m' (pderiv i (pderiv j F)) :=
  ⟨M.aux_sym_1814.anti, M.aux_sym_1814.aux_sym_3280, M.aux_sym_1814.aux_sym_1814, fun s _ => l.em s _, l.aux_sym_2, fun _ _ => l.mm _ _, l.pp, fun i _ => l.pm i _,
    fun i j => ⟨congrArg M.m (AuxNs452.aux_decl_266 i j F), congrArg M.m' (AuxNs452.aux_decl_266 i j F)⟩⟩

theorem aux_lem_25872 : AuxNs263 → mvpolySumDef_2 := fun l n S _ _ M F _ hL => (AuxNs452.all (AuxNs452.aux_sym_1168 (l n S M) F) rfl rfl rfl rfl hL).1
end aux_sym_4033.aux_sym_8701
