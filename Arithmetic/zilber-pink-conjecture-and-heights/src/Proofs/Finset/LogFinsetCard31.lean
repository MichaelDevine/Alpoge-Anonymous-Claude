module

public import Proofs.Finset.LogFinsetCard38

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def AuxNs449 (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem log_finset_le_lem_19 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → AuxNs449 S c x) (q : P) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (AuxNs449 (insert q S) c x) * T x) y) ≤
      F.val (aux_sym_2072 T y) +
        (aux_sym_8658 (y '' (insert q S : Finset P)) - aux_sym_8658 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← aux_eq_lem_8783 F y, ← aux_eq_lem_8783 F y]
  refine (F.aux_sym_81 (AuxNs451.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.log_finset_le_lem_29 T y S hS c hT q)
  dsimp only
  rw [aux_sym_294, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v aux_sym_6589 => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v aux_sym_6589).symm

theorem log_finset_le_lem_37 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → AuxNs449 S c x) (R : Finset P) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x) y) ≤
      F.val (aux_sym_2072 T y) +
        (aux_sym_8658 (y '' (R ∪ S : Finset P)) - aux_sym_8658 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => aux_sym_294 (AuxNs449 (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, aux_eq_lem_2840 (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := log_finset_le_lem_19 F y (fun x => aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => aux_lem_6364 (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => aux_sym_294 (AuxNs449 (insert a (R ∪ S)) c x) * (aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x)) =
        fun x => aux_sym_294 (AuxNs449 (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← aux_eq_lem_15625, insert_union, aux_eq_lem_4920 (and_iff_left_of_imp fun h u hu v aux_sym_6589 =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem aux_sym_6589))]
    rw [h2, ← insert_union] at h1
    linarith

theorem log_card_le_of_finset_lem_31 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, AuxNs449 (S b) (c b) x)
    (β : Finset B) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (∀ b ∈ β, AuxNs449 (S' b) (c b) x) * T x) y) ≤
      F.val (aux_sym_2072 T y) +
        (∑ b ∈ β, (aux_sym_8658 (y '' S' b) - aux_sym_8658 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := log_finset_le_lem_37 F y (fun x => aux_sym_294 (∀ b ∈ β, AuxNs449 (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => aux_sym_294 (AuxNs449 (S' a) (c a) x) *
        (aux_sym_294 (∀ b ∈ β, AuxNs449 (S' b) (c b) x) * T x)) =
        fun x => aux_sym_294 (∀ b ∈ insert a β, AuxNs449 (S' b) (c b) x) * T x := funext fun x => by
      rw [aux_eq_lem_4920 (forall_mem_insert _ _ _), aux_eq_lem_15625, mul_assoc]
    rw [union_eq_left.2 (aux_sym_10652 a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem eq_of_finset_lem_19 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    aux_decl_381 w (fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      aux_sym_294 (∀ b, AuxNs449 (S' b) (c b) x) * aux_decl_381 w f x := by
  unfold aux_decl_381
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prod_eq_lem_128]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, AuxNs449 (S' b) (c b) x :=
    ⟨fun H b u hu v aux_sym_6589 => (H u b hu).trans (H v b aux_sym_6589).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (aux_sym_10652 b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [aux_eq_lem_4920 key]
  ring

theorem log_card_le_of_finset_lem_30 [Fintype H] [Fintype B] (F : Flat) (y : P → AuxNs119) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (aux_sym_2072 (aux_decl_381 w fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (aux_sym_2072 (aux_decl_381 w f) y) +
        (∑ b, (aux_sym_8658 (y '' S' b) - aux_sym_8658 (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := log_card_le_of_finset_lem_31 F y (aux_decl_381 w f) c hS aux_sym_10652 (fun x hx b u hu v aux_sym_6589 => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v aux_sym_6589 h _ (hp v (mem_univ v))).symm) univ
  have h2 : (aux_decl_381 w fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => aux_sym_294 (∀ b ∈ univ, AuxNs449 (S' b) (c b) x) * aux_decl_381 w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact eq_of_finset_lem_19 w hS aux_sym_10652 hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem ne_zero_of_finset_lem_35 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (aux_sym_10652 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (aux_decl_381 w fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    aux_decl_381 w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [eq_of_finset_lem_19 w hS aux_sym_10652 hf x, h]
  simp

end aux_sym_4249.AuxNs65.aux_sym_9906
