module

public import Proofs.Finset.LogFinsetCard13

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def AuxNs449 (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem log_finset_le_lem_19 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → AuxNs449 S c x) (q : P) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (AuxNs449 (insert q S) c x) * T x) y) ≤
      F.val (aux_sym_2072 T y) + (aux_sym_8658 (y '' (insert q S : Finset P)) - aux_sym_8658 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← aux_eq_lem_8783 F, ← aux_eq_lem_8783 F]
  refine le_trans (F.aux_sym_81 (AuxNs451.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.log_finset_le_lem_29 T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : AuxNs449 (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v aux_sym_6589 => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v aux_sym_6589]
  simp only [aux_eq_lem_4920 h, aux_eq_lem_12529, ite_mul, one_mul, zero_mul]

theorem log_finset_le_lem_37 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → AuxNs449 S c x) (R : Finset P) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x) y) ≤
      F.val (aux_sym_2072 T y) + (aux_sym_8658 (y '' (R ∪ S : Finset P)) - aux_sym_8658 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => aux_sym_294 (AuxNs449 (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, aux_eq_lem_2840 (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := log_finset_le_lem_19 F y (fun x => aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => aux_lem_6364 (left_ne_zero_of_mul hx)) q
    have e : (fun x => aux_sym_294 (AuxNs449 (insert q R ∪ S) c x) * T x) =
        fun x => aux_sym_294 (AuxNs449 (insert q (R ∪ S)) c x) * (aux_sym_294 (AuxNs449 (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← aux_eq_lem_15625, insert_union]
      congr 1
      exact aux_eq_lem_4920 ⟨fun h => ⟨h, fun u hu v aux_sym_6589 => h u (mem_insert_of_mem hu) v (mem_insert_of_mem aux_sym_6589)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem log_card_le_of_finset_lem_31 (F : Flat) (y : P → AuxNs119) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, AuxNs449 (S b) (c b) x)
    (β : Finset B) :
    F.val (aux_sym_2072 (fun x => aux_sym_294 (∀ b ∈ β, AuxNs449 (S' b) (c b) x) * T x) y) ≤
      F.val (aux_sym_2072 T y) + (∑ b ∈ β, (aux_sym_8658 (y '' S' b) - aux_sym_8658 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := log_finset_le_lem_37 F y (fun x => aux_sym_294 (∀ b ∈ β, AuxNs449 (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (aux_sym_10652 b)] at h
    simp only [forall_mem_insert, aux_eq_lem_15625, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem of_finset_lem_8 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : aux_decl_381 w f x ≠ 0) : AuxNs449 S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v aux_sym_6589 => (key u hu).trans (key v aux_sym_6589).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem eq_of_finset_lem_19 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    aux_decl_381 w (fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      aux_sym_294 (∀ b, AuxNs449 (S' b) (c b) x) * aux_decl_381 w f x := by
  simp only [aux_decl_381, mul_sum, prod_mul_distrib, prod_eq_lem_128]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, AuxNs449 (S' b) (c b) x := by
    refine ⟨fun k b u hu v aux_sym_6589 => (k u b hu).trans (k v b aux_sym_6589).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (aux_sym_10652 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [aux_eq_lem_4920 key]
  ring

theorem log_card_le_of_finset_lem_30 [Fintype H] [Fintype B] (F : Flat) (y : P → AuxNs119) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (aux_sym_10652 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (aux_sym_2072 (aux_decl_381 w fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (aux_sym_2072 (aux_decl_381 w f) y) + (∑ b, (aux_sym_8658 (y '' S' b) - aux_sym_8658 (y '' S b))) * Real.log (Fintype.card M) := by
  have h := log_card_le_of_finset_lem_31 F y (aux_decl_381 w f) c hS aux_sym_10652 (fun x hx b => of_finset_lem_8 (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (eq_of_finset_lem_19 w hS aux_sym_10652 hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem ne_zero_of_finset_lem_35 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (aux_sym_10652 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (aux_decl_381 w fun p h x => f p h x * aux_sym_294 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : aux_decl_381 w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [eq_of_finset_lem_19 w hS aux_sym_10652 hf, h]; simp)

end aux_sym_4249.AuxNs65.aux_sym_9906
