import Proofs.ArtinGalois.LinearRecurrenceNs142ConvexMeasureCone

namespace LinearRecurrenceNs142

abbrev primeDef_58 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev LogPlacedTensorCost (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem LinearRecurrenceNs8.abs_lt_lem_328 : ∀ {a b : LinearRecurrenceNs8}, a.tensorLiouvilleDef_16 = b.tensorLiouvilleDef_16 → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [LinearRecurrenceNs8.tensorLiouvilleDef_16]
  | nat i => intro b h; cases b <;> simp_all [LinearRecurrenceNs8.tensorLiouvilleDef_16]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [LinearRecurrenceNs8.tensorLiouvilleDef_16] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [LinearRecurrenceNs8.tensorLiouvilleDef_16] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [LinearRecurrenceNs8.tensorLiouvilleDef_16] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [LinearRecurrenceNs8.tensorLiouvilleDef_16] at h
    rw [ih h]

theorem LinearRecurrenceNs106.abs_lt_lem_328 : ∀ {a b : LinearRecurrenceNs106}, a.tensorLiouvilleDef_16 = b.tensorLiouvilleDef_16 → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [LinearRecurrenceNs8.abs_lt_lem_328 h.1, LinearRecurrenceNs8.abs_lt_lem_328 h.2]
  | base a =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [LinearRecurrenceNs8.abs_lt_lem_328 h]
  | int a =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [LinearRecurrenceNs8.abs_lt_lem_328 h]
  | not a ih =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [ih h]
  | core_arithmetic_eq_lem_22754 l a ih =>
    intro b h; cases b <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def LinearRecurrenceNs48 (F : LogPlacedTensorCost A) : Prop :=
  ∃ t : A → LinearRecurrenceNs8, Computable (fun a => (t a).tensorLiouvilleDef_16) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace LinearRecurrenceNs48

variable {F G : LogPlacedTensorCost A}

theorem core_arithmetic_eq_lem_216 (h : LinearRecurrenceNs48 F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : LinearRecurrenceNs48 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : LinearRecurrenceNs48 F) {g : B → A} (hg : Computable g) : LinearRecurrenceNs48 fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem polynomialRingsDef_42 {i : A → ℕ} (hi : Computable i) : LinearRecurrenceNs48 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {i : A → ℕ} (hi : Computable i) : LinearRecurrenceNs48 fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs48 fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs8.eval]⟩

theorem mul (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs48 fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs8.eval]⟩

theorem mvpoly_poly_eq_lem_14 (h : LinearRecurrenceNs48 F) : LinearRecurrenceNs48 fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) ht,
    fun a p _ v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem core_arithmetic_eq_lem_90 (h : LinearRecurrenceNs48 F) : LinearRecurrenceNs48 fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 5) ht,
    fun a p _ v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem core_arithmetic_prop_lem_12 (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs48 fun a p _ v => F a p v - G a p v :=
  (h.add h'.mvpoly_poly_eq_lem_14).core_arithmetic_eq_lem_216 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem core_arithmetic_eq_lem_300 (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs48 fun a p _ v => F a p v / G a p v :=
  (h.mul h'.core_arithmetic_eq_lem_90).core_arithmetic_eq_lem_216 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem mvpoly_poly_eq_lem_20 : LinearRecurrenceNs48 fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 0)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_zero

theorem mvpoly_poly_eq_lem : LinearRecurrenceNs48 fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_one

theorem linear_recurrence_eq_lem_8 (n : ℕ) [n.AtLeastTwo] : LinearRecurrenceNs48 fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : LinearRecurrenceNs48 fun a p _ _ => (i a : PadicAlgCl p) :=
  ((polynomial_rings_eq_of_mvpoly_poly_lem_4 (LinearRecurrenceNatNs8.computable_eq_lem_8 hi)).core_arithmetic_prop_lem_12 (polynomial_rings_eq_of_mvpoly_poly_lem_4 (LinearRecurrenceNatNs8.computable_eq_lem_8 (LinearRecurrenceNatNs8.computable_eq_lem_508 hi)))).core_arithmetic_eq_lem_216 fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem computable_eq_lem_50 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) :
    LinearRecurrenceNs48 fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (LinearRecurrenceNatNs8.computable_eq_lem_50 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem linear_recurrence_eq_of_computable_lem_2 {F : LogPlacedTensorCost (A × B)} (h : LinearRecurrenceNs48 F) {l : A → List B} (hl : Computable l) :
    LinearRecurrenceNs48 fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 0).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem linear_recurrence_eq_of_computable_lem_4 {F : LogPlacedTensorCost (A × B)} (h : LinearRecurrenceNs48 F) {l : A → List B} (hl : Computable l) :
    LinearRecurrenceNs48 fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 1).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : LinearRecurrenceNs48 F) {n : A → ℕ} (hn : Computable n) : LinearRecurrenceNs48 fun a p _ v => F a p v ^ n a :=
  (linear_recurrence_eq_of_computable_lem_4 (h.comp (Computable.fst (β := ℕ))) (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ _ => by simp

theorem sum_mem_of_computable_lem {F : LogPlacedTensorCost (A × ℕ)} (h : LinearRecurrenceNs48 F) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs48 fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (linear_recurrence_eq_of_computable_lem_2 h (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ _ => rfl

theorem sum_eq_lem_2318 {ι : Type} [Fintype ι] {F : ι → LogPlacedTensorCost A} (h : ∀ i, LinearRecurrenceNs48 (F i)) :
    LinearRecurrenceNs48 fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, LinearRecurrenceNs48 fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact mvpoly_poly_eq_lem_20
  | insert i s hi ih => exact ((h i).add ih).core_arithmetic_eq_lem_216 fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem prod_eq_lem_138 {ι : Type} [Fintype ι] {F : ι → LogPlacedTensorCost A} (h : ∀ i, LinearRecurrenceNs48 (F i)) :
    LinearRecurrenceNs48 fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, LinearRecurrenceNs48 fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact mvpoly_poly_eq_lem
  | insert i s hi ih => exact ((h i).mul ih).core_arithmetic_eq_lem_216 fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs10 fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs106.IsSaturated]⟩

theorem ArtinGaloisStruct12 (h : LinearRecurrenceNs48 F) :
    LinearRecurrenceNs10 fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 1) ht,
    fun a p _ v => by simp only [h, LinearRecurrenceNs106.IsSaturated]⟩

theorem linear_recurrence_eq_lem_4 (h : LinearRecurrenceNs48 F) :
    LinearRecurrenceNs10 fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) ht,
    fun a p _ v => by simp only [h, LinearRecurrenceNs106.IsSaturated]⟩

end LinearRecurrenceNs48

end LinearRecurrenceNs142
