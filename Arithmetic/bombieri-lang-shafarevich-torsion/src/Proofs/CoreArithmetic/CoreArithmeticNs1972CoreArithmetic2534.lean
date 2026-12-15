import Proofs.ArtinGalois.LinearRecurrenceNs142ConvexMeasureCone

namespace LinearRecurrenceNs142.CoreArithmeticNs1972

abbrev coreArithmeticDef_2534 (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev coreArithmeticDef_2126 (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def MatrixLinearNs74 (F : coreArithmeticDef_2534 A) : Prop :=
  ∃ t : A → LinearRecurrenceNs8, Computable (fun a => (t a).tensorLiouvilleDef_16) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace MatrixLinearNs74

variable {F G : coreArithmeticDef_2534 A}

theorem core_arithmetic_eq_lem_216 (h : MatrixLinearNs74 F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : MatrixLinearNs74 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : MatrixLinearNs74 F) {g : B → A} (hg : Computable g) : MatrixLinearNs74 fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem polynomialRingsDef_42 {i : A → ℕ} (hi : Computable i) : MatrixLinearNs74 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {i : A → ℕ} (hi : Computable i) : MatrixLinearNs74 fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : MatrixLinearNs74 F) (h' : MatrixLinearNs74 G) : MatrixLinearNs74 fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a Ω _ v => by simp only [h, h', LinearRecurrenceNs8.eval]⟩

theorem mul (h : MatrixLinearNs74 F) (h' : MatrixLinearNs74 G) : MatrixLinearNs74 fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a Ω _ v => by simp only [h, h', LinearRecurrenceNs8.eval]⟩

theorem mvpoly_poly_eq_lem_14 (h : MatrixLinearNs74 F) : MatrixLinearNs74 fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem core_arithmetic_eq_lem_90 (h : MatrixLinearNs74 F) : MatrixLinearNs74 fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs74 F) (h' : MatrixLinearNs74 G) : MatrixLinearNs74 fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.mvpoly_poly_eq_lem_14).core_arithmetic_eq_lem_216 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem core_arithmetic_eq_lem_300 (h : MatrixLinearNs74 F) (h' : MatrixLinearNs74 G) : MatrixLinearNs74 fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.core_arithmetic_eq_lem_90).core_arithmetic_eq_lem_216 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem mvpoly_poly_eq_lem_20 : MatrixLinearNs74 fun (_ : A) Ω _ _ => (0 : Ω) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 0)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_zero

theorem mvpoly_poly_eq_lem : MatrixLinearNs74 fun (_ : A) Ω _ _ => (1 : Ω) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_one

theorem linear_recurrence_eq_of_computable_lem_2 {F : coreArithmeticDef_2534 (A × B)} (h : MatrixLinearNs74 F) {l : A → List B} (hl : Computable l) :
    MatrixLinearNs74 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 0).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem linear_recurrence_eq_of_computable_lem_4 {F : coreArithmeticDef_2534 (A × B)} (h : MatrixLinearNs74 F) {l : A → List B} (hl : Computable l) :
    MatrixLinearNs74 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 1).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : MatrixLinearNs74 F) {n : A → ℕ} (hn : Computable n) : MatrixLinearNs74 fun a Ω _ v => F a Ω v ^ n a :=
  (linear_recurrence_eq_of_computable_lem_4 (h.comp (Computable.fst (β := ℕ))) (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ _ => by simp

theorem sum_mem_of_computable_lem {F : A → coreArithmeticDef_2534 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : MatrixLinearNs74 fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    MatrixLinearNs74 fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (linear_recurrence_eq_of_computable_lem_2 h (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ _ => rfl

theorem sum_eq_lem_2318 {ι : Type} [Fintype ι] {F : ι → coreArithmeticDef_2534 A} (h : ∀ i, MatrixLinearNs74 (F i)) :
    MatrixLinearNs74 fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, MatrixLinearNs74 fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact mvpoly_poly_eq_lem_20
  | insert i s hi ih => exact ((h i).add ih).core_arithmetic_eq_lem_216 fun _ _ _ _ => by rw [Finset.sum_insert hi]

end MatrixLinearNs74

def CoreArithmeticNs2920 (R : coreArithmeticDef_2126 A) : Prop :=
  ∃ φ : A → LinearRecurrenceNs106, Computable (fun a => (φ a).tensorLiouvilleDef_16) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).MatrixLinearNs622 P O v

namespace CoreArithmeticNs2920

variable {F G : coreArithmeticDef_2534 A} {R S : coreArithmeticDef_2126 A}

theorem core_arithmetic_eq_lem_15498 (h : CoreArithmeticNs2920 R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : CoreArithmeticNs2920 S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : MatrixLinearNs74 F) (h' : MatrixLinearNs74 G) : CoreArithmeticNs2920 fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a Ω _ P O v => by simp only [h, h', LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem ArtinGaloisStruct12 (h : MatrixLinearNs74 F) : CoreArithmeticNs2920 fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem int (h : MatrixLinearNs74 F) : CoreArithmeticNs2920 fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem core_arithmetic_eq_lem_174 (h : CoreArithmeticNs2920 R) : CoreArithmeticNs2920 fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem core_arithmetic_eq_lem_264 (h : CoreArithmeticNs2920 R) (h' : CoreArithmeticNs2920 S) : CoreArithmeticNs2920 fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40 hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem core_arithmetic_eq_lem_128 (h : CoreArithmeticNs2920 R) (h' : CoreArithmeticNs2920 S) : CoreArithmeticNs2920 fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ _ _ => by tauto

theorem core_arithmetic_eq_lem_240 (h : CoreArithmeticNs2920 R) (h' : CoreArithmeticNs2920 S) : CoreArithmeticNs2920 fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : CoreArithmeticNs2920 fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    CoreArithmeticNs2920 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNatNs8.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem core_arithmetic_exists_lem_158 {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : CoreArithmeticNs2920 fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    CoreArithmeticNs2920 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.core_arithmetic_eq_lem_15498 fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.core_arithmetic_eq_lem_15498 fun a Ω _ P O v => ?_))).core_arithmetic_eq_lem_15498 fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem core_arithmetic_lt_of_computable_lem {R : A → coreArithmeticDef_2126 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : CoreArithmeticNs2920 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    CoreArithmeticNs2920 fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (LinearRecurrenceNatNs8.foldr (LinearRecurrenceNatNs8.computable_eq_lem_14 hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs106.eq (.nat 0) (.nat 0)).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (hφ.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [LinearRecurrenceNs106.MatrixLinearNs622]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem core_arithmetic_exists_of_computable_lem_4 {R : A → coreArithmeticDef_2126 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : CoreArithmeticNs2920 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    CoreArithmeticNs2920 fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (core_arithmetic_lt_of_computable_lem (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 (by simp)

theorem core_arithmetic_eq_lem_23606 {I : Type} [Finite I] {R : I → coreArithmeticDef_2126 A} (h : ∀ i, CoreArithmeticNs2920 (R i)) :
    CoreArithmeticNs2920 fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, CoreArithmeticNs2920 fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).core_arithmetic_eq_lem_15498 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq MatrixLinearNs74.mvpoly_poly_eq_lem_20 MatrixLinearNs74.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_15498 (by simp)
  | insert i s _ ih => exact ((h i).core_arithmetic_eq_lem_264 ih).core_arithmetic_eq_lem_15498 (by simp)

end CoreArithmeticNs2920

macro "tac_step_4" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine MatrixLinearNs74.polynomialRingsDef_42 ?_
    | refine MatrixLinearNs74.mul ?_ ?_
    | refine MatrixLinearNs74.add ?_ ?_
    | refine MatrixLinearNs74.pow ?_ ?_
    | refine MatrixLinearNs74.core_arithmetic_eq_lem_300 ?_ ?_
    | refine MatrixLinearNs74.mvpoly_poly_eq_lem_14 ?_
    | refine MatrixLinearNs74.core_arithmetic_eq_lem_90 ?_
    | exact MatrixLinearNs74.mvpoly_poly_eq_lem_20
    | exact MatrixLinearNs74.mvpoly_poly_eq_lem
    | refine MatrixLinearNs74.polynomial_rings_eq_of_mvpoly_poly_lem_4 ?_
    | refine MatrixLinearNs74.sum_mem_of_computable_lem ?_ ?_
    | refine MatrixLinearNs74.sum_eq_lem_2318 fun _ => ?_
    | refine CoreArithmeticNs2920.core_arithmetic_eq_lem_264 ?_ ?_
    | refine CoreArithmeticNs2920.core_arithmetic_eq_lem_128 ?_ ?_
    | refine CoreArithmeticNs2920.core_arithmetic_eq_lem_174 ?_
    | refine CoreArithmeticNs2920.eq ?_ ?_
    | refine CoreArithmeticNs2920.ArtinGaloisStruct12 ?_
    | refine CoreArithmeticNs2920.int ?_
    | refine CoreArithmeticNs2920.ex ?_
    | refine CoreArithmeticNs2920.core_arithmetic_exists_lem_158 ?_
    | refine CoreArithmeticNs2920.core_arithmetic_eq_lem_240 ?_ ?_
    | refine CoreArithmeticNs2920.core_arithmetic_lt_of_computable_lem ?_ ?_
    | refine CoreArithmeticNs2920.core_arithmetic_exists_of_computable_lem_4 ?_ ?_
    | refine CoreArithmeticNs2920.core_arithmetic_eq_lem_23606 fun _ => ?_)))

def CombinatoricsGraphNs720 (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem core_arithmetic_eq_lem_3792 : CoreArithmeticNs2920 CombinatoricsGraphNs720 := by
  unfold CombinatoricsGraphNs720
  tac_step_4

end LinearRecurrenceNs142.CoreArithmeticNs1972
