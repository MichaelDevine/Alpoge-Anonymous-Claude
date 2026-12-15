import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.LinearRecurrence.ArtinGaloisNs790LinearRecurrenceNs8
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace ArtinGaloisNs790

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

theorem mul (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs48 fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs8.eval]⟩

theorem mvpoly_poly_eq_lem_20 : LinearRecurrenceNs48 fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 0)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_zero

theorem mvpoly_poly_eq_lem : LinearRecurrenceNs48 fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)).core_arithmetic_eq_lem_216 fun _ _ _ _ => Nat.cast_one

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

theorem eq (h : LinearRecurrenceNs48 F) (h' : LinearRecurrenceNs48 G) : LinearRecurrenceNs10 fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs106.IsSaturated]⟩

end LinearRecurrenceNs48

end ArtinGaloisNs790
