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
import Proofs.CoreArithmetic.CoreArithmeticNs3844CoreArithmeticEqPart2

namespace CombinatoricsGraphNs300.U

open ArtinGaloisNs790
open CoreArithmeticNs1168.CoreArithmeticNs3844 (ConvexMeasureNs1330 coreArithmeticDef_1216 coreArithmeticDef_2616 computable_eq_lem_1174 core_arithmetic_iff_of_prime_lem_8 core_arithmetic_eq_of_computable_lem_28)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable AlgebraicNumbers] (e : WittSubspaceNs360)

abbrev MatrixLinearNs1772 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], ConvexMeasureNs1330 l → Prop

abbrev PolynomialRingsNs1080 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], ConvexMeasureNs1330 l → PadicAlgCl l

def CoreArithmeticNs2824 (P : MatrixLinearNs1772 A) : Prop :=
  ∃ Q : primeDef_58 A, LinearRecurrenceNs10 Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (coreArithmeticDef_1216 (e l) V)

def WittSubspaceNs282 (F : PolynomialRingsNs1080 A) : Prop :=
  ∃ G : LogPlacedTensorCost (A × ℕ), LinearRecurrenceNs48 G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (coreArithmeticDef_1216 (e l) V)

variable {e} {P Q : MatrixLinearNs1772 A} {F G : PolynomialRingsNs1080 A}
namespace WittSubspaceNs282

theorem polynomialRingsDef_42 (s : ℕ) {i : A → ℕ} (hi : Computable i) : WittSubspaceNs282 e fun a _ _ V => V s (i a) :=
  ⟨_, LinearRecurrenceNs48.polynomialRingsDef_42 (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [coreArithmeticDef_1216]⟩

theorem const {c : A → AlgebraicNumbers} (hc : Computable c) : WittSubspaceNs282 e fun a l _ _ => e l (c a) :=
  ⟨_, LinearRecurrenceNs48.polynomialRingsDef_42 (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [coreArithmeticDef_1216, computable_eq_lem_1174]⟩

theorem mvpoly_poly_eq_lem_20 : WittSubspaceNs282 e fun (_ : A) _ _ _ => 0 := ⟨_, LinearRecurrenceNs48.mvpoly_poly_eq_lem_20, fun _ _ _ _ _ => rfl⟩

theorem mul (h : WittSubspaceNs282 e F) (h' : WittSubspaceNs282 e G) : WittSubspaceNs282 e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem linear_recurrence_eq_of_computable_lem_2 {F : PolynomialRingsNs1080 (A × B)} (h : WittSubspaceNs282 e F) {L : A → List B}
    (hL : Computable L) : WittSubspaceNs282 e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, LinearRecurrenceNs48.linear_recurrence_eq_of_computable_lem_2 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem linear_recurrence_eq_of_computable_lem_4 {F : PolynomialRingsNs1080 (A × B)} (h : WittSubspaceNs282 e F) {L : A → List B}
    (hL : Computable L) : WittSubspaceNs282 e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, LinearRecurrenceNs48.linear_recurrence_eq_of_computable_lem_4 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : WittSubspaceNs282 e F) (h' : WittSubspaceNs282 e G) : CoreArithmeticNs2824 e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end WittSubspaceNs282

namespace CoreArithmeticNs2824

theorem core_arithmetic_eq_lem_15498 (h : CoreArithmeticNs2824 e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : CoreArithmeticNs2824 e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : CoreArithmeticNs2824 e P) {g : B → A} (hg : Computable g) : CoreArithmeticNs2824 e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem core_arithmetic_eq_lem_174 (h : CoreArithmeticNs2824 e P) : CoreArithmeticNs2824 e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.core_arithmetic_eq_lem_174, fun a l _ V => by simp only [h]⟩

theorem core_arithmetic_eq_lem_264 (h : CoreArithmeticNs2824 e P) (h' : CoreArithmeticNs2824 e Q) : CoreArithmeticNs2824 e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.core_arithmetic_eq_lem_264 hg, fun a l _ V => by simp only [h, h']⟩

theorem core_arithmetic_eq_lem_240 (h : CoreArithmeticNs2824 e P) (h' : CoreArithmeticNs2824 e Q) : CoreArithmeticNs2824 e fun a l _ V => P a l V → Q a l V :=
  (h.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : CoreArithmeticNs2824 e fun a _ _ _ => q a :=
  ⟨_, LinearRecurrenceNs10.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem linear_recurrence_mem_of_prime_computable_lem {R : A → MatrixLinearNs1772 B} {L : A → List B} (hL : Computable L)
    (h : CoreArithmeticNs2824 e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    CoreArithmeticNs2824 e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.linear_recurrence_mem_of_prime_computable_lem hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem artin_galois_exists_of_computable_lem {R : A → MatrixLinearNs1772 B} {L : A → List B} (hL : Computable L)
    (h : CoreArithmeticNs2824 e fun (x : A × B) l _ V => R x.1 x.2 l V) : CoreArithmeticNs2824 e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (linear_recurrence_mem_of_prime_computable_lem (R := fun a b l _ V => ¬ R a b l V) hL h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem core_arithmetic_lt_of_computable_lem {R : A → MatrixLinearNs1772 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : CoreArithmeticNs2824 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : CoreArithmeticNs2824 e fun a l _ V => ∀ b < n a, R a b l V :=
  (linear_recurrence_mem_of_prime_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn) h).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem core_arithmetic_exists_of_computable_lem_4 {R : A → MatrixLinearNs1772 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : CoreArithmeticNs2824 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : CoreArithmeticNs2824 e fun a l _ V => ∃ b < n a, R a b l V :=
  (artin_galois_exists_of_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn) h).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → ConvexMeasureNs1330 l → Prop}
    (h : CoreArithmeticNs2824 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    CoreArithmeticNs2824 e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : LinearRecurrenceNs10 fun a p _ v => (φ a).IsSaturated p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).tensorLiouvilleDef_16 + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.computable_eq_lem_30 (hφ.comp Computable.fst))
      (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (core_arithmetic_eq_of_computable_lem_28 h1 hr).linear_recurrence_eq_of_computable_lem_22 (LinearRecurrenceNatNs8.computable_eq_lem_30 hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).tensorLiouvilleDef_16 + 1 →
      (∀ i ≤ (φ a).tensorLiouvilleDef_16, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).IsSaturated l fun i => matrix_linear_exists_lem_20 wl (coreArithmeticDef_1216 (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (core_arithmetic_iff_of_prime_lem_8 _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, abelian_heights_eq_lem_1074 h2, coreArithmeticDef_1216, h5]
      rfl
    · rw [if_pos (by rfl), linear_recurrence_eq_lem_652 _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [coreArithmeticDef_1216, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), abelian_heights_eq_lem_1074 h2]
      simp [coreArithmeticDef_1216, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).tensorLiouvilleDef_16 + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → ConvexMeasureNs1330 l → Prop}
    (h : CoreArithmeticNs2824 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    CoreArithmeticNs2824 e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem prime_eq_of_computable_lem_2 (he : LinearRecurrenceNs26 e) (h : CoreArithmeticNs2824 e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : LinearRecurrenceNs10 fun a p _ v => (φ a).IsSaturated p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (LinearRecurrenceNatNs8.computable_eq_lem_722 (h1.prime_eq_of_computable_lem he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).tensorLiouvilleDef_16 + 1)).map fun i => if i.unpair.1 = 0 then coreArithmeticDef_2616 AlgebraicNumbers i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNatNs8.computable_eq_lem_30 (hφ.comp Computable.fst)))
      (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (core_arithmetic_iff_of_prime_lem_8 _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, coreArithmeticDef_1216]
  rcases i.unpair.1 with _ | s <;> simp

end CoreArithmeticNs2824

end CombinatoricsGraphNs300.U
