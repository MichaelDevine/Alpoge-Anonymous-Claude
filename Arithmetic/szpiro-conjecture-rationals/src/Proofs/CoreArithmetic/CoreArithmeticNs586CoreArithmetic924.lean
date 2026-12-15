module

public import Proofs.CoreArithmetic.CoreArithmeticNs586MvCoreArithmeticIff
public import Proofs.CombinatoricsGraph.PlaquetteModelsSum8

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι I J S N T V R absSumDef_12 WittSubspaceNs754 polynomialRingsDef_194 : Type}

def coreArithmeticDef_924 (fa convexMeasureDef_652 : N → F) (tg : N → T → F) (polynomial_rings_eq_lem_1228 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (convexMeasureDef_652 p.1)) (tg p.1)) (polynomial_rings_eq_lem_1228 p.1)
lemma core_arithmetic_eq_lem_22440 (fa convexMeasureDef_652 : N → F) (tg : N → T → F) (polynomial_rings_eq_lem_1228 : N → V → F) :
    CoreArithmeticInjNs2 (coreArithmeticDef_924 fa convexMeasureDef_652 tg polynomial_rings_eq_lem_1228) = propIndicator (IsCombinatoricsGraphExistsPred22 (fun n => fa n = 1) convexMeasureDef_652 tg polynomial_rings_eq_lem_1228) := supp_sum_mem_lem _
lemma core_arithmetic_eq_lem_5202 {fa convexMeasureDef_652 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomial_rings_eq_lem_1228 : (ι → F) → N → V → F}
    (h1 : ∀ n, LinearRecurrenceNs152 (fa · n)) (h2 : ∀ n, LinearRecurrenceNs152 (convexMeasureDef_652 · n)) (h3 : ∀ n k, LinearRecurrenceNs152 (tg · n k)) (h4 : ∀ n k, LinearRecurrenceNs152 (polynomial_rings_eq_lem_1228 · n k)) (p) :
    LinearRecurrenceNs152 fun x => coreArithmeticDef_924 (fa x) (convexMeasureDef_652 x) (tg x) (polynomial_rings_eq_lem_1228 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype absSumDef_12] [Fintype WittSubspaceNs754]
  [Fintype polynomialRingsDef_194] {M k b : ℕ}

lemma core_arithmetic_eq_lem_10242 {fa convexMeasureDef_652 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomial_rings_eq_lem_1228 : (ι → F) → N → V → F}
    (h1 : ∀ n, LinearRecurrenceNs152 (fa · n)) (h2 : ∀ n, LinearRecurrenceNs152 (convexMeasureDef_652 · n)) (h3 : ∀ n k, LinearRecurrenceNs152 (tg · n k)) (h4 : ∀ n k, LinearRecurrenceNs152 (polynomial_rings_eq_lem_1228 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1002 * (M * b ^ 3)) fun x => propIndicator (IsCombinatoricsGraphExistsPred22 (fun n => fa x n = 1) (convexMeasureDef_652 x) (tg x) (polynomial_rings_eq_lem_1228 x)) := by
  refine ((combinatorics_graph_prop_lem_60 hN hM hb).comp (core_arithmetic_eq_lem_5202 h1 h2 h3 h4)).mono ?_ fun x => core_arithmetic_eq_lem_22440 ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma core_arithmetic_le_lem_5402 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def coreArithmeticDef_1540 (v : R → F) (o : Option R) : F := o.elim 1 v

def IsInjEqZeroPred2 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → absSumDef_12 → F) (out : S → Option R → F) : Prop :=
  IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma core_arithmetic_iff_of_inj_lem {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → absSumDef_12 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsInjEqZeroPred2 act ν val nm out ↔ out = matrix_linear_eq_lem_120 (act · = 1) ν fun i => coreArithmeticDef_1540 (val i) := by
  have complex_analytic_eq_lem_858 := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    core_arithmetic_eq_lem_25244 (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (core_arithmetic_iff_lem_804 hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((complex_analytic_eq_lem_858 hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(core_arithmetic_eq_zero_lem_560 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ core_arithmetic_iff_lem_66 (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (core_arithmetic_iff_lem_804 hν).1 e
    exact ⟨(complex_analytic_eq_lem_858 hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma core_arithmetic_eq_lem_7608 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → absSumDef_12 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, LinearRecurrenceNs152 (act · i))
    (h2 : ∀ i t, LinearRecurrenceNs152 fun x => nm (ν x i) t) (h3 : ∀ i r, LinearRecurrenceNs152 (val · i r)) (h4 : ∀ s o, LinearRecurrenceNs152 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card absSumDef_12 + card R + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1003 * (M * b ^ 3)) fun x => propIndicator (IsInjEqZeroPred2 (act x) (ν x) (val x) nm (out x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_10242 (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (card_eq_lem_458 fun s => card_eq_lem_458 fun r => tensor_liouville_eq_lem_718 (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := core_arithmetic_le_lem_5402 (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def CombinatoricsGraphNs888 (c : J → Bool ⊕ WittSubspaceNs754 → F) (convexMeasureDef_462 w : J → polynomialRingsDef_194 → F) : Prop :=
  IsCombinatoricsGraphExistsPred22 (ConvexMeasureNs1594 c) (coreArithmeticDef_256 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ ConvexMeasureNs1594 c j → w j t = 0) ∧ (ConvexMeasureNs1594 c j → (coreArithmeticDef_256 c j = 0 → w j t = convexMeasureDef_462 j t))

lemma core_arithmetic_iff_lem_174 {c : J → Bool ⊕ WittSubspaceNs754 → F} {convexMeasureDef_462 w : J → polynomialRingsDef_194 → F} : CombinatoricsGraphNs888 c convexMeasureDef_462 w ↔ w = lead c convexMeasureDef_462 ∧ convexMeasureDef_100 c := by
  rw [CombinatoricsGraphNs888, core_arithmetic_iff_lem_496]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : ConvexMeasureNs1594 c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (core_arithmetic_eq_lem_9804 h a) (core_arithmetic_eq_zero_lem_522 h a)]
      rcases core_arithmetic_lt_lem_102 (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (core_arithmetic_ne_lem_54 h a), core_arithmetic_eq_lem_8830 h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, IsSumLtPred, ite_eq_left r]

lemma core_arithmetic_eq_lem_22788 {c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F} {convexMeasureDef_462 w : (ι → F) → J → polynomialRingsDef_194 → F} (h1 : ∀ j t, LinearRecurrenceNs152 (c · j t))
    (h2 : ∀ j t, LinearRecurrenceNs152 (convexMeasureDef_462 · j t)) (h3 : ∀ j t, LinearRecurrenceNs152 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card WittSubspaceNs754 + card polynomialRingsDef_194 + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1131 * (M * b ^ 3)) fun x => propIndicator (CombinatoricsGraphNs888 (c x) (convexMeasureDef_462 x) (w x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_10242 (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (card_eq_lem_458 fun j => card_eq_lem_458 fun t => tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (core_arithmetic_eq_lem_21330 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := core_arithmetic_le_lem_5402 (N := J) (M := M) (b := b) (a := card polynomialRingsDef_194) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def IsAbsExistsPred126 : Prop := ∀ (J WittSubspaceNs754 Kg : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J × Fin η → F,
      CoreArithmeticNs2252 (10 ^ 12 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 5) col ∧ ∀ c, convexMeasureDef_100 (fun j k => c (j, .inl k)) →
        (∀ i j, IsCoreArithmeticEqPred4 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def WittSubspaceNs1054 {A B : Type} (c : J → Bool ⊕ WittSubspaceNs754 → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → γ i = γ j → coreArithmeticDef_256 c i = coreArithmeticDef_256 c j → nm i = nm j → i = j

lemma core_arithmetic_eq_lem_8822 {η : ℕ} {A B : Finset J} (nm : J → BitHypercube η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma core_arithmetic_eq_lem_12236 (hc : IsAbsExistsPred126) (J WittSubspaceNs754 Kg : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kg] {σ η : ℕ}
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ WittSubspaceNs754 → F) → (J → Kg → F) → J → BitHypercube η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BitHypercube η),
        (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ j t, LinearRecurrenceNs152 (γ · j t)) → (∀ j t, LinearRecurrenceNs152 (o · j t)) →
        TensorLiouvilleNs122 (10 ^ 12 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 5) fun x => propIndicator (o x = col (c x) (γ x))) ∧
      ∀ c γ, convexMeasureDef_100 c → (∀ i, ConvexMeasureNs1594 c i → col c γ (submoduleDef_14 c i) = col c γ i) ∧
        ∀ nm : J → BitHypercube η, WittSubspaceNs1054 c γ nm → WittSubspaceNs1054 c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J WittSubspaceNs754 Kg σ η matrix_eq_zero_lem_168 hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 => ?_, fun c γ h => ?_⟩
  · refine (TensorLiouvilleNs122.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => core_arithmetic_eq_lem_7614 ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, sqrtNormIntegralDef j t, core_arithmetic_le_lem_1308 j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (linear_recurrence_eq_lem_486 i _ (core_arithmetic_eq_lem_17578 h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine core_arithmetic_eq_lem_8822 nm (linear_recurrence_eq_lem_500 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (coreArithmeticDef_256 c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mem_filter.1 hp
    obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := mem_filter.1 hq
    exact hn p q p1 witt_subspace_eq_lem_336 (funext fun t => (core_arithmetic_ne_zero_lem_70 t).trans (matrix_linear_ne_zero_lem_334 t).symm) (p2.trans core_arithmetic_exists_lem_182.symm) e

def injDef_120 {a η : ℕ} (s : BitHypercube a × F × BitHypercube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma inj_eq_lem_226 {a η : ℕ} : Function.Injective (injDef_120 (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma core_arithmetic_eq_lem_24164 {a η : ℕ} {g : (ι → F) → BitHypercube a} {r : (ι → F) → F} {m : (ι → F) → BitHypercube η} (hg : ∀ t, LinearRecurrenceNs152 (g · t))
    (hr : LinearRecurrenceNs152 r) (hm : ∀ t, LinearRecurrenceNs152 (m · t)) (t) : LinearRecurrenceNs152 fun x => injDef_120 (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def IsCoreArithmeticEqPred1324 {η : ℕ} (nm w : BitHypercube η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma core_arithmetic_eq_lem_14458 {η : ℕ} {nm w : (ι → F) → BitHypercube η} (hn : ∀ t, LinearRecurrenceNs152 (nm · t)) (hw : ∀ t, LinearRecurrenceNs152 (w · t)) (r) :
    LinearRecurrenceNs152 fun x => IsCoreArithmeticEqPred1324 (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
