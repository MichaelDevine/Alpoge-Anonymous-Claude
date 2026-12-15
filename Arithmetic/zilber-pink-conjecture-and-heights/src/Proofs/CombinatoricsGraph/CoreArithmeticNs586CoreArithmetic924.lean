module
public import Proofs.CoreArithmetic.CoreArithmeticNs586MvCoreArithmeticIffPart2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8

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
    CoreArithmeticInjNs2 (coreArithmeticDef_924 fa convexMeasureDef_652 tg polynomial_rings_eq_lem_1228) = propIndicator (IsCombinatoricsGraphExistsPred22 (fun n => fa n = 1) convexMeasureDef_652 tg polynomial_rings_eq_lem_1228) := by
  exact supp_sum_mem_lem _
lemma core_arithmetic_eq_lem_5202 {fa convexMeasureDef_652 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomial_rings_eq_lem_1228 : (ι → F) → N → V → F}
    (h1 : ∀ n, LinearRecurrenceNs152 (fa · n)) (h2 : ∀ n, LinearRecurrenceNs152 (convexMeasureDef_652 · n)) (h3 : ∀ n k, LinearRecurrenceNs152 (tg · n k)) (h4 : ∀ n k, LinearRecurrenceNs152 (polynomial_rings_eq_lem_1228 · n k)) (p) :
    LinearRecurrenceNs152 fun x => coreArithmeticDef_924 (fa x) (convexMeasureDef_652 x) (tg x) (polynomial_rings_eq_lem_1228 x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype absSumDef_12] [Fintype WittSubspaceNs754]
  [Fintype polynomialRingsDef_194] {M k b : ℕ}

lemma core_arithmetic_eq_lem_10242 {fa convexMeasureDef_652 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomial_rings_eq_lem_1228 : (ι → F) → N → V → F}
    (h1 : ∀ n, LinearRecurrenceNs152 (fa · n)) (h2 : ∀ n, LinearRecurrenceNs152 (convexMeasureDef_652 · n)) (h3 : ∀ n k, LinearRecurrenceNs152 (tg · n k)) (h4 : ∀ n k, LinearRecurrenceNs152 (polynomial_rings_eq_lem_1228 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1002 * (M * b ^ 3)) fun x => propIndicator (IsCombinatoricsGraphExistsPred22 (fun n => fa x n = 1) (convexMeasureDef_652 x) (tg x) (polynomial_rings_eq_lem_1228 x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((combinatorics_graph_prop_lem_60 (J := N) (WittSubspaceNs754 := T) (Kv := V) hN hM hb).comp (g := fun x => coreArithmeticDef_924 (fa x) (convexMeasureDef_652 x) (tg x) (polynomial_rings_eq_lem_1228 x))
    (core_arithmetic_eq_lem_5202 h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => core_arithmetic_eq_lem_22440 _ _ _ _

lemma core_arithmetic_le_lem_5402 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma inj_lt_lem_4 [Nonempty ι] (a : F) : LinearRecurrenceNs152 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def coreArithmeticDef_1540 (v : R → F) (o : Option R) : F := o.elim 1 v

def IsInjEqZeroPred2 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → absSumDef_12 → F) (out : S → Option R → F) : Prop :=
  IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma core_arithmetic_iff_of_inj_lem {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → absSumDef_12 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsInjEqZeroPred2 act ν val nm out ↔ out = matrix_linear_eq_lem_120 (act · = 1) ν fun i => coreArithmeticDef_1540 (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (IsInjEqZeroPred2 act ν val nm out ↔ out = matrix_linear_eq_lem_120 (act · = 1) ν fun i => coreArithmeticDef_1540 (val i)) := by
    intro hb
    have hp := core_arithmetic_eq_lem_25244 (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [core_arithmetic_iff_lem_804 hν]
    constructor
    · rintro ⟨hP, IsConvexMeasureExistsPred82⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (core_arithmetic_eq_zero_lem_560 _).resolve_right h1
        | some r => exact IsConvexMeasureExistsPred82 s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact core_arithmetic_iff_lem_66 (ac := fun i => act i = 1) (v := fun i => coreArithmeticDef_1540 (val i)) (fun _ => rfl) s

lemma core_arithmetic_eq_lem_7608 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → absSumDef_12 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, LinearRecurrenceNs152 (act · i))
    (h2 : ∀ i t, LinearRecurrenceNs152 fun x => nm (ν x i) t) (h3 : ∀ i r, LinearRecurrenceNs152 (val · i r)) (h4 : ∀ s o, LinearRecurrenceNs152 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card absSumDef_12 + card R + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1003 * (M * b ^ 3)) fun x => propIndicator (IsInjEqZeroPred2 (act x) (ν x) (val x) nm (out x)) := by
  have hP := core_arithmetic_eq_lem_10242 (N := I ⊕ S) (T := absSumDef_12) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (convexMeasureDef_652 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (polynomial_rings_eq_lem_1228 := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [inj_lt_lem_4 _, inj_lt_lem_4 _])
    (by rintro (i | s) t; exacts [h2 i t, inj_lt_lem_4 _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have IsConvexMeasureExistsPred82 : TensorLiouvilleNs122 (card S * (card R * 1)) fun x => propIndicator (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    card_eq_lem_458 fun s => card_eq_lem_458 fun r => tensor_liouville_eq_lem_718 (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := core_arithmetic_le_lem_5402 (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (tensor_liouville_eq_lem_780 hP IsConvexMeasureExistsPred82).mono (by nlinarith) fun x => rfl

def CombinatoricsGraphNs888 (c : J → Bool ⊕ WittSubspaceNs754 → F) (convexMeasureDef_462 w : J → polynomialRingsDef_194 → F) : Prop :=
  IsCombinatoricsGraphExistsPred22 (ConvexMeasureNs1594 c) (coreArithmeticDef_256 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ ConvexMeasureNs1594 c j → w j t = 0) ∧ (ConvexMeasureNs1594 c j → (coreArithmeticDef_256 c j = 0 → w j t = convexMeasureDef_462 j t))

lemma core_arithmetic_iff_lem_174 {c : J → Bool ⊕ WittSubspaceNs754 → F} {convexMeasureDef_462 w : J → polynomialRingsDef_194 → F} : CombinatoricsGraphNs888 c convexMeasureDef_462 w ↔ w = lead c convexMeasureDef_462 ∧ convexMeasureDef_100 c := by
  rw [CombinatoricsGraphNs888, core_arithmetic_iff_lem_496]
  constructor
  · rintro ⟨⟨core_arithmetic_eq_lem_15176, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, core_arithmetic_eq_lem_15176⟩
    by_cases a : ConvexMeasureNs1594 c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (IsSumLtPred c j) := by
        rcases core_arithmetic_lt_lem_102 (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (core_arithmetic_eq_lem_9804 core_arithmetic_eq_lem_15176 a) (core_arithmetic_eq_zero_lem_522 core_arithmetic_eq_lem_15176 a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, core_arithmetic_eq_lem_15176⟩
    refine ⟨⟨core_arithmetic_eq_lem_15176, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (core_arithmetic_ne_lem_54 core_arithmetic_eq_lem_15176 a), core_arithmetic_eq_lem_8830 core_arithmetic_eq_lem_15176 a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, IsSumLtPred, ite_eq_left r]

lemma core_arithmetic_eq_lem_22788 {c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F} {convexMeasureDef_462 w : (ι → F) → J → polynomialRingsDef_194 → F} (h1 : ∀ j t, LinearRecurrenceNs152 (c · j t))
    (h2 : ∀ j t, LinearRecurrenceNs152 (convexMeasureDef_462 · j t)) (h3 : ∀ j t, LinearRecurrenceNs152 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card WittSubspaceNs754 + card polynomialRingsDef_194 + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1131 * (M * b ^ 3)) fun x => propIndicator (CombinatoricsGraphNs888 (c x) (convexMeasureDef_462 x) (w x)) := by
  have hP := core_arithmetic_eq_lem_10242 (N := J) (T := WittSubspaceNs754) (V := polynomialRingsDef_194) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (convexMeasureDef_652 := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (polynomial_rings_eq_lem_1228 := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have IsConvexMeasureExistsPred82 : TensorLiouvilleNs122 (card J * (card polynomialRingsDef_194 * 128)) fun x => propIndicator (∀ j t, (¬ConvexMeasureNs1594 (c x) j → w x j t = 0) ∧
      (ConvexMeasureNs1594 (c x) j → (coreArithmeticDef_256 (c x) j = 0 → w x j t = convexMeasureDef_462 x j t))) :=
    card_eq_lem_458 fun j => card_eq_lem_458 fun t => core_arithmetic_eq_lem_21330 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := core_arithmetic_le_lem_5402 (N := J) (M := M) (b := b) (a := card polynomialRingsDef_194) hN (by omega)
  exact (tensor_liouville_eq_lem_780 hP IsConvexMeasureExistsPred82).mono (by nlinarith) fun x => rfl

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
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def polynomial_rings_eq_lem_78 {Kg : Type} (c : J → Bool ⊕ WittSubspaceNs754 → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma core_arithmetic_eq_lem_12236 (hc : IsAbsExistsPred126) (J WittSubspaceNs754 Kg : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kg] {σ η : ℕ}
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ WittSubspaceNs754 → F) → (J → Kg → F) → J → BitHypercube η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BitHypercube η),
        (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ j t, LinearRecurrenceNs152 (γ · j t)) → (∀ j t, LinearRecurrenceNs152 (o · j t)) →
        TensorLiouvilleNs122 (10 ^ 12 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 5) fun x => propIndicator (o x = col (c x) (γ x))) ∧
      ∀ c γ, convexMeasureDef_100 c → (∀ i, ConvexMeasureNs1594 c i → col c γ (submoduleDef_14 c i) = col c γ i) ∧
        ∀ nm : J → BitHypercube η, WittSubspaceNs1054 c γ nm → WittSubspaceNs1054 c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J WittSubspaceNs754 Kg σ η matrix_eq_zero_lem_168 hη
  refine ⟨fun c γ j t => C (polynomial_rings_eq_lem_78 c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold CoreArithmeticNs2252 at hF
    refine (TensorLiouvilleNs122.comp hF (g := fun x => Sum.elim (polynomial_rings_eq_lem_78 (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg propIndicator (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ core_arithmetic_eq_lem_15176
    obtain ⟨hm, hk⟩ := hC (polynomial_rings_eq_lem_78 c γ) core_arithmetic_eq_lem_15176
    refine ⟨fun i a => funext fun t => (hm i (submoduleDef_14 c i) (core_arithmetic_eq_lem_17578 core_arithmetic_eq_lem_15176 a) t).symm, fun nm hn i j polynomial_rings_eq_lem_3548 derivMvpolyPolyDef_2 hg hr hcol => ?_⟩
    refine core_arithmetic_eq_lem_8822 nm (hk (γ i) (fun t => C (polynomial_rings_eq_lem_78 c γ) (i, t)) (coreArithmeticDef_256 c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨polynomial_rings_eq_lem_3548, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨derivMvpolyPolyDef_2, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def injDef_120 {a η : ℕ} (s : BitHypercube a × F × BitHypercube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma inj_eq_lem_226 {a η : ℕ} : Function.Injective (injDef_120 (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma core_arithmetic_eq_lem_24164 {a η : ℕ} {g : (ι → F) → BitHypercube a} {r : (ι → F) → F} {m : (ι → F) → BitHypercube η} (hg : ∀ t, LinearRecurrenceNs152 (g · t))
    (hr : LinearRecurrenceNs152 r) (hm : ∀ t, LinearRecurrenceNs152 (m · t)) (t) : LinearRecurrenceNs152 fun x => injDef_120 (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def IsCoreArithmeticEqPred1324 {η : ℕ} (nm w : BitHypercube η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma core_arithmetic_eq_lem_14458 {η : ℕ} {nm w : (ι → F) → BitHypercube η} (hn : ∀ t, LinearRecurrenceNs152 (nm · t)) (hw : ∀ t, LinearRecurrenceNs152 (w · t)) (r) :
    LinearRecurrenceNs152 fun x => IsCoreArithmeticEqPred1324 (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
