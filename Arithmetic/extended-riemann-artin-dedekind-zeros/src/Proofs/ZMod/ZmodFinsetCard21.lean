module
public import Proofs.Finset.FinsetCardIff2
public import Proofs.Finset.FinsetCardSum78

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1120
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι I J S N T V R aux_sym_5781 AuxStruct224 aux_sym_1660 : Type}

def auxDef_4425 (fa aux_sym_8154 : N → F) (tg : N → T → F) (aux_sym_2124 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (aux_sym_8154 p.1)) (tg p.1)) (aux_sym_2124 p.1)
lemma aux_eq_lem_14481 (fa aux_sym_8154 : N → F) (tg : N → T → F) (aux_sym_2124 : N → V → F) :
    aux_sym_7730 (auxDef_4425 fa aux_sym_8154 tg aux_sym_2124) = aux_sym_294 (auxDef_5885 (fun n => fa n = 1) aux_sym_8154 tg aux_sym_2124) := by
  exact aux_lem_780 _
lemma aux_sym_2430 {fa aux_sym_8154 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {aux_sym_2124 : (ι → F) → N → V → F}
    (h1 : ∀ n, aux_sym_9419 (fa · n)) (h2 : ∀ n, aux_sym_9419 (aux_sym_8154 · n)) (h3 : ∀ n k, aux_sym_9419 (tg · n k)) (h4 : ∀ n k, aux_sym_9419 (aux_sym_2124 · n k)) (p) :
    aux_sym_9419 fun x => auxDef_4425 (fa x) (aux_sym_8154 x) (tg x) (aux_sym_2124 x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype aux_sym_5781] [Fintype AuxStruct224]
  [Fintype aux_sym_1660] {M k b : ℕ}

lemma eq_of_card_lem_21 {fa aux_sym_8154 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {aux_sym_2124 : (ι → F) → N → V → F}
    (h1 : ∀ n, aux_sym_9419 (fa · n)) (h2 : ∀ n, aux_sym_9419 (aux_sym_8154 · n)) (h3 : ∀ n k, aux_sym_9419 (tg · n k)) (h4 : ∀ n k, aux_sym_9419 (aux_sym_2124 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1002 * (M * b ^ 3)) fun x => aux_sym_294 (auxDef_5885 (fun n => fa x n = 1) (aux_sym_8154 x) (tg x) (aux_sym_2124 x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((of_card_lem_8 (J := N) (AuxStruct224 := T) (Kv := V) hN hM hb).comp (g := fun x => auxDef_4425 (fa x) (aux_sym_8154 x) (tg x) (aux_sym_2124 x))
    (aux_sym_2430 h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => aux_eq_lem_14481 _ _ _ _

lemma aux_le_lem_8446 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma aux_sym_1461 [Nonempty ι] (a : F) : aux_sym_9419 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def optionDef_79 (v : R → F) (o : Option R) : F := o.elim 1 v

def optionDef_138 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → aux_sym_5781 → F) (out : S → Option R → F) : Prop :=
  auxDef_5885 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma iff_of_option_lem {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → aux_sym_5781 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    optionDef_138 act ν val nm out ↔ out = aux_sym_192 (act · = 1) ν fun i => optionDef_79 (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (optionDef_138 act ν val nm out ↔ out = aux_sym_192 (act · = 1) ν fun i => optionDef_79 (val i)) := by
    intro hb
    have hp := aux_iff_lem_2062 (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [aux_lem_25298 hν]
    constructor
    · rintro ⟨hP, aux_sym_5944⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (aux_sym_5877 _).resolve_right h1
        | some r => exact aux_sym_5944 s r h1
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
    exact aux_iff_lem_124 (ac := fun i => act i = 1) (v := fun i => optionDef_79 (val i)) (fun _ => rfl) s

lemma of_card_option_lem_2 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → aux_sym_5781 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, aux_sym_9419 (act · i))
    (h2 : ∀ i t, aux_sym_9419 fun x => nm (ν x i) t) (h3 : ∀ i r, aux_sym_9419 (val · i r)) (h4 : ∀ s o, aux_sym_9419 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card aux_sym_5781 + card R + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1003 * (M * b ^ 3)) fun x => aux_sym_294 (optionDef_138 (act x) (ν x) (val x) nm (out x)) := by
  have hP := eq_of_card_lem_21 (N := I ⊕ S) (T := aux_sym_5781) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (aux_sym_8154 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (aux_sym_2124 := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [aux_sym_1461 _, aux_sym_1461 _])
    (by rintro (i | s) t; exacts [h2 i t, aux_sym_1461 _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have aux_sym_5944 : aux_sym_5976 (card S * (card R * 1)) fun x => aux_sym_294 (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    card_lem_107 fun s => card_lem_107 fun r => aux_sym_8141 (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := aux_le_lem_8446 (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (aux_lem_26413 hP aux_sym_5944).mono (by nlinarith) fun x => rfl

def AuxNs5705 (c : J → Bool ⊕ AuxStruct224 → F) (aux_sym_5829 w : J → aux_sym_1660 → F) : Prop :=
  auxDef_5885 (AuxStruct247 c) (aux_sym_957 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ AuxStruct247 c j → w j t = 0) ∧ (AuxStruct247 c j → (aux_sym_957 c j = 0 → w j t = aux_sym_5829 j t))

lemma aux_iff_lem_292 {c : J → Bool ⊕ AuxStruct224 → F} {aux_sym_5829 w : J → aux_sym_1660 → F} : AuxNs5705 c aux_sym_5829 w ↔ w = lead c aux_sym_5829 ∧ aux_sym_1152 c := by
  rw [AuxNs5705, aux_iff_lem_933]
  constructor
  · rintro ⟨⟨aux_sym_6589, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, aux_sym_6589⟩
    by_cases a : AuxStruct247 c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (aux_decl_142 c j) := by
        rcases aux_sym_1721 (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (aux_lem_12654 aux_sym_6589 a) (aux_eq_zero_lem_1080 aux_sym_6589 a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, aux_sym_6589⟩
    refine ⟨⟨aux_sym_6589, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (aux_lem_5897 aux_sym_6589 a), aux_sym_3889 aux_sym_6589 a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, aux_decl_142, ite_eq_left r]

lemma of_card_lem_88 {c : (ι → F) → J → Bool ⊕ AuxStruct224 → F} {aux_sym_5829 w : (ι → F) → J → aux_sym_1660 → F} (h1 : ∀ j t, aux_sym_9419 (c · j t))
    (h2 : ∀ j t, aux_sym_9419 (aux_sym_5829 · j t)) (h3 : ∀ j t, aux_sym_9419 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card AuxStruct224 + card aux_sym_1660 + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1131 * (M * b ^ 3)) fun x => aux_sym_294 (AuxNs5705 (c x) (aux_sym_5829 x) (w x)) := by
  have hP := eq_of_card_lem_21 (N := J) (T := AuxStruct224) (V := aux_sym_1660) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (aux_sym_8154 := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (aux_sym_2124 := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have aux_sym_5944 : aux_sym_5976 (card J * (card aux_sym_1660 * 128)) fun x => aux_sym_294 (∀ j t, (¬AuxStruct247 (c x) j → w x j t = 0) ∧
      (AuxStruct247 (c x) j → (aux_sym_957 (c x) j = 0 → w x j t = aux_sym_5829 x j t))) :=
    card_lem_107 fun j => card_lem_107 fun t => aux_lem_27554 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := aux_le_lem_8446 (N := J) (M := M) (b := b) (a := card aux_sym_1660) hN (by omega)
  exact (aux_lem_26413 hP aux_sym_5944).mono (by nlinarith) fun x => rfl

def cardDef_48 : Prop := ∀ (J AuxStruct224 Kg : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J × Fin η → F,
      aux_sym_6047 (10 ^ 12 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 5) col ∧ ∀ c, aux_sym_1152 (fun j k => c (j, .inl k)) →
        (∀ i j, auxDef_73 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def AuxNs5963 {A B : Type} (c : J → Bool ⊕ AuxStruct224 → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, AuxStruct247 c i → AuxStruct247 c j → γ i = γ j → aux_sym_957 c i = aux_sym_957 c j → nm i = nm j → i = j

lemma eq_of_finset_lem_156 {η : ℕ} {A B : Finset J} (nm : J → zmodDef η) (h : 2 ^ η * #A < #B + 2 ^ η)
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

private def aux_decl_314 {Kg : Type} (c : J → Bool ⊕ AuxStruct224 → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ AuxStruct224) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma card_eq_lem_93 (hc : cardDef_48) (J AuxStruct224 Kg : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kg] {σ η : ℕ}
    (aux_sym_5952 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ AuxStruct224 → F) → (J → Kg → F) → J → zmodDef η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ AuxStruct224 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → zmodDef η),
        (∀ j t, aux_sym_9419 (c · j t)) → (∀ j t, aux_sym_9419 (γ · j t)) → (∀ j t, aux_sym_9419 (o · j t)) →
        aux_sym_5976 (10 ^ 12 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 5) fun x => aux_sym_294 (o x = col (c x) (γ x))) ∧
      ∀ c γ, aux_sym_1152 c → (∀ i, AuxStruct247 c i → col c γ (aux_decl_364 c i) = col c γ i) ∧
        ∀ nm : J → zmodDef η, AuxNs5963 c γ nm → AuxNs5963 c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J AuxStruct224 Kg σ η aux_sym_5952 hη
  refine ⟨fun c γ j t => C (aux_decl_314 c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold aux_sym_6047 at hF
    refine (aux_sym_5976.comp hF (g := fun x => Sum.elim (aux_decl_314 (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg aux_sym_294 (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ aux_sym_6589
    obtain ⟨hm, hk⟩ := hC (aux_decl_314 c γ) aux_sym_6589
    refine ⟨fun i a => funext fun t => (hm i (aux_decl_364 c i) (aux_lem_22764 aux_sym_6589 a) t).symm, fun nm hn i j aux_sym_5436 aux_sym_10368 hg hr hcol => ?_⟩
    refine eq_of_finset_lem_156 nm (hk (γ i) (fun t => C (aux_decl_314 c γ) (i, t)) (aux_sym_957 c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨aux_sym_5436, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨aux_sym_10368, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def auxDef_11574 {a η : ℕ} (s : zmodDef a × F × zmodDef η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma aux_injective_lem_172 {a η : ℕ} : Function.Injective (auxDef_11574 (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma aux_lem_31268 {a η : ℕ} {g : (ι → F) → zmodDef a} {r : (ι → F) → F} {m : (ι → F) → zmodDef η} (hg : ∀ t, aux_sym_9419 (g · t))
    (hr : aux_sym_9419 r) (hm : ∀ t, aux_sym_9419 (m · t)) (t) : aux_sym_9419 fun x => auxDef_11574 (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def aux_decl_685 {η : ℕ} (nm w : zmodDef η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma aux_lem_18718 {η : ℕ} {nm w : (ι → F) → zmodDef η} (hn : ∀ t, aux_sym_9419 (nm · t)) (hw : ∀ t, aux_sym_9419 (w · t)) (r) :
    aux_sym_9419 fun x => aux_decl_685 (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end aux_sym_4249.AuxNs385.AuxNs1120
