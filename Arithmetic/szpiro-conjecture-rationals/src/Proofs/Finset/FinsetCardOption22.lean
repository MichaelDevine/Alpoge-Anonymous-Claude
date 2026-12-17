module

public import Proofs.Finset.FinsetCardIff
public import Proofs.Finset.FinsetCardSum37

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
    aux_sym_7730 (auxDef_4425 fa aux_sym_8154 tg aux_sym_2124) = aux_sym_294 (auxDef_5885 (fun n => fa n = 1) aux_sym_8154 tg aux_sym_2124) := aux_lem_780 _
lemma aux_sym_2430 {fa aux_sym_8154 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {aux_sym_2124 : (ι → F) → N → V → F}
    (h1 : ∀ n, aux_sym_9419 (fa · n)) (h2 : ∀ n, aux_sym_9419 (aux_sym_8154 · n)) (h3 : ∀ n k, aux_sym_9419 (tg · n k)) (h4 : ∀ n k, aux_sym_9419 (aux_sym_2124 · n k)) (p) :
    aux_sym_9419 fun x => auxDef_4425 (fa x) (aux_sym_8154 x) (tg x) (aux_sym_2124 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype aux_sym_5781] [Fintype AuxStruct224]
  [Fintype aux_sym_1660] {M k b : ℕ}

lemma eq_of_card_lem_21 {fa aux_sym_8154 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {aux_sym_2124 : (ι → F) → N → V → F}
    (h1 : ∀ n, aux_sym_9419 (fa · n)) (h2 : ∀ n, aux_sym_9419 (aux_sym_8154 · n)) (h3 : ∀ n k, aux_sym_9419 (tg · n k)) (h4 : ∀ n k, aux_sym_9419 (aux_sym_2124 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1002 * (M * b ^ 3)) fun x => aux_sym_294 (auxDef_5885 (fun n => fa x n = 1) (aux_sym_8154 x) (tg x) (aux_sym_2124 x)) := by
  refine ((of_card_lem_8 hN hM hb).comp (aux_sym_2430 h1 h2 h3 h4)).mono ?_ fun x => aux_eq_lem_14481 ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma aux_le_lem_8446 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def optionDef_79 (v : R → F) (o : Option R) : F := o.elim 1 v

def optionDef_138 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → aux_sym_5781 → F) (out : S → Option R → F) : Prop :=
  auxDef_5885 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma iff_of_option_lem {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → aux_sym_5781 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    optionDef_138 act ν val nm out ↔ out = aux_sym_192 (act · = 1) ν fun i => optionDef_79 (val i) := by
  have aux_sym_9255 := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    aux_iff_lem_2062 (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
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
    refine (aux_lem_25298 hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((aux_sym_9255 hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(aux_sym_5877 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ aux_iff_lem_124 (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (aux_lem_25298 hν).1 e
    exact ⟨(aux_sym_9255 hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma of_card_option_lem_2 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → aux_sym_5781 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, aux_sym_9419 (act · i))
    (h2 : ∀ i t, aux_sym_9419 fun x => nm (ν x i) t) (h3 : ∀ i r, aux_sym_9419 (val · i r)) (h4 : ∀ s o, aux_sym_9419 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card aux_sym_5781 + card R + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1003 * (M * b ^ 3)) fun x => aux_sym_294 (optionDef_138 (act x) (ν x) (val x) nm (out x)) := by
  refine aux_lem_18852 (aux_lem_26413 (eq_of_card_lem_21 (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (card_lem_107 fun s => card_lem_107 fun r => aux_sym_8141 (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := aux_le_lem_8446 (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def AuxNs5705 (c : J → Bool ⊕ AuxStruct224 → F) (aux_sym_5829 w : J → aux_sym_1660 → F) : Prop :=
  auxDef_5885 (AuxStruct247 c) (aux_sym_957 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ AuxStruct247 c j → w j t = 0) ∧ (AuxStruct247 c j → (aux_sym_957 c j = 0 → w j t = aux_sym_5829 j t))

lemma aux_iff_lem_292 {c : J → Bool ⊕ AuxStruct224 → F} {aux_sym_5829 w : J → aux_sym_1660 → F} : AuxNs5705 c aux_sym_5829 w ↔ w = lead c aux_sym_5829 ∧ aux_sym_1152 c := by
  rw [AuxNs5705, aux_iff_lem_933]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : AuxStruct247 c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (aux_lem_12654 h a) (aux_eq_zero_lem_1080 h a)]
      rcases aux_sym_1721 (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (aux_lem_5897 h a), aux_sym_3889 h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, aux_decl_142, ite_eq_left r]

lemma of_card_lem_88 {c : (ι → F) → J → Bool ⊕ AuxStruct224 → F} {aux_sym_5829 w : (ι → F) → J → aux_sym_1660 → F} (h1 : ∀ j t, aux_sym_9419 (c · j t))
    (h2 : ∀ j t, aux_sym_9419 (aux_sym_5829 · j t)) (h3 : ∀ j t, aux_sym_9419 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card AuxStruct224 + card aux_sym_1660 + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1131 * (M * b ^ 3)) fun x => aux_sym_294 (AuxNs5705 (c x) (aux_sym_5829 x) (w x)) := by
  refine aux_lem_18852 (aux_lem_26413 (eq_of_card_lem_21 (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (card_lem_107 fun j => card_lem_107 fun t => aux_lem_26413
      (aux_sym_8141 (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (aux_lem_27554 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := aux_le_lem_8446 (N := J) (M := M) (b := b) (a := card aux_sym_1660) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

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
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma card_eq_lem_93 (hc : cardDef_48) (J AuxStruct224 Kg : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kg] {σ η : ℕ}
    (aux_sym_5952 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ AuxStruct224 → F) → (J → Kg → F) → J → zmodDef η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ AuxStruct224 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → zmodDef η),
        (∀ j t, aux_sym_9419 (c · j t)) → (∀ j t, aux_sym_9419 (γ · j t)) → (∀ j t, aux_sym_9419 (o · j t)) →
        aux_sym_5976 (10 ^ 12 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 5) fun x => aux_sym_294 (o x = col (c x) (γ x))) ∧
      ∀ c γ, aux_sym_1152 c → (∀ i, AuxStruct247 c i → col c γ (aux_decl_364 c i) = col c γ i) ∧
        ∀ nm : J → zmodDef η, AuxNs5963 c γ nm → AuxNs5963 c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J AuxStruct224 Kg σ η aux_sym_5952 hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 aux_sym_1247 aux_sym_2187 => ?_, fun c γ h => ?_⟩
  · refine (aux_sym_5976.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => aux_eq_lem_4920 ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, aux_sym_1247 j t, aux_sym_2187 j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (aux_sym_5336 i _ (aux_lem_22764 h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine eq_of_finset_lem_156 nm (aux_sym_5555 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (aux_sym_957 c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, aux_sym_838⟩ := mem_filter.1 hp
    obtain ⟨-, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := mem_filter.1 hq
    exact hn p q p1 aux_sym_1323 (funext fun t => (aux_sym_838 t).trans (aux_sym_4257 t).symm) (p2.trans aux_sym_1492.symm) e

def auxDef_11574 {a η : ℕ} (s : zmodDef a × F × zmodDef η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma aux_injective_lem_172 {a η : ℕ} : Function.Injective (auxDef_11574 (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma aux_lem_31268 {a η : ℕ} {g : (ι → F) → zmodDef a} {r : (ι → F) → F} {m : (ι → F) → zmodDef η} (hg : ∀ t, aux_sym_9419 (g · t))
    (hr : aux_sym_9419 r) (hm : ∀ t, aux_sym_9419 (m · t)) (t) : aux_sym_9419 fun x => auxDef_11574 (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def aux_decl_685 {η : ℕ} (nm w : zmodDef η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma aux_lem_18718 {η : ℕ} {nm w : (ι → F) → zmodDef η} (hn : ∀ t, aux_sym_9419 (nm · t)) (hw : ∀ t, aux_sym_9419 (w · t)) (r) :
    aux_sym_9419 fun x => aux_decl_685 (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end aux_sym_4249.AuxNs385.AuxNs1120
