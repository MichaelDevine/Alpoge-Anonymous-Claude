module

public import Proofs.Finset.FinsetCardSum83
public import Proofs.Finset.FinsetCardSum78
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3241
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {I I' AuxStruct224 Kv : Type} {n : ℕ}

def aux_sym_10572 (X : I → AuxStruct224 ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def AuxStruct17 [LT I] (T : AuxStruct224 → Prop) (X : I → AuxStruct224 ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def aux_decl_348 (X : Fin (n + 1) → AuxStruct224 ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → AuxStruct224 ⊕ Option Kv → F)

lemma aux_eq_zero_lem_726 : aux_decl_348 X 0 = 0 := rfl
lemma aux_eq_lem_11041 (p : Fin n) :
    aux_decl_348 X p.succ = if X p.succ (.inr none) = 1 then p.succ else aux_decl_348 X p.castSucc := rfl

lemma aux_le_lem_8090 (q : Fin (n + 1)) :
    aux_decl_348 X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ aux_decl_348 X q ∧ X (aux_decl_348 X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [aux_eq_zero_lem_726, Fin.le_zero_iff]
  | succ q ih =>
    rw [aux_eq_lem_11041]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def aux_sym_7087 : Prop := ∀ p : Fin n, aux_sym_10572 fun c : Bool => X (cond c p.succ (aux_decl_348 X p.castSucc))

lemma aux_iff_lem_1611 (c : AuxStruct17 (fun _ => True) X) : aux_sym_7087 X ↔ aux_sym_10572 X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨aux_sym_7039, hl⟩ := (aux_le_lem_8090 X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (aux_le_lem_8090 X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (aux_decl_348 X q.castSucc) (.inl t) :=
      aux_sym_7039.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p aux_sym_7039 hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma iff_of_option_lem_13 (U : Fin (n + 1) → AuxStruct224 ⊕ Option Kv → F) :
    (∀ p, U p = X (aux_decl_348 X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, aux_eq_lem_11041, aux_eq_zero_lem_726], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [aux_eq_lem_11041]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype AuxStruct224] [Fintype Kv]

lemma aux_lem_2345 {ι : Type} (u : Bool → AuxStruct224 ⊕ Option Kv → ι) :
    auxDef_9346 (10 ^ 6 * (card AuxStruct224 + card Kv + 2)) fun x => aux_sym_294 (aux_sym_10572 fun c i => x (u c i)) := by
  refine aux_lem_18852 (aux_lem_33111 (aux_lem_18076 _ _ _ _ (aux_sym_9419.aux_sym_353 (u true (.inr none))) <|
    aux_lem_18076 _ _ _ _ (aux_sym_9419.aux_sym_353 (u false (.inr none))) <|
    aux_lem_20789 (card_lem_135 (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [aux_sym_10572, AuxNs288]

lemma card_option_lem_3 : auxDef_9346 (10 ^ 7 * ((n + 1) * (card AuxStruct224 + card Kv + 1)))
    fun x : Fin (n + 1) × (AuxStruct224 ⊕ Option Kv) → F => aux_sym_294 (aux_sym_7087 x.curry) := by
  refine aux_lem_18852 (card_lem_40 (B := Fin (n + 1) × (AuxStruct224 ⊕ Option Kv))
    (aux_lem_26413 (aux_lem_26413 (card_eq_lem_35 (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _) (card_lem_107 fun p : Fin n => card_lem_107 fun i =>
        aux_lem_26413 (aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inl (p.succ, .inr none))) (aux_sym_9419.aux_sym_353 (.inr (p.succ, i)))
          (aux_sym_9419.aux_sym_353 (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inl (p.succ, .inr none))) (aux_sym_9419.aux_sym_353 (.inr (p.succ, i)))
          (aux_sym_9419.aux_sym_353 (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (card_lem_107 fun p : Fin n => aux_lem_2345 fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (aux_decl_348 x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := iff_of_option_lem_13 x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [aux_sym_10572] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [aux_sym_10572] using h p⟩
  · simp
    nlinarith

lemma card_option_eq_lem_4 [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (AuxStruct224 ⊕ Option Kv) → F) → aux_sym_7418,
    auxDef_9346 (10 ^ 7 * (card I * (card AuxStruct224 + card Kv + 1))) Φ ∧ (∀ x, AuxNs5954 (Φ x)) ∧
    ∀ x, AuxStruct17 (fun _ => True) x.curry → Φ x = aux_sym_294 (aux_sym_10572 x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, aux_lem_20789 card_option_lem_3 (Prod.map o id), fun _ => AuxNs5954.aux_sym_294 _,
    fun x hx => aux_eq_lem_4920 ?_⟩
  exact (aux_iff_lem_1611 (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end aux_sym_4249.AuxNs385.AuxNs3241
