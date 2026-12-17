module

public import Proofs.Finset.FinsetCardOptionDefs
public import Proofs.Finset.FinsetCardSumEq6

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

variable {T η : ℕ} {ι AuxStruct224 Kv : Type}

lemma card_eq_lem_31 : card (aux_sym_5880 T η) = 2 ^ T * 2 ^ η := by simp
lemma card_eq_lem_183 : card (aux_sym_6671 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace AuxStruct92
variable (G : AuxStruct92 T η) {m : (ι → F) → aux_sym_5880 T η → zmodDef η}
lemma aux_lem_798 (hm : ∀ i t, aux_sym_9419 (m · i t)) (s i t) : aux_sym_9419 fun x => G.aux_sym_6593 s (m x) i t :=
  (hm i t).map (· + G.aux_decl_365 s i.1 t)
lemma aux_lem_4966 [Nonempty ι] (hm : ∀ i t, aux_sym_9419 (m · i t)) (i t) : aux_sym_9419 fun x => G.mid (m x) i t := by
  simp only [aux_eq_lem_4664]
  exact aux_sym_9419.aux_lem_459 (fun _ => hm i _) fun _ => .const _

def aux_sym_105 (col : (aux_sym_5880 T η → zmodDef T) → aux_sym_5880 T η → zmodDef η) (s : Bool) : aux_sym_5880 T η → zmodDef η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma card_option_eq_lem_6 (hc : cardDef_48) (AuxStruct224 : Type) [Fintype AuxStruct224] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) → Bool → aux_sym_5880 T η → zmodDef η, (∀ c, aux_sym_1152 c → G.AuxNs149 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (o : (ι → F) → Bool → aux_sym_6671 T η → Option (Bool × Fin η) → F),
      (∀ j t, aux_sym_9419 (c · j t)) → (∀ s p t, aux_sym_9419 (o · s p t)) →
      aux_sym_5976 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card AuxStruct224 + T) ^ 5) fun x => aux_sym_294 (o x = G.aux_sym_6388 (c x) (m (c x)) ∧ aux_sym_1152 (c x)) := by
  have aux_sym_5952 : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := card_eq_lem_93 hc (aux_sym_5880 T η) AuxStruct224 (Fin T) (σ := 2 * T) (η := η) (card_eq_lem_31.trans_le aux_sym_5952) (by omega)
  have ok : ∀ c, aux_sym_1152 c → G.AuxNs149 c (G.aux_sym_105 (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (aux_lem_18904 n0)]
  refine ⟨fun c => G.aux_sym_105 (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × aux_sym_5880 T η × Fin η
  have lb : ∀ b j t, aux_sym_9419 fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .aux_sym_353 _
  have h_step_23899 : ∀ j t, aux_sym_9419 fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).aux_sym_9758 Sum.inl
  let m : (ι ⊕ B → F) → Bool → aux_sym_5880 T η → zmodDef η := fun x s j t => x (.inr (some s, j, t))
  have aux_sym_2767 : ∀ s j t, aux_sym_9419 fun x => G.aux_decl_34 (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.aux_lem_4966 (lb _) j t]
  have lp : ∀ (s : Bool) (j : aux_sym_5880 T η) t, aux_sym_9419 fun x => cond s (G.aux_sym_6593 false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.aux_lem_798 (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413
    (card_lem_107 fun s : Bool => h1 _ _ (fun x => G.aux_decl_34 (m x) s) (fun x => m x s) h_step_23899 (aux_sym_2767 s) (lb (some s)))
    (of_card_lem_88 (b := 10 * (card AuxStruct224 + T)) (aux_sym_5829 := fun x => G.aux_sym_6593 true (m x true)) h_step_23899 (G.aux_lem_798 (lb _) _)
      (lb none) (card_eq_lem_31.le.trans (by omega)) hM (by simp; omega)))
    (card_lem_107 fun s : Bool => of_card_option_lem_2 (b := 10 * (card AuxStruct224 + T)) (ν := fun x => G.aux_sym_2944 (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => aux_decl_685 (cond s (G.aux_sym_6593 false (m x false) i) i.2) fun t => x (.inr (none, i, t))) auxDef_11574
      (fun j => h_step_23899 j (.inl true)) (fun j => aux_lem_31268 (aux_sym_2767 s j) (h_step_23899 j _) (G.aux_lem_798 (lb _) s j))
      (fun j => aux_lem_18718 (lp s j) (lb none j)) (fun p t => (lo s p t).aux_sym_9758 Sum.inl)
      ((congrArg₂ (· + ·) card_eq_lem_31 card_eq_lem_183).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.aux_sym_6593 true (G.aux_sym_105 (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.aux_sym_105 (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, aux_iff_lem_292]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, aux_sym_7858⟩
      have e : m (Sum.elim x b) = G.aux_sym_105 (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 aux_sym_7858
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [aux_sym_6388, ← e2] using (iff_of_option_lem aux_injective_lem_172 ((ok _ h).aux_lem_23902 s)).1 (aux_sym_7858 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (iff_of_option_lem aux_injective_lem_172 ((ok _ h).aux_lem_23902 s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (aux_sym_5880 T η), card_eq_lem_31, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card AuxStruct224 + T + 2 * T + 1) ^ 5 ≤ (4 * (card AuxStruct224 + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card AuxStruct224 + T) ^ 3 ≤ (card AuxStruct224 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card AuxStruct224 + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card AuxStruct224 + T) ^ 5 = y, (card AuxStruct224 + T) ^ 3 = z, (card AuxStruct224 + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end AuxStruct92

end
end aux_sym_4249.AuxNs385.AuxNs1120
