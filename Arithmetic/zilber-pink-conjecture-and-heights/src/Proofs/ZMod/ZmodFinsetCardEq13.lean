module
public import Proofs.Finset.DetFinsetCardDefs
public import Proofs.Finset.FinsetCardSumEq23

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

lemma card_eq_lem_31 : card (aux_sym_5880 T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_eq_lem_183 : card (aux_sym_6671 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma aux_lem_23607 {ι B : Type} {f : (ι → F) → F} (h : aux_sym_9419 f) : aux_sym_9419 fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma aux_lem_21795 {ι B : Type} (b : B) : aux_sym_9419 fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma aux_sym_1461 {ι : Type} [Nonempty ι] (a : F) : aux_sym_9419 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace AuxStruct92
variable (G : AuxStruct92 T η) {m : (ι → F) → aux_sym_5880 T η → zmodDef η}
lemma aux_lem_798 (hm : ∀ i t, aux_sym_9419 (m · i t)) (s i t) : aux_sym_9419 fun x => G.aux_sym_6593 s (m x) i t :=
  (hm i t).map (· + G.aux_decl_365 s i.1 t)
lemma aux_lem_4966 [Nonempty ι] (hm : ∀ i t, aux_sym_9419 (m · i t)) (i t) : aux_sym_9419 fun x => G.mid (m x) i t := by
  simp only [aux_eq_lem_4664]
  exact aux_sym_9419.aux_lem_459 (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def aux_sym_105 (col : (aux_sym_5880 T η → zmodDef T) → aux_sym_5880 T η → zmodDef η) (s : Bool) : aux_sym_5880 T η → zmodDef η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma card_option_eq_lem_6 (hc : cardDef_48) (AuxStruct224 : Type) [Fintype AuxStruct224] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) → Bool → aux_sym_5880 T η → zmodDef η, (∀ c, aux_sym_1152 c → G.AuxNs149 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (o : (ι → F) → Bool → aux_sym_6671 T η → Option (Bool × Fin η) → F),
      (∀ j t, aux_sym_9419 (c · j t)) → (∀ s p t, aux_sym_9419 (o · s p t)) →
      aux_sym_5976 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card AuxStruct224 + T) ^ 5) fun x => aux_sym_294 (o x = G.aux_sym_6388 (c x) (m (c x)) ∧ aux_sym_1152 (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := card_eq_lem_93 hc (aux_sym_5880 T η) AuxStruct224 (Fin T) (σ := 2 * T) (η := η)
    (by rw [card_eq_lem_31, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have h_step_6258 : ∀ c, aux_sym_1152 c → G.AuxNs149 c (G.aux_sym_105 (col c)) := by
    intro c aux_sym_6589
    have h0 : AuxNs5963 c Prod.fst (col c Prod.fst) :=
      (hcol c _ aux_sym_6589).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ aux_sym_6589).1 i a
    · exact (hcol c _ aux_sym_6589).1 i a
    · exact h0
    · exact (hcol c _ aux_sym_6589).2 _ (G.aux_lem_18904 h0)
  refine ⟨fun c => G.aux_sym_105 (col c), h_step_6258, ?_⟩
  intro ι c o aux_sym_446 aux_sym_5811
  have : Nonempty ι := let ⟨i, _⟩ := aux_sym_446 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × aux_sym_5880 T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.aux_sym_6593 true (G.aux_sym_105 (col (c x)) true)) b.2.1 b.2.2) fun s => G.aux_sym_105 (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, aux_sym_9419 fun y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => aux_lem_23607 (aux_sym_446 j t)
  have hm : ∀ s i t, aux_sym_9419 fun y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => aux_lem_21795 _
  have hsrc : ∀ s j t, aux_sym_9419 fun y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F =>
      G.aux_decl_34 (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact aux_sym_1461 _
    · exact G.aux_lem_4966 (m := fun (y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have h_step_13189 : ∀ s i t, aux_sym_9419 fun y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F =>
      G.aux_sym_6593 s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.aux_lem_798 (m := fun (y : ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := card_lem_107 (ι := (ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.aux_decl_34 (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := of_card_lem_88 (ι := (ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card AuxStruct224 + T))
    (c := fun y => c fun i => y (.inl i)) (aux_sym_5829 := fun y => G.aux_sym_6593 true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (h_step_13189 true) (fun i t => aux_lem_21795 _)
    (by rw [card_eq_lem_31]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have aux_sym_5587 := card_lem_107 (ι := (ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η))) (J := Bool) fun s => of_card_option_lem_2 (ι := (ι ⊕ (Option Bool × aux_sym_5880 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card AuxStruct224 + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.aux_sym_2944 (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => aux_decl_685 (cond s (G.aux_sym_6593 false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    auxDef_11574 (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => aux_lem_31268 (hsrc s i) (hc' i _) (h_step_13189 s i))
    (fun i r => aux_lem_18718 (fun t => by cases s; exacts [aux_sym_1461 _, h_step_13189 false i t]) (fun t => aux_lem_21795 _) r)
    (fun p t => aux_lem_23607 (aux_sym_5811 s p t)) (le_of_eq (by rw [card_eq_lem_31, card_eq_lem_183]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := card_lem_40 (q := fun x => o x = G.aux_sym_6388 (c x) (G.aux_sym_105 (col (c x))) ∧ aux_sym_1152 (c x)) (H1.aux_decl_400 (H2.aux_decl_400 aux_sym_5587)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card AuxStruct224 + T + 2 * T + 1 ≤ 4 * (card AuxStruct224 + T) := by omega
    have h5 : (card AuxStruct224 + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card AuxStruct224 + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card AuxStruct224 + T) ^ 3 ≤ (card AuxStruct224 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card AuxStruct224 + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card AuxStruct224 + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have aux_sym_6135 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at aux_sym_6135 a3 a1 ⊢
    generalize (card AuxStruct224 + T + 2 * T + 1) ^ 5 = Z at aux_sym_6135 ⊢
    generalize (card AuxStruct224 + T) ^ 5 = X at aux_sym_6135 a3 a1 ⊢
    generalize (card AuxStruct224 + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, h_step_42921, aux_sym_9897⟩
    obtain ⟨hw, aux_sym_6589⟩ := aux_iff_lem_292.1 h_step_42921
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.aux_sym_105 (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.aux_sym_105 (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.aux_sym_6593 true (G.aux_sym_105 (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.aux_sym_6593 true (G.aux_sym_105 (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, aux_sym_6589⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := aux_sym_9897 s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (iff_of_option_lem aux_injective_lem_172 fun i j a a' e => (h_step_6258 _ aux_sym_6589).aux_lem_23902 s i j a a' e).1 hs
  · rintro ⟨rfl, ho, aux_sym_6589⟩
    refine ⟨fun s => by cases s <;> rfl, aux_iff_lem_292.2 ⟨rfl, aux_sym_6589⟩, fun s => ?_⟩
    refine (iff_of_option_lem aux_injective_lem_172 fun i j a a' e => (h_step_6258 _ aux_sym_6589).aux_lem_23902 s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
