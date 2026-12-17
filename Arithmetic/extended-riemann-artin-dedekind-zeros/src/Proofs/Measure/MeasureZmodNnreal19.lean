module

public import Proofs.Measure.MeasureZmodExp8
import Proofs.ZMod.ZmodFinsetCard20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

def o₁ (sc : AuxStruct286) : ℝ := aux_sym_7357.aux_decl_302 sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def aux_sym_9581 (h η : ℝ) (P : σ → aux_sym_2427) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).aux_sym_3831 h η

def nnrealDef_34 (θ : ℝ≥0) (P : σ → aux_sym_2427) : σ → aux_sym_2427 := fun α j k => P α j k - θ

def nnrealDef_87 (θ : ℝ≥0) (P : σ → aux_sym_2427) : σ → aux_sym_2427 := fun α j k => min (P α j k) θ

def nnrealDef_179 (c : ℝ≥0) (P : σ → aux_sym_2427) : σ → aux_sym_2427 := fun α j k => c * P α j k

def AuxNs434 (P : σ → aux_sym_2427) (α : σ) : Prop := ∀ j k, P α j k = 0

def auxDef_8175 (P : σ → aux_sym_2427) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if AuxNs434 P α then q₂ α else q α

def zmodDef_146 (P : σ → aux_sym_2427) {q q₂ : σ → ℕ} (V : Box (auxDef_8175 P q q₂) × Box q) : Box q := fun α =>
  if AuxNs434 P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace AuxNs6208

theorem aux_lem_18635 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : AuxNs234 f) : AuxNs234 fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem aux_lem_24056 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : AuxNs234 f) : AuxNs234 fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def zmodDef_99 (P : σ → aux_sym_2427) (q q₂ : σ → ℕ) (α : σ) : ZMod (auxDef_8175 P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun aux_sym_1303 => if AuxNs434 P α then aux_sym_1303.2 else ((aux_sym_1303.1.val : ℕ) : ZMod (q α))

theorem aux_lem_28901 (P : σ → aux_sym_2427) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (auxDef_8175 P q q₂ α)] (α : σ) : AuxNs234 (zmodDef_99 P q q₂ α) := by
  by_cases h : AuxNs434 P α
  · have e : zmodDef_99 P q q₂ α = Prod.snd := by
      funext aux_sym_1303
      simp only [zmodDef_99, if_pos h]
    rw [e]
    exact AuxNs207.aux_lem_22134
  · have hq : auxDef_8175 P q q₂ α = q α := if_neg h
    have e : zmodDef_99 P q q₂ α = fun aux_sym_1303 => ((aux_sym_1303.1.val : ℕ) : ZMod (q α)) := by
      funext aux_sym_1303
      simp only [zmodDef_99, if_neg h]
    have hb : Function.Bijective fun a : ZMod (auxDef_8175 P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact aux_lem_24056 (f := Prod.fst) hb AuxNs207.aux_lem_22755

end AuxNs6208

theorem aux_lem_19730 (P : σ → aux_sym_2427) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (auxDef_8175 P q q₂ α)] : AuxNs234 (zmodDef_146 (q := q) (q₂ := q₂) P) :=
  AuxNs6208.aux_lem_18635
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (auxDef_8175 P q q₂ α)) fun α => ZMod (q α)).symm
    (aux_lem_5835 (f := fun α => AuxNs6208.zmodDef_99 P q q₂ α) fun α => AuxNs6208.aux_lem_28901 P q q₂ α)

def auxDef_8418 {w : aux_sym_9833.AuxNs1686} (P : σ → aux_sym_2427) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (auxDef_8175 P q q₂ α)] (y : AuxStruct302 w (Box q)) :
    AuxStruct302 w (Box (auxDef_8175 P q q₂)) :=
  push (aux_sym_254 (zmodDef_146 P) (aux_lem_19730 P) y)

def aux_sym_9653 {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem aux_lem_8170 {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : AuxNs234 (aux_sym_9653 d (q := q)) := by
  have hi : Function.Injective (aux_sym_9653 d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [aux_sym_9653, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [aux_sym_9653, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (aux_sym_9653 d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [aux_sym_9653, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [aux_sym_9653, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact AuxNs207.aux_lem_18682 (Equiv.ofBijective _ ⟨hi, hs⟩)

def auxDef_7435 {w : aux_sym_9833.AuxNs1686} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : AuxStruct302 w (Box q)) :
    AuxStruct302 w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (aux_sym_254 (aux_sym_9653 d) (aux_lem_8170 d) y)

def auxDef_2077 (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem aux_lem_1225 (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : AuxNs234 (auxDef_2077 N (q := q)) := by
  have hi : Function.Injective (auxDef_2077 N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (auxDef_2077 N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact AuxNs207.aux_lem_18682 (Equiv.ofBijective _ ⟨hi, hs⟩)

def auxDef_7160 {w : aux_sym_9833.AuxNs1686} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : AuxStruct302 w (Box q)) :
    AuxStruct302 w (Box fun p : Fin N × σ => q p.2) :=
  aux_sym_254 (auxDef_2077 N) (aux_lem_1225 N) (AuxStruct302.aux_decl_151 fun _ : Fin N => y)

end aux_sym_10207.aux_sym_5838
