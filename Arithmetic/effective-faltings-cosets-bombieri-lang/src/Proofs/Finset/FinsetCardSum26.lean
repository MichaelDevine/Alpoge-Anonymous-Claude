module

public import Proofs.ZMod.ZmodFinsetCard4
public import Proofs.Matrix.MatrixExpFinsetLe

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs3306
variable [Val] {J J' AuxStruct224 P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def auxDef_9288 (j : J') : ℕ := Fintype.equivFin J' j

lemma card_lt_lem_7 (j : J') : auxDef_9288 j < card J' := (Fintype.equivFin J' j).2
lemma aux_eq_lem_5405 {i j : J'} (h : auxDef_9288 i = auxDef_9288 j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma eq_of_card_lem_33 {n : ℕ} (h : n < card J') : ∃ j : J', auxDef_9288 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [auxDef_9288]⟩

def auxDef_11500 (cd : ℕ → AuxStruct224 → F) (S : J → Prop) (j : J) : Bool ⊕ AuxStruct224 → F :=
  Sum.elim (fun b => cond b (aux_sym_294 (S j)) 0) (cd (aux_sym_332 S j))
def auxDef_1175 (cd : ℕ → AuxStruct224 → F) (S : J → Prop) (j : J') : Bool ⊕ AuxStruct224 → F :=
  Sum.elim (fun b => cond b (aux_sym_294 (auxDef_9288 j < aux_decl_458 S)) 1) (cd (auxDef_9288 j))
def auxDef_9843 (cd : ℕ → AuxStruct224 → F) (c : J → Bool ⊕ AuxStruct224 → F) (c' : J' → Bool ⊕ AuxStruct224 → F) : Prop :=
  c = auxDef_11500 cd (fun j => c j (.inl true) = 1) ∧ c' = auxDef_1175 cd fun j => c j (.inl true) = 1
def AuxNs6062 (c : J → Bool ⊕ AuxStruct224 → F) (c' : J' → Bool ⊕ AuxStruct224 → F) (v : J → Y) (v' : J' → Y) : Prop :=
  auxDef_5885 (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → AuxStruct224 → F} {S : J → Prop}

lemma aux_iff_lem_2031 (c : J → Bool ⊕ AuxStruct224 → F) (c' : J' → Bool ⊕ AuxStruct224 → F) :
    auxDef_9843 cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = auxDef_11500 cd S ∧ c' = auxDef_1175 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [auxDef_9843, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, auxDef_11500 cd S j (.inl true) = 1 ↔ S j := fun j => aux_sym_9302
    exact ⟨by rw [auxDef_9843, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma iff_of_card_lem_5 (hS : aux_decl_458 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : AuxNs6062 (auxDef_11500 cd S) (auxDef_1175 cd S) v v' ↔ ∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → v j = v' j' := by
  have lt : ∀ j, S j → aux_sym_332 S j < card J' := fun j h => (aux_lt_lem_1161 h).trans_le hS
  simp only [AuxNs6062, auxDef_5885, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, auxDef_11500, auxDef_1175, cond, aux_sym_9302]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ aux_lt_lem_1161 a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := eq_of_card_lem_33 (lt j a)
      refine .inr ⟨j', e ▸ aux_lt_lem_1161 a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (aux_sym_2180 b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (aux_eq_lem_5405 ((hcd _ (lt j a) _ (card_lt_lem_7 i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := aux_eq_lem_9502 a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (aux_sym_2180 b' b ((hcd _ (card_lt_lem_7 j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (aux_eq_lem_5405 (hcd _ (card_lt_lem_7 j') _ (card_lt_lem_7 i) t).symm))

lemma sum_prod_eq_zero_of_card_lem [Fintype Y] [Zero Y] (hS : aux_decl_458 S ≤ card J') (p : J → Y) (V : Y → aux_sym_7418) :
    ∑ y : J' → Y, aux_sym_294 (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') *
      ∏ j', (if auxDef_9288 j' < aux_decl_458 S then V (y j') else aux_sym_294 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, aux_sym_294 (∀ j, S j → aux_sym_332 S j = auxDef_9288 j' → p j = v) *
      (if auxDef_9288 j' < aux_decl_458 S then V v else aux_sym_294 (v = 0)) =
      (aux_decl_87 S (auxDef_9288 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : aux_decl_87 S (auxDef_9288 j') with _ | j
    · have h := aux_iff_lem_1169.1 e
      have : ∀ v, ∀ j, S j → aux_sym_332 S j = auxDef_9288 j' → p j = v := fun v j a b => absurd (aux_lt_lem_1161 a) (b ▸ h.not_gt)
      simpa [aux_eq_lem_2840 (this _), h.not_gt] using sum_eq_lem_921 (K := aux_sym_7418) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := aux_iff_lem_756.1 e
      have : ∀ v, (∀ i, S i → aux_sym_332 S i = auxDef_9288 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [aux_sym_2180 a' a (b'.trans b.symm)]⟩
      have l : auxDef_9288 j' < aux_decl_458 S := b ▸ aux_lt_lem_1161 a
      simp [this, l, a]
  rw [← prod_eq_of_option_lem_7 (fun j' : J' => aux_decl_87 S (auxDef_9288 j')) _ fun j h => ?_]
  · simp only [← one, ← sum_prod_eq_lem_34]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_eq_lem_128, aux_eq_lem_4920 forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := eq_of_card_lem_33 ((aux_lt_lem_1161 a).trans_le hS)
    exact ⟨j', aux_iff_lem_756.2 ⟨a, e.symm⟩, fun i q => aux_eq_lem_5405 ((aux_iff_lem_756.1 q).2.symm.trans e.symm)⟩

def aux_sym_1607 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) (a : F) (p : P → F) (w : W₀ → F) : aux_sym_7418 :=
  if a = 1 then aux_sym_294 (w = 0) else aux_sym_3464 (Sum.elim p w)
def auxDef_5214 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) (a : F) (p : P → F) (w : W₀ → F) : aux_sym_7418 :=
  if a = 1 then aux_sym_3464 (Sum.elim p w) else aux_sym_294 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype AuxStruct224]

lemma sum_eq_lem_449 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) {E : (W₀ → F) → aux_sym_7418} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, aux_sym_1607 aux_sym_3464 (aux_sym_294 s) p w * E w = if s then 1 else ∑ w, aux_sym_3464 (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [aux_sym_1607, a, h]
lemma sum_eq_zero_lem_16 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) {E : (W₀ → F) → aux_sym_7418} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, auxDef_5214 aux_sym_3464 (aux_sym_294 s) p w * E w = if s then ∑ w, aux_sym_3464 (Sum.elim p w) * E w else aux_sym_294 (p = 0) := by
  by_cases a : s
  · simp [auxDef_5214, a]
  · by_cases b : p = 0 <;> simp [auxDef_5214, a, b, h]

def aux_sym_10171 (cd : ℕ → AuxStruct224 → F) (R₀ : (P ⊕ W₀ → F) → aux_sym_7418) (R₁ : (P ⊕ W₁ → F) → aux_sym_7418) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ AuxStruct224 → F) (c' : J' → Bool ⊕ AuxStruct224 → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : aux_sym_7418 :=
  aux_sym_294 (auxDef_9843 cd c c') * ((∏ j, aux_sym_294 (c j (.inl true) = 1 ↔ S j) * aux_sym_1607 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', auxDef_5214 R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem sum_prod_of_card_lem_2 (hS : aux_decl_458 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → aux_sym_7418) (R₁ : (P ⊕ W₁ → F) → aux_sym_7418) {E₀ : (W₀ → F) → aux_sym_7418} {E₁ : (W₁ → F) → aux_sym_7418} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {aux_sym_3743 : (P → F) → Y} (hp : aux_sym_3743.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ AuxStruct224 → F, ∑ y, ∑ w, ∑ w', aux_sym_10171 cd R₀ R₁ S p c c' y w w' *
      (aux_sym_294 (AuxNs6062 c c' (fun j => aux_sym_3743 (p j)) fun j => aux_sym_3743 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ AuxStruct224 → F) y w w', aux_sym_10171 cd R₀ R₁ S p c c' y w w' *
      (aux_sym_294 (AuxNs6062 c c' (fun j => aux_sym_3743 (p j)) fun j => aux_sym_3743 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      aux_sym_294 (c = auxDef_11500 cd S) * (aux_sym_294 (c' = auxDef_1175 cd S) * (aux_sym_294 (AuxNs6062 c c' (fun j => aux_sym_3743 (p j)) fun j => aux_sym_3743 (y j)) *
        ((∏ j, aux_sym_1607 R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, auxDef_5214 R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (aux_sym_294 (c = _)), aux_eq_lem_2442, ← aux_eq_lem_4920 (aux_iff_lem_2031 c c'), ← aux_eq_lem_2442]
    simp only [aux_sym_10171, prod_mul_distrib, prod_eq_lem_128]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_eq_lem_921]
  rw [sum_prod_eq_lem_34 fun j w => aux_sym_1607 R₀ (auxDef_11500 cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_prod_eq_lem_34 fun j w => auxDef_5214 R₁ (auxDef_1175 cd S j (.inl true)) (y j) w * E₁ w]
  simp only [iff_of_card_lem_5 hS hcd, hp.eq_iff, auxDef_11500, auxDef_1175, Sum.elim_inl, cond, sum_eq_lem_449 _ h₀, sum_eq_zero_lem_16 _ h₁,
    mul_left_comm (aux_sym_294 _), ← mul_sum]
  rw [sum_prod_eq_zero_of_card_lem hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end AuxNs3306
end
end aux_sym_4249.AuxNs385
