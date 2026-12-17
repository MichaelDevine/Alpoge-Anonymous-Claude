module
public import Proofs.ZMod.ZmodFinsetCard24
public import Proofs.Finset.ExpFinsetCardLe5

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

lemma card_lt_lem_7 (j : J') : auxDef_9288 j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma aux_eq_lem_5405 {i j : J'} (h : auxDef_9288 i = auxDef_9288 j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma eq_of_card_lem_33 {n : ℕ} (h : n < card J') : ∃ j : J', auxDef_9288 j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [auxDef_9288]⟩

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
  have key : ∀ c : J → Bool ⊕ AuxStruct224 → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, auxDef_11500 cd S j (.inl true) = 1 ↔ S j := fun j => by simp [auxDef_11500, aux_eq_lem_2435]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma iff_of_card_lem_5 (hS : aux_decl_458 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : AuxNs6062 (auxDef_11500 cd S) (auxDef_1175 cd S) v v' ↔ ∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → v j = v' j' := by
  have act : ∀ q : Prop, (aux_sym_294 q : F) = 1 → q := fun q h => by rwa [aux_eq_lem_2435] at h
  have hN : ∀ j, S j → aux_sym_332 S j < card J' := fun j hj => (aux_lt_lem_1161 hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, aux_sym_6589, -⟩ := H (.inl j) (show (aux_sym_294 (S j) : F) = 1 from aux_eq_lem_2840 hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (aux_sym_332 S j) = cd (auxDef_9288 i) := ht
      obtain rfl : i = j' := aux_eq_lem_5405 ((hcd _ (hN j hj) _ (card_lt_lem_7 i) ht').symm.trans e)
      exact aux_sym_6589
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := eq_of_card_lem_33 (hN j hj)
      refine ⟨.inr j', show (aux_sym_294 (auxDef_9288 j' < aux_decl_458 S) : F) = 1 from aux_eq_lem_2840 (hj' ▸ aux_lt_lem_1161 hj),
        show cd (aux_sym_332 S j) = cd (auxDef_9288 j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (aux_sym_332 S j) = cd (aux_sym_332 S k) := ht
        exact .inl (congrArg _ (aux_sym_2180 hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (aux_sym_332 S j) = cd (auxDef_9288 k) := ht
        exact .inr (congrArg _ (aux_eq_lem_5405 ((hcd _ (hN j hj) _ (card_lt_lem_7 k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := aux_eq_lem_9502 (act (auxDef_9288 j' < aux_decl_458 S) hi)
      refine ⟨.inl j, show (aux_sym_294 (S j) : F) = 1 from aux_eq_lem_2840 hj,
        show cd (auxDef_9288 j') = cd (aux_sym_332 S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (auxDef_9288 j') = cd (aux_sym_332 S k) := ht
        exact .inr (congrArg _ (aux_sym_2180 hk' hj ((hcd _ (card_lt_lem_7 j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (auxDef_9288 j') = cd (auxDef_9288 k) := ht
        exact .inl (congrArg _ (aux_eq_lem_5405 (hcd _ (card_lt_lem_7 j') _ (card_lt_lem_7 k) ht').symm))

lemma sum_prod_eq_zero_of_card_lem [Fintype Y] [Zero Y] (hS : aux_decl_458 S ≤ card J') (p : J → Y) (V : Y → aux_sym_7418) :
    ∑ y : J' → Y, aux_sym_294 (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') *
      ∏ j', (if auxDef_9288 j' < aux_decl_458 S then V (y j') else aux_sym_294 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') ↔
      ∀ j', ∀ j, aux_decl_87 S (auxDef_9288 j') = some j → p j = y j' := fun y => by
    simp only [aux_iff_lem_756]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, aux_sym_294 (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') *
      ∏ j', (if auxDef_9288 j' < aux_decl_458 S then V (y j') else aux_sym_294 (y j' = 0)) =
      ∏ j', (aux_sym_294 (∀ j, aux_decl_87 S (auxDef_9288 j') = some j → p j = y j') *
        (if auxDef_9288 j' < aux_decl_458 S then V (y j') else aux_sym_294 (y j' = 0))) := fun y => by
    rw [aux_eq_lem_4920 (hQ y), ← prod_eq_lem_128 (fun j' => ∀ j, aux_decl_87 S (auxDef_9288 j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_prod_eq_lem_34 (X := fun _ : J' => Y) (fun j' y => aux_sym_294 (∀ j, aux_decl_87 S (auxDef_9288 j') = some j → p j = y) *
    (if auxDef_9288 j' < aux_decl_458 S then V y else aux_sym_294 (y = 0)))]
  rw [← prod_eq_of_option_lem_7 (fun j' : J' => aux_decl_87 S (auxDef_9288 j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : aux_decl_87 S (auxDef_9288 j') with _ | j
    · have hc : ¬ auxDef_9288 j' < aux_decl_458 S := not_lt.2 (aux_iff_lem_1169.1 hn)
      simp [hc, aux_sym_1225]
    · obtain ⟨hj, e⟩ := aux_iff_lem_756.1 hn
      have hc : auxDef_9288 j' < aux_decl_458 S := e ▸ aux_lt_lem_1161 hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, sum_eq_lem_914, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := eq_of_card_lem_33 ((aux_lt_lem_1161 hS').trans_le hS)
    refine ⟨j', aux_iff_lem_756.2 ⟨hS', hj'.symm⟩, fun i hi => aux_eq_lem_5405 ((aux_iff_lem_756.1 hi).2.symm.trans hj'.symm)⟩

def aux_sym_1607 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) (a : F) (p : P → F) (w : W₀ → F) : aux_sym_7418 :=
  if a = 1 then aux_sym_294 (w = 0) else aux_sym_3464 (Sum.elim p w)
def auxDef_5214 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) (a : F) (p : P → F) (w : W₀ → F) : aux_sym_7418 :=
  if a = 1 then aux_sym_3464 (Sum.elim p w) else aux_sym_294 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype AuxStruct224]

lemma sum_eq_lem_449 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) {E : (W₀ → F) → aux_sym_7418} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, aux_sym_1607 aux_sym_3464 (aux_sym_294 s) p w * E w = if s then 1 else ∑ w, aux_sym_3464 (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [aux_sym_1607, hs, sum_eq_lem_921, h]
  · simp [aux_sym_1607, hs]
lemma sum_eq_zero_lem_16 (aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418) {E : (W₀ → F) → aux_sym_7418} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, auxDef_5214 aux_sym_3464 (aux_sym_294 s) p w * E w = if s then ∑ w, aux_sym_3464 (Sum.elim p w) * E w else aux_sym_294 (p = 0) := by
  by_cases hs : s
  · simp [auxDef_5214, hs]
  · rw [aux_sym_7818 hs]
    simp only [auxDef_5214, hs, zero_ne_one, ↓reduceIte, ← aux_eq_lem_2442, mul_assoc]
    rw [← Finset.mul_sum, sum_eq_lem_921, h, mul_one]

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
  classical
  have h_step_18200 : ∀ (c : J → Bool ⊕ AuxStruct224 → F) (c' : J' → Bool ⊕ AuxStruct224 → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), aux_sym_10171 cd R₀ R₁ S p c c' y w w' = aux_sym_294 (c = auxDef_11500 cd S) * aux_sym_294 (c' = auxDef_1175 cd S) *
      ((∏ j, aux_sym_1607 R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', auxDef_5214 R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : aux_sym_294 (auxDef_9843 cd c c') * aux_sym_294 (∀ j, c j (.inl true) = 1 ↔ S j) = (aux_sym_294 (c = auxDef_11500 cd S) * aux_sym_294 (c' = auxDef_1175 cd S) : aux_sym_7418) := by
      rw [aux_eq_lem_2442, aux_eq_lem_4920 (aux_iff_lem_2031 c c'), ← aux_eq_lem_2442]
    rw [aux_sym_10171, Finset.prod_mul_distrib, prod_eq_lem_128, ← key]
    ring
  rw [Finset.sum_eq_single (auxDef_11500 cd S) (fun c _ hc => by simp [h_step_18200, hc]) (by simp),
    Finset.sum_eq_single (auxDef_1175 cd S) (fun c _ hc => by simp [h_step_18200, hc]) (by simp)]
  simp only [h_step_18200, aux_eq_lem_4920 (iff_of_card_lem_5 hS hcd _ _), hp.eq_iff, aux_eq_lem_14101, one_mul]
  simp only [auxDef_11500, auxDef_1175, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, aux_sym_294 (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') *
          ((∏ j, ∑ x, aux_sym_1607 R₀ (aux_sym_294 (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, auxDef_5214 R₁ (aux_sym_294 (auxDef_9288 j' < aux_decl_458 S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sum_prod_eq_lem_34 (X := fun _ : J => W₀ → F) (fun j x => aux_sym_1607 R₀ (aux_sym_294 (S j)) (p j) x * E₀ x),
          ← sum_prod_eq_lem_34 (X := fun _ : J' => W₁ → F) (fun j' x => auxDef_5214 R₁ (aux_sym_294 (auxDef_9288 j' < aux_decl_458 S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, aux_sym_294 (∀ j j', S j → aux_sym_332 S j = auxDef_9288 j' → p j = y j') *
          ∏ j', (if auxDef_9288 j' < aux_decl_458 S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else aux_sym_294 (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [sum_eq_lem_449 R₀ h₀, sum_eq_zero_lem_16 R₁ h₁]
      ring
    _ = _ := by
      have hs := sum_prod_eq_zero_of_card_lem (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end AuxNs3306
end
end aux_sym_4249.AuxNs385
