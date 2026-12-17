module

public import Proofs.Finset.FinsetCardSum62

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209
variable {𝓦 : AuxNs4427} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma aux_le_lem_7941 (row s) : aux_sym_3695 row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [aux_sym_3695]

def aux_sym_4665 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < aux_sym_3695 row (st t.1)
def auxDef_9767 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def aux_sym_502 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → aux_sym_7418) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : aux_sym_7418 :=
  aux_sym_294 ok * ∏ j : Fin z, if j < c then ψ (st j) (auxDef_9767 cl j x) else 1
def auxDef_7508 (A : aux_sym_4547 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : aux_sym_7418 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (aux_le_lem_7941 ..)))))
  else 1
def auxDef_2216 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def auxDef_5542 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (auxDef_9173 row s true) (.inr (false, p)) = w (auxDef_9173 row s false) (.inl (cl (auxDef_9173 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma sum_lt_lem_30 : aux_sym_5 (aux_sym_4665 row c st) = ∑ j : Fin z, if j < c then aux_sym_3695 row (st j) else 0 := by
  rw [sum_eq_lem_362]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [aux_sym_4665, h, aux_eq_lem_13941, Fin.card_filter_val_lt, aux_le_lem_7941]
lemma sum_lt_lem_5 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma aux_le_lem_9015 (hc : c ≤ z) : aux_sym_5 (aux_sym_4665 row c st) ≤ 8 * c := by
  rw [sum_lt_lem_30, ← sum_lt_lem_5 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [aux_le_lem_7941 .., le_rfl]
lemma aux_le_lem_9857 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ aux_sym_5 (aux_sym_4665 true c st) + J = 8 * c ∧
    aux_sym_5 (aux_sym_4665 false c st) = 3 * c + 5 * J + 5 * aux_sym_5 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨aux_sym_5 fun j : Fin z => j < c ∧ st j = .inl true,
    (aux_lem_21254 fun j h => h.1).trans (by rw [aux_eq_lem_13941, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [sum_lt_lem_30] <;> simp only [sum_eq_lem_83, mul_sum, ← sum_lt_lem_5 hc 8, ← sum_lt_lem_5 hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, aux_sym_3695]

variable (row c st) in
abbrev AuxNs184 := Σ j : {j : Fin z // j < c}, Fin (aux_sym_3695 row (st j))
def aux_sym_2944 (t : AuxNs184 row c st) : Fin z := .ofNat z (aux_sym_332 (aux_sym_4665 row c st) (t.1, t.2.castLE (aux_le_lem_7941 ..)))
lemma aux_lem_18741 (hc : 8 * c ≤ z) (t : AuxNs184 row c st) :
    aux_sym_2944 t = aux_sym_332 (aux_sym_4665 row c st) (t.1, t.2.castLE (aux_le_lem_7941 ..)) ∧ aux_sym_2944 t < aux_sym_5 (aux_sym_4665 row c st) := by
  have h : aux_sym_332 (aux_sym_4665 row c st) (t.1, t.2.castLE (aux_le_lem_7941 ..)) < aux_sym_5 (aux_sym_4665 row c st) :=
    aux_lt_lem_1161 ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((aux_le_lem_9015 (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma aux_lem_23902 (hc : 8 * c ≤ z) : (aux_sym_2944 : AuxNs184 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (aux_sym_2180 (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((aux_lem_18741 hc _).1.symm.trans ((congrArg Fin.val e).trans (aux_lem_18741 hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma aux_iff_lem_2052 (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : AuxNs184 row c st, aux_sym_2944 t = p) ↔ p < aux_sym_5 (aux_sym_4665 row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (aux_lem_18741 hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := aux_eq_lem_9502 h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((aux_lem_18741 hc _).1.trans e)⟩

def aux_sym_84 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : AuxNs184 row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend aux_sym_2944 θ 0 u.2)
      (if u.2 < c * 4 then x (auxDef_9173 row (v = 2) false) (cl (auxDef_9173 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma aux_injective_lem_158 (hc : 8 * c ≤ z) : (aux_sym_84 cl x : (AuxNs184 row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [aux_sym_84, (aux_lem_23902 hc).extend_apply] using congrFun (congrFun e 0) (true, aux_sym_2944 t)
lemma aux_eq_zero_lem_640 (hc : 8 * c ≤ z) (θ : AuxNs184 row c st → 𝓦.W) (v u)
    (h : ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u) :
    aux_sym_84 cl x θ v u = 0 := by
  unfold aux_sym_84
  by_cases aux_sym_6589 : v = 0 ∨ v = 2
  · rw [if_pos aux_sym_6589]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨aux_sym_6589, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨aux_sym_6589, (aux_iff_lem_2052 hc p).1 hp⟩
  · exact if_neg aux_sym_6589
lemma aux_lem_26043 (θ : AuxNs184 row c st → 𝓦.W) :
    auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (aux_sym_84 cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [aux_sym_84, auxDef_9173, hp], fun p _ => by simp [aux_sym_84]⟩
lemma aux_lem_18220 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (aux_sym_3195 : ∀ v u, ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u → y v u = 0)
    (aux_sym_9254 : auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : AuxNs184 row c st → 𝓦.W, aux_sym_84 cl x θ = y := by
  refine ⟨fun t => y 0 (true, aux_sym_2944 t), funext fun v => funext fun u => ?_⟩
  by_cases hl : auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [aux_sym_84, auxDef_9173, hp] using (aux_sym_9254.1 false p hp).symm
      · simpa [aux_sym_84, auxDef_9173, hp] using (aux_sym_9254.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < aux_sym_5 (aux_sym_4665 row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (aux_iff_lem_2052 hc p).2 hp
      · simp [aux_sym_84, (aux_lem_23902 hc).extend_apply]
      · simpa [aux_sym_84, (aux_lem_23902 hc).extend_apply] using aux_sym_9254.2 _ hp
  · rw [aux_eq_zero_lem_640 hc _ v u hl, aux_sym_3195 v u hl]

variable {A : aux_sym_4547 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → aux_sym_7418}
lemma prod_lem_58 (hc : 8 * c ≤ z) (θ : AuxNs184 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, auxDef_7508 A row c cl v j (st j) (fun i => aux_sym_332 (aux_sym_4665 row c st) (j, i))
      (Sum.elim (x v) (aux_sym_84 cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => auxDef_9767 cl j x (auxDef_9173 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [auxDef_7508, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, aux_sym_84, auxDef_9767, auxDef_9173, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (aux_lem_23902 hc).extend_apply θ 0 ⟨j, i⟩

def optionDef_76 (A : aux_sym_4547 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → aux_sym_7418 :=
  j.elim (fun _ => aux_sym_294 ok) fun j => auxDef_7508 A row c cl v j (st j) fun i => aux_sym_332 (aux_sym_4665 row c st) (j, i)

lemma sum_prod_eq_zero_lem (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : aux_sym_502 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, aux_sym_294 (∀ u, ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u → y v u = 0) *
        ∏ j, optionDef_76 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      aux_sym_294 (auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_step_6258 : ok
  · rw [aux_sym_502, aux_sym_4249.AuxNs385.aux_eq_lem_2840 h_step_6258, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← sum_prod_eq_lem_5]
    refine Fintype.sum_of_injective (aux_sym_84 cl x) (aux_injective_lem_158 hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra aux_sym_8036
      exact hy (aux_lem_18220 hc (fun v => aux_sym_4249.AuxNs385.aux_lem_23864 (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul aux_sym_8036) v (mem_univ v))))
        (aux_sym_4249.AuxNs385.aux_lem_23864 (right_ne_zero_of_mul aux_sym_8036)))
    · simp only [aux_sym_4249.AuxNs385.aux_eq_lem_2840 (aux_lem_26043 θ), aux_sym_4249.AuxNs385.aux_eq_lem_2840 (aux_eq_zero_lem_640 hc θ _),
        mul_one, one_mul, optionDef_76, Fintype.prod_option,
        Option.elim_none, Option.elim_some, aux_sym_4249.AuxNs385.aux_eq_lem_2840 h_step_6258]
      simp only [← prod_lem_58 hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [aux_sym_502, optionDef_76, Fintype.prod_option, aux_sym_4249.AuxNs385.aux_sym_7818 h_step_6258]

lemma of_sum_prod_lem (hA : ∀ s side, 𝓦.aux_sym_6738 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    sumProdDef_4 (U := Bool × Fin z) (52 * c + 4) (aux_sym_502 ψ c cl st ok) (auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl)
      (auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st))) (optionDef_76 A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => sum_prod_eq_zero_lem h hc ok⟩
  · rcases j with _ | j
    · by_cases h_step_6258 : ok
      exacts [𝓦.aux_sym_2745 _ (.inr (aux_sym_4249.AuxNs385.aux_eq_lem_2840 h_step_6258)), 𝓦.aux_sym_2745 _ (.inl (aux_sym_4249.AuxNs385.aux_sym_7818 h_step_6258))]
    · unfold optionDef_76 auxDef_7508
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact AuxNs4427.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.aux_sym_2745 1 (.inr rfl)
  · have h1 : aux_sym_5 (auxDef_2216 (z := z) c (aux_sym_5 (aux_sym_4665 row c st)) v) ≤ 12 * c := by
      rw [sum_eq_lem_362, Fintype.sum_bool]
      refine (add_le_add (aux_lem_21254 fun p h => h.2) (aux_lem_21254 fun p h => h.2)).trans ?_
      have := aux_le_lem_9015 (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, aux_eq_lem_13941, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : aux_sym_5 (fun j => optionDef_76 A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [sum_eq_lem_83, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (sum_lt_lem_5 (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma prod_lt_lem_2 (κ : Fin z → aux_sym_6424) : ∏ j : Fin z, aux_sym_7898 (fun s => ψ s (auxDef_9767 cl j x)) (j < c) (κ j) =
    aux_sym_502 ψ c cl (fun j => aux_sym_293 (κ j)) (∀ j : Fin z, auxDef_501 (j < c) (κ j)) x := by
  simp only [aux_sym_7898, aux_sym_502, prod_mul_distrib, prod_eq_lem_128]

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
