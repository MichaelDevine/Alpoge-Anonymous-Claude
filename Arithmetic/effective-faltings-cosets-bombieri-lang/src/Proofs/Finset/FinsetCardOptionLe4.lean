module

public import Proofs.Finset.FinsetCardSum10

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

lemma aux_le_lem_7941 (row s) : aux_sym_3695 row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [aux_sym_3695]

def aux_sym_4665 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < aux_sym_3695 row (st t.1)
def auxDef_9767 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def aux_sym_502 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → aux_sym_7418) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : aux_sym_7418 :=
  aux_sym_294 ok * ∏ j : Fin z, if j < c then ψ (st j) (auxDef_9767 cl j x) else 1
def auxDef_7508 (A : aux_sym_4547 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : aux_sym_7418 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (aux_le_lem_7941 ..)))))
  else 1
def auxDef_2216 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def auxDef_5542 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (auxDef_9173 row s true) (.inr (false, p)) = w (auxDef_9173 row s false) (.inl (cl (auxDef_9173 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma sum_lt_lem_30 : aux_sym_5 (aux_sym_4665 row c st) = ∑ j : Fin z, if j < c then aux_sym_3695 row (st j) else 0 := by
  rw [sum_eq_lem_362]
  refine sum_congr rfl fun j _ => ?_
  have := aux_le_lem_7941 row (st j)
  split_ifs with h
  · simp [aux_sym_4665, h, aux_eq_lem_13941, Fin.card_filter_val_lt, this]
  · simp [aux_sym_4665, h]
lemma sum_lt_lem_5 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma aux_le_lem_9015 (hc : c ≤ z) : aux_sym_5 (aux_sym_4665 row c st) ≤ 8 * c := by
  rw [sum_lt_lem_30, ← sum_lt_lem_5 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [aux_le_lem_7941 .., le_rfl]
lemma aux_le_lem_9857 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ aux_sym_5 (aux_sym_4665 true c st) + J = 8 * c ∧
    aux_sym_5 (aux_sym_4665 false c st) = 3 * c + 5 * J + 5 * aux_sym_5 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨aux_sym_5 fun j : Fin z => j < c ∧ st j = .inl true,
    (aux_lem_21254 fun _ h => h.1).trans (by simp [aux_eq_lem_13941, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [sum_lt_lem_30]
    simp only [sum_eq_lem_83, ← sum_lt_lem_5 hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [aux_sym_3695, h]

variable (row c st) in
abbrev AuxNs184 := Σ j : {j : Fin z // j < c}, Fin (aux_sym_3695 row (st j))
def aux_sym_2944 (t : AuxNs184 row c st) : Fin z := .ofNat z (aux_sym_332 (aux_sym_4665 row c st) (t.1, t.2.castLE (aux_le_lem_7941 ..)))
lemma aux_lem_18741 (hc : 8 * c ≤ z) (t : AuxNs184 row c st) :
    aux_sym_2944 t = aux_sym_332 (aux_sym_4665 row c st) (t.1, t.2.castLE (aux_le_lem_7941 ..)) ∧ aux_sym_2944 t < aux_sym_5 (aux_sym_4665 row c st) := by
  have h1 : _ < aux_sym_5 _ := aux_lt_lem_1161 (S := aux_sym_4665 row c st) (j := (t.1, t.2.castLE (aux_le_lem_7941 ..))) ⟨t.1.2, t.2.2⟩
  have h2 := aux_le_lem_9015 (row := row) (c := c) (st := st) (by omega)
  simp only [aux_sym_2944, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma aux_lem_23902 (hc : 8 * c ≤ z) : (aux_sym_2944 : AuxNs184 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := aux_sym_2180 (S := aux_sym_4665 row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((aux_lem_18741 hc _).1.symm.trans ((congrArg _ H).trans (aux_lem_18741 hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma aux_iff_lem_2052 (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : AuxNs184 row c st, aux_sym_2944 t = p) ↔ p < aux_sym_5 (aux_sym_4665 row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (aux_lem_18741 hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := aux_eq_lem_9502 h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((aux_lem_18741 hc _).1.trans b)⟩⟩

def aux_sym_84 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : AuxNs184 row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend aux_sym_2944 θ 0 u.2)
      (if u.2 < c * 4 then x (auxDef_9173 row (v = 2) false) (cl (auxDef_9173 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma aux_injective_lem_158 (hc : 8 * c ≤ z) : (aux_sym_84 cl x : (AuxNs184 row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [aux_sym_84, (aux_lem_23902 hc).extend_apply] using congrFun₂ H 0 (true, aux_sym_2944 t)
lemma aux_eq_zero_lem_640 (hc : 8 * c ≤ z) (θ : AuxNs184 row c st → 𝓦.W) (v u) (h : ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u) :
    aux_sym_84 cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (aux_iff_lem_2052 hc p).1 h'⟩]
lemma aux_lem_26043 (θ : AuxNs184 row c st → 𝓦.W) :
    auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (aux_sym_84 cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma aux_lem_18220 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (aux_sym_3195 : ∀ v u, ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u → y v u = 0)
    (aux_sym_9254 : auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : AuxNs184 row c st → 𝓦.W, aux_sym_84 cl x θ = y := by
  refine ⟨fun t => y 0 (true, aux_sym_2944 t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [aux_sym_84]
  by_cases aux_sym_6589 : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right aux_sym_6589, aux_sym_3195 _ _ fun h => aux_sym_6589 h.1]
  rw [ite_eq_left aux_sym_6589]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases aux_sym_6589 with rfl | rfl
      exacts [(aux_sym_9254.1 false p hp).symm, (aux_sym_9254.1 true p hp).symm]
    · exact (aux_sym_3195 _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : AuxNs184 row c st, aux_sym_2944 t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (aux_lem_23902 hc).extend_apply]
      rcases aux_sym_6589 with rfl | rfl
      exacts [rfl, aux_sym_9254.2 _ (aux_lem_18741 hc t).2]
    · rw [aux_sym_3195 v (true, p) fun h => hp ((aux_iff_lem_2052 hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : aux_sym_4547 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → aux_sym_7418}
lemma prod_lem_58 (hc : 8 * c ≤ z) (θ : AuxNs184 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, auxDef_7508 A row c cl v j (st j) (fun i => aux_sym_332 (aux_sym_4665 row c st) (j, i)) (Sum.elim (x v) (aux_sym_84 cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => auxDef_9767 cl j x (auxDef_9173 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (aux_lem_23902 hc).extend_apply θ 0 ⟨j, i⟩
  simp only [auxDef_7508, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def optionDef_76 (A : aux_sym_4547 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → aux_sym_7418 :=
  j.elim (fun _ => aux_sym_294 ok) fun j => auxDef_7508 A row c cl v j (st j) fun i => aux_sym_332 (aux_sym_4665 row c st) (j, i)

lemma sum_prod_eq_zero_lem (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : aux_sym_502 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, aux_sym_294 (∀ u, ¬ auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st)) v u → y v u = 0) *
        ∏ j, optionDef_76 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      aux_sym_294 (auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_step_6258 : ok
  swap; · simp [aux_sym_502, optionDef_76, h_step_6258, Fintype.prod_option]
  have aux_sym_1333 : ∀ f : Fin z → aux_sym_7418, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [aux_sym_502, aux_eq_lem_2840 h_step_6258, one_mul, aux_sym_1333, h, ← sum_prod_eq_lem_5]
  refine Fintype.sum_of_injective (aux_sym_84 cl x) (aux_injective_lem_158 hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra aux_sym_8036
    exact hy (aux_lem_18220 hc (fun v => aux_lem_23864 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul aux_sym_8036) v (mem_univ v)))) (aux_lem_23864 (right_ne_zero_of_mul aux_sym_8036)))
  · simp only [aux_eq_lem_2840 (aux_lem_26043 θ), aux_eq_lem_2840 (aux_eq_zero_lem_640 hc θ _), one_mul, mul_one, Fintype.prod_option, optionDef_76,
      Option.elim, aux_eq_lem_2840 h_step_6258, ← prod_lem_58 hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← aux_sym_1333 fun j => ∏ v, auxDef_7508 A row c cl v j (st j)
      (fun i => aux_sym_332 (aux_sym_4665 row c st) (j, i)) (Sum.elim (x v) (aux_sym_84 cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [auxDef_7508, hj]

lemma of_sum_prod_lem (hA : ∀ s side, 𝓦.aux_sym_6738 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    sumProdDef_4 (U := Bool × Fin z) (52 * c + 4) (aux_sym_502 ψ c cl st ok) (auxDef_5542 row c (aux_sym_5 (aux_sym_4665 row c st)) cl)
      (auxDef_2216 c (aux_sym_5 (aux_sym_4665 row c st))) (optionDef_76 A row c cl st ok) := by
  have hS := aux_le_lem_9015 (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => sum_prod_eq_zero_lem h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.aux_sym_2745 (aux_sym_294 _) (by rw [aux_sym_1225]; split_ifs <;> simp)
    · unfold optionDef_76 auxDef_7508; dsimp only [Option.elim]; split_ifs; exacts [AuxNs4427.comp (hA ..) _, 𝓦.aux_sym_2745 _ (.inr rfl)]
  · refine (aux_lem_21254 fun _ h => h.2).trans ?_
    generalize aux_sym_5 (aux_sym_4665 row c st) = r at *
    rw [sum_eq_lem_362]; simp [aux_eq_lem_13941, Fin.card_filter_val_lt]; omega
  · rw [sum_eq_lem_83, Fintype.sum_option, ← sum_eq_lem_83]
    refine add_le_add (by split_ifs <;> simp) ((aux_lem_21254 (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [aux_eq_lem_13941, Fin.card_filter_val_lt]))

lemma prod_lt_lem_2 (κ : Fin z → aux_sym_6424) : ∏ j : Fin z, aux_sym_7898 (fun s => ψ s (auxDef_9767 cl j x)) (j < c) (κ j) =
    aux_sym_502 ψ c cl (fun j => aux_sym_293 (κ j)) (∀ j : Fin z, auxDef_501 (j < c) (κ j)) x := by
  simp only [aux_sym_7898, aux_sym_502, prod_mul_distrib, prod_eq_lem_128]

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
