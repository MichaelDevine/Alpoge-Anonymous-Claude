module
public import Proofs.Finset.FinsetCardOptionIff7
public import Proofs.Finset.FinsetCardSum85

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : AuxNs841} {ι : Type}

def auxDef_10398 (y : Bool × Bool × aux_sym_5109 x' w → F) : Fin 4 → aux_sym_5109 x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def optionSumDef_4 (S : AuxNs4330 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × aux_sym_5109 x' w → F) : aux_sym_7418 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def auxDef_5333 (S : AuxNs4330 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × aux_sym_5109 x' w → F) : aux_sym_7418 :=
  cond b (aux_sym_294 (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : AuxNs4330 D i p x' w s)

lemma of_option_lem_19 [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × aux_sym_5109 x' w → F} (hz : ∀ k, aux_sym_9419 (z · k))
    (hy : ∀ k, aux_sym_9419 (y · k)) : aux_sym_9917 D i ((2 * x' + 3) * s) fun u => optionSumDef_4 S c b (z u) (y u) := by
  have hΦ : aux_sym_9917 D i (s + s) fun x : ι ⊕ aux_sym_5109 (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.fld_673 c _ (fun k => (hz (none, k)).aux_sym_9758 Sum.inl) (fun k => (hy (false, k)).aux_sym_9758 Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).aux_sym_9758 Sum.inl) fun k => aux_sym_9419.aux_sym_353 (Sum.inr k)).mul
      (S.fld_673 c _ (fun k => (hz (none, k)).aux_sym_9758 Sum.inl) (fun k => (hy (true, k)).aux_sym_9758 Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).aux_sym_9758 Sum.inl) fun k => aux_sym_9419.aux_sym_353 (Sum.inr k))
  refine hΦ.aux_sym_39.mono ?_ fun u => rfl
  simp only [aux_sym_5109, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma aux_lem_12250 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × aux_sym_5109 x' w → F} (hz : ∀ k, aux_sym_9419 (z · k)) (hy : ∀ k, aux_sym_9419 (y · k)) :
    aux_sym_9917 D i ((2 * x' + 3) * s) fun u => auxDef_5333 S h b (z u) (y u) := by
  cases b
  · refine (S.aux_lem_4620 h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (aux_sym_9917.aux_decl_8 (card_eq_lem_35 hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma sum_eq_lem_638 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → aux_sym_7418) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma sum_prod_eq_lem_43 (c : Fin (x' + 1)) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ z, ∏ b, optionSumDef_4 S c b z (fun q => y (b, q)) = hat S.P c (auxDef_10398 y) := by
  refine (sum_eq_lem_638 (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [auxDef_10398]
  ring

lemma sum_prod_eq_lem_32 (h : Bool) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ z, ∏ b, auxDef_5333 S h b z (fun q => y (b, q)) = S.G h (auxDef_10398 y) := by
  simp only [auxDef_5333, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [aux_sym_4249.AuxNs385.sum_eq_lem_921]
  rfl

lemma sum_eq_lem_160 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → aux_sym_7418) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma aux_lem_22168 (P : AuxNs6024 x' w) (c : Fin (x' + 1)) : AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (auxDef_10398 y) := by
  have key : ∀ θ t₀ t₁, AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (aux_lem_27114 (fun q : aux_sym_5109 x' w => ((false, false, q) : Bool × Bool × aux_sym_5109 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (aux_lem_27114 (fun q : aux_sym_5109 x' w => ((true, true, q) : Bool × Bool × aux_sym_5109 x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((card_sum_lem_15 fun θ => card_sum_lem_15 fun t₀ => card_sum_lem_15 fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sum_eq_lem_160]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [auxDef_10398, mul_assoc]
    rfl
  · simp [Fintype.card_prod, aux_sym_5109]
    ring

lemma aux_lem_8424 (G : (Fin 4 → aux_sym_5109 x' w → F) → aux_sym_7418) : AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1) (2 * (x' * w))
    fun y => G (auxDef_10398 y) := by
  have h := card_lem_11 (sd := fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1)
    (fun a : Bool × aux_sym_5109 x' w => ((a.1, true, a.2) : Bool × Bool × aux_sym_5109 x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => aux_lem_27114 (fun q : aux_sym_5109 x' w => ((false, false, q) : Bool × Bool × aux_sym_5109 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, aux_sym_5109]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def auxDef_4450 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => aux_sym_252 none (e c)) fun h => aux_sym_252 (some h) e'
lemma aux_eq_lem_12718 (c) : wt (auxDef_4450 e e' (.inl c)) = 2 * c + 1 := by
  simp only [auxDef_4450, Sum.elim_inl]
  rw [card_eq_lem_61 _ (e c).injective, aux_eq_zero_lem_1395]
  simp [Fintype.card_option, Fintype.card_prod]
lemma aux_injective_lem_60 : (auxDef_4450 e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [aux_eq_lem_12718, aux_eq_lem_12718] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [auxDef_4450, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (aux_eq_lem_13642 H) (by simp)
  · simp only [auxDef_4450, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (aux_eq_lem_13642 H) (by simp)
  · simp only [auxDef_4450, Sum.elim_inr] at H
    simpa using aux_eq_lem_13642 H

def auxDef_6192 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × aux_sym_5109 x' w → F) : aux_sym_7418 :=
  aux_sym_294 (auxDef_8048 a θ) * aux_sym_357 (auxDef_4450 e e') a
    (Sum.elim (fun c => optionSumDef_4 S c b (aux_sym_4525 (e c) θ) y) fun h => auxDef_5333 S h b (aux_sym_4525 e' θ) y)

lemma sum_prod_lem_21 (m) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ θ, ∏ b, auxDef_6192 S e e' b (auxDef_4450 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (auxDef_10398 y)) (S.G · (auxDef_10398 y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, auxDef_6192 S e e' b (auxDef_4450 e e' (.inl c)) θ (fun q => y (b, q)) =
        aux_sym_294 (auxDef_8048 (aux_sym_252 none (e c)) θ) * ∏ b, optionSumDef_4 S c b (aux_sym_4525 (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [auxDef_6192, aux_sym_1877 (aux_injective_lem_60 e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [auxDef_4450, Sum.elim_inl]
      by_cases hj : auxDef_8048 (aux_sym_252 none (e c)) θ
      · simp only [aux_eq_lem_2840 hj, one_mul]
      · simp only [aux_sym_7818 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_eq_lem_608 none (e c).injective (fun z => ∏ b, optionSumDef_4 S c b z (fun q => y (b, q))), sum_prod_eq_lem_43]
    rfl
  · have key : ∀ θ, ∏ b, auxDef_6192 S e e' b (auxDef_4450 e e' (.inr h)) θ (fun q => y (b, q)) =
        aux_sym_294 (auxDef_8048 (aux_sym_252 (some h) e') θ) * ∏ b, auxDef_5333 S h b (aux_sym_4525 e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [auxDef_6192, aux_sym_1877 (aux_injective_lem_60 e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [auxDef_4450, Sum.elim_inr]
      by_cases hj : auxDef_8048 (aux_sym_252 (some h) e') θ
      · simp only [aux_eq_lem_2840 hj, one_mul]
      · simp only [aux_sym_7818 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_eq_lem_608 (some h) e'.injective (fun z => ∏ b, auxDef_5333 S h b z (fun q => y (b, q))), sum_prod_eq_lem_32]
    rfl

lemma aux_eq_lem_4937 {b a θ y} (h : auxDef_6192 S e e' b a θ y ≠ 0) : auxDef_8048 a θ ∧ ∃ m, a = auxDef_4450 e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (aux_sym_7818 hj), aux_eq_lem_8407 (right_ne_zero_of_mul h)⟩
lemma eq_of_sum_prod_lem {a} {y : Bool × Bool × aux_sym_5109 x' w → F}
    (h : ∑ θ, ∏ b, auxDef_6192 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = auxDef_4450 e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (aux_eq_lem_4937 S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem aux_lem_30785 (hx : x' ≤ x) (hs : w ≤ s) : auxDef_251 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, aux_sym_9917 D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × aux_sym_5109 x' w → F =>
        auxDef_6192 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((card_lem_125 (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × aux_sym_5109 x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => aux_sym_9419.aux_sym_353 _) fun k => aux_sym_9419.aux_sym_353 _).mul
      (card_lem_147 (aux_sym_1923 := auxDef_4450 e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => optionSumDef_4 S c b (aux_sym_4525 (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => auxDef_5333 S h b (aux_sym_4525 e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => aux_sym_9419.aux_sym_353 _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact of_option_lem_19 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × aux_sym_5109 x' w)
          S hs c b (fun k => aux_sym_9419.aux_sym_353 (.inl (.inr (.inr (e c k.1), k.2)))) fun k => aux_sym_9419.aux_sym_353 (.inr k)
      · exact aux_lem_12250 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × aux_sym_5109 x' w)
          S hs t b (fun k => aux_sym_9419.aux_sym_353 (.inl (.inr (.inr (e' k.1), k.2)))) fun k => aux_sym_9419.aux_sym_353 (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => auxDef_6192 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨aux_sym_5952, m, hm⟩ := aux_eq_lem_4937 S e e' h
    replace hm : a = auxDef_4450 e e' m := hm
    subst hm
    refine ⟨fun j k hj => aux_sym_5952 (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [auxDef_4450, aux_eq_zero_lem_1395]
    · simp [auxDef_4450, aux_eq_lem_12901]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (auxDef_10398 y 0 = auxDef_10398 y 2 ∧ auxDef_10398 y 1 = auxDef_10398 y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.aux_sym_9805 (auxDef_10398 y) using 1
    funext t
    refine (sum_eq_lem_932 (f := fun a => aux_sym_294 (aux_sym_10362 a t) * ∑ θ, ∏ b, auxDef_6192 S e e' b a θ fun q => y (b, q))
      (aux_injective_lem_60 e e') fun a ha => eq_of_sum_prod_lem S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [sum_prod_lem_21]
    rw [Fintype.sum_sum_type]
    simp only [auxDef_4450, Sum.elim_inl, Sum.elim_inr, aux_iff_lem_146]
    exact sum_eq_lem_34 t _ _
  · intro a
    by_cases ha : ∃ m, a = auxDef_4450 e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((aux_lem_22168 S.P c).congr fun y => sum_prod_lem_21 S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [aux_eq_lem_12718]
        simp only [auxDef_4450, Sum.elim_inl, aux_eq_zero_lem_1395]
        push_cast
        ring
      · refine ((aux_lem_8424 (S.G t)).congr fun y => sum_prod_lem_21 S e e' (.inr t) y).mono ?_
        simp only [auxDef_4450, Sum.elim_inr]
        rw [card_eq_lem_61 _ e'.injective, aux_eq_lem_12901]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine AuxNs200.aux_sym_256.congr fun y => ?_
      by_contra aux_sym_8036
      exact ha (eq_of_sum_prod_lem S e e' aux_sym_8036)

end
end aux_sym_4249.AuxNs385.AuxNs4452
