module

public import Proofs.Finset.FinsetCardSumIff
public import Proofs.Finset.FinsetCardSum46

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
  have k : ∀ (v : Fin 4) (e : Bool), aux_sym_9917 D i s fun u : ι ⊕ aux_sym_5109 (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.fld_673 c v (fun _ => (hz _).aux_sym_9758 _) (fun _ => (hy _).aux_sym_9758 _) (fun _ => (hz _).aux_sym_9758 _) fun _ => .aux_sym_353 _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).aux_sym_39.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma aux_lem_12250 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × aux_sym_5109 x' w → F} (hz : ∀ k, aux_sym_9419 (z · k)) (hy : ∀ k, aux_sym_9419 (y · k)) :
    aux_sym_9917 D i ((2 * x' + 3) * s) fun u => auxDef_5333 S h b (z u) (y u) := by
  cases b
  · refine (S.aux_lem_4620 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (aux_sym_9917.aux_decl_8 (card_eq_lem_35 hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sum_eq_lem_638 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → aux_sym_7418) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma sum_prod_eq_lem_43 (c : Fin (x' + 1)) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ z, ∏ b, optionSumDef_4 S c b z (fun q => y (b, q)) = hat S.P c (auxDef_10398 y) := by
  rw [hat, ← sum_eq_lem_638]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, optionSumDef_4, optionSumDef_4, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [auxDef_10398, cond, Matrix.cons_val]
  ring

lemma sum_prod_eq_lem_32 (h : Bool) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ z, ∏ b, auxDef_5333 S h b z (fun q => y (b, q)) = S.G h (auxDef_10398 y) := by
  simp only [Fintype.prod_bool, auxDef_5333, cond, sum_eq_lem_921]
  rfl

lemma sum_eq_lem_160 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → aux_sym_7418) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma aux_lem_22168 (P : AuxNs6024 x' w) (c : Fin (x' + 1)) : AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (auxDef_10398 y) := by
  refine ((card_sum_lem_15 fun θ => card_sum_lem_15 fun t₀ => card_sum_lem_15 fun t₁ =>
    (aux_lem_27114 (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (aux_lem_27114 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_eq_lem_160 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma aux_lem_8424 (G : (Fin 4 → aux_sym_5109 x' w → F) → aux_sym_7418) : AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1) (2 * (x' * w))
    fun y => G (auxDef_10398 y) :=
  (card_lem_11 (fun q : Bool × aux_sym_5109 x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    aux_lem_27114 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def auxDef_4450 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => aux_sym_252 none (e c)) fun h => aux_sym_252 (some h) e'
lemma aux_eq_lem_12718 (c) : wt (auxDef_4450 e e' (.inl c)) = 2 * c + 1 := by
  simp [auxDef_4450, card_eq_lem_61 none (e c).injective, aux_eq_zero_lem_1395]
lemma aux_injective_lem_60 : (auxDef_4450 e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (aux_eq_lem_12718 e e' c).symm.trans ((congrArg wt k).trans (aux_eq_lem_12718 e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases aux_eq_lem_13642 k
  · cases aux_eq_lem_13642 k
  · cases aux_eq_lem_13642 k; rfl

def auxDef_6192 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × aux_sym_5109 x' w → F) : aux_sym_7418 :=
  aux_sym_294 (auxDef_8048 a θ) * aux_sym_357 (auxDef_4450 e e') a
    (Sum.elim (fun c => optionSumDef_4 S c b (aux_sym_4525 (e c) θ) y) fun h => auxDef_5333 S h b (aux_sym_4525 e' θ) y)

lemma sum_prod_lem_21 (m) (y : Bool × Bool × aux_sym_5109 x' w → F) :
    ∑ θ, ∏ b, auxDef_6192 S e e' b (auxDef_4450 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (auxDef_10398 y)) (S.G · (auxDef_10398 y)) := by
  simp only [auxDef_6192, aux_sym_1877 (aux_injective_lem_60 e e'), prod_mul_distrib, prod_eq_lem_128, forall_const]
  rcases m with c | h
  · exact (sum_eq_lem_608 none (e c).injective fun z => ∏ b, optionSumDef_4 S c b z fun q => y (b, q)).trans (sum_prod_eq_lem_43 ..)
  · exact (sum_eq_lem_608 (some h) e'.injective fun z => ∏ b, auxDef_5333 S h b z fun q => y (b, q)).trans (sum_prod_eq_lem_32 ..)

lemma aux_eq_lem_4937 {b a θ y} (h : auxDef_6192 S e e' b a θ y ≠ 0) : auxDef_8048 a θ ∧ ∃ m, a = auxDef_4450 e e' m :=
  ⟨aux_lem_23864 (left_ne_zero_of_mul h), aux_eq_lem_8407 (right_ne_zero_of_mul h)⟩
lemma eq_of_sum_prod_lem {a} {y : Bool × Bool × aux_sym_5109 x' w → F}
    (h : ∑ θ, ∏ b, auxDef_6192 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = auxDef_4450 e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (aux_eq_lem_4937 S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem aux_lem_30785 (hx : x' ≤ x) (hs : w ≤ s) : auxDef_251 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have aux_sym_10171 : ∀ b, aux_sym_9917 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => auxDef_6192 S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((card_lem_125 (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _).mul (card_lem_147 (s := (2 * x' + 3) * s) (fun _ => .aux_sym_353 _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [of_option_lem_19 S hs c b (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _,
        aux_lem_12250 S hs h b (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (aux_sym_10171 b).1, fun b => (aux_sym_10171 b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := aux_eq_lem_4937 S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(aux_eq_zero_lem_1395 _).trans_le zero_le_one, (aux_eq_lem_12901 ..).le]
  · have := S.aux_sym_9805 (auxDef_10398 y)
    convert this using 1
    · simp [auxDef_10398, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_lem_932 (aux_injective_lem_60 e e') fun a h => eq_of_sum_prod_lem S e e' (right_ne_zero_of_mul h)]
      simp only [sum_prod_lem_21, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [auxDef_4450, Sum.elim_inl, Sum.elim_inr, aux_iff_lem_146, sum_eq_lem_34]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = auxDef_4450 e e' m
    swap
    · exact AuxNs200.aux_sym_256.congr fun y => by_contra fun k => q (eq_of_sum_prod_lem S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((aux_lem_22168 S.P c).mono (le_of_eq ?_)).congr fun y => sum_prod_lem_21 ..
      rw [aux_eq_lem_12718, show aux_sym_6589 (auxDef_4450 e e' (.inl c)) = 0 from aux_eq_zero_lem_1395 _]
      push_cast; ring
    · refine ((aux_lem_8424 (S.G h)).mono ?_).congr fun y => sum_prod_lem_21 ..
      have h1 : aux_sym_6589 (auxDef_4450 e e' (.inr h)) = 1 := aux_eq_lem_12901 ..
      have h2 : wt (auxDef_4450 e e' (.inr h)) = _ := card_eq_lem_61 _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, aux_eq_lem_12901, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end aux_sym_4249.AuxNs385.AuxNs4452
