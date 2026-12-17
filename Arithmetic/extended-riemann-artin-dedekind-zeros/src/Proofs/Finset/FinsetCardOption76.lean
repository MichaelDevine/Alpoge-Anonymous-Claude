module

public import Proofs.ZMod.ZmodExpFinsetDefs

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : AuxNs841} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418}
  {c : J → Option (Bool × Fin τ) → F}

def aux_sym_1921.aux_sym_998 (C : aux_sym_1921 π) (α : J × aux_sym_9112 (Bool ⊕ R) → F) (r : J × Bool) (μ : aux_sym_5465 (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    aux_sym_294 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def aux_sym_1921.sumDef_30 (C : aux_sym_1921 π) (A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418)
    (α : J × aux_sym_9112 (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : aux_sym_7418 :=
  ∑ μ, (aux_sym_294 (C.aux_sym_998 α r μ) * if C.aux_sym_8561 r = r then 1 else aux_sym_294 (C.aux_sym_998 α (C.aux_sym_8561 r) μ)) *
    C.aux_sym_283 A X r μ
def aux_sym_4185 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × aux_sym_9112 (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_prod_eq_of_card_lem (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π)
    (α : J × aux_sym_9112 (Bool ⊕ R) → F) (x) :
    ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) =
      aux_sym_294 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.aux_sym_96, C.sumDef_30 A α (aux_sym_180 x v) r := by
  refine (sum_prod_of_card_lem_4 e₁ e₂ e₃ hk h2 h C x fun y => aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.aux_sym_96 → aux_sym_5465 (Bool ⊕ R) w → F,
      (aux_sym_294 (∀ j, C.aux_sym_120 e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : aux_sym_7418) =
        aux_sym_294 (∀ j b, c j none = α (j, .inl b)) * aux_sym_294 (∀ p, C.aux_sym_998 α p (μ (C.rep p))) := fun μ => by
    rw [aux_eq_lem_2442]
    exact aux_eq_lem_4920 (by
      simp only [aux_sym_1921.aux_sym_998, aux_sym_1921.aux_sym_120, Prod.forall, Sum.forall, aux_eq_lem_15459, ne_of_card_lem_2 e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.aux_sym_96 → aux_sym_5465 (Bool ⊕ R) w → F, (aux_sym_294 (∀ p, C.aux_sym_998 α p (μ (C.rep p))) : aux_sym_7418) =
      ∏ r : C.aux_sym_96, (aux_sym_294 (C.aux_sym_998 α r (μ r)) *
        if C.aux_sym_8561 r = r then 1 else aux_sym_294 (C.aux_sym_998 α (C.aux_sym_8561 r) (μ r))) :=
    fun μ => by
      rw [← prod_eq_lem_128, prod_pair C.aux_sym_71]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.aux_eq_lem_10100, C.aux_eq_lem_15356]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, aux_sym_1921.sumDef_30]
  refine congrArg (aux_sym_294 (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sum_prod_eq_lem_34 fun (r : C.aux_sym_96) μ => aux_sym_294 (C.aux_sym_998 α r μ) *
    ((if C.aux_sym_8561 r = r then 1 else aux_sym_294 (C.aux_sym_998 α (C.aux_sym_8561 r) μ)) * C.aux_sym_283 A (aux_sym_180 x v) r μ)

lemma aux_eq_lem_16048 (h : AuxNs5963 c π) (C : aux_sym_1921 π) {r : J × Bool} (n : C.aux_sym_8561 r ≠ r) (b : Bool) :
    c (cond b (C.aux_sym_8561 r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.aux_iff_lem_1839 r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, aux_sym_1921.aux_sym_8561, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × aux_sym_9112 (Bool ⊕ R) → F}
  {r : J × Bool}

lemma aux_lem_8966 (C : aux_sym_1921 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.aux_sym_8561 r) q) = t) :
    AuxNs200 sd 0 fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  refine AuxNs200.aux_decl_367 t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.aux_sym_8561 r) q) = z' (vr (C.aux_sym_8561 r) q) := fun q => H _ (h1 q)
  simp only [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_283, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma card_lem_151 (h_step_18614 : 0 ≤ γ) (C : aux_sym_1921 π) (n : C.aux_sym_8561 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    AuxNs200 sd (aux_sym_4185 c (card L) w γ α r) fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.aux_iff_lem_1839 r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have aux_sym_6589 : ∀ z : Λ → F, C.sumDef_30 A α (fun p q => z (vr p q)) r =
        aux_sym_294 (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_283, aux_sym_1921.aux_sym_998, n, hs, ha, ← aux_eq_lem_2442]
    have aux_sym_6643 : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have aux_sym_3055 : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((AuxNs200.aux_decl_100 fun i => AuxNs200.aux_decl_669 (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [aux_sym_6589, ← prod_eq_lem_128]
    by_cases hc : c r.1 none = 1 <;> simp [aux_sym_4185, aux_sym_6643, aux_sym_3055, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine AuxNs200.aux_sym_256.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [aux_sym_7818 (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma card_lem_90 (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π) (C : aux_sym_1921 π) (n : C.aux_sym_8561 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.aux_sym_8561 r) r) q) = q.1) :
    AuxNs200 sd (aux_sym_4185 c (card L) w γ α r + aux_sym_4185 c (card L) w γ α (C.aux_sym_8561 r))
      fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.aux_iff_lem_1839 r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, aux_sym_1323⟩ := hQ
    have h_step_5902 : ∀ μ : aux_sym_5465 (Bool ⊕ R) w → F,
        (C.aux_sym_998 α r μ ∧ C.aux_sym_998 α (C.aux_sym_8561 r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [aux_sym_1921.aux_sym_998, aux_sym_1921.aux_sym_8561, n', n'', ne_eq, not_false_eq_true, aux_eq_lem_14101, one_mul, q0, aux_sym_1323,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have aux_sym_1515 : ∀ X : J × Bool → Bool × L → F, C.sumDef_30 A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.aux_sym_8561 r) r))) := fun X => by
      simp only [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_283, n, ↓reduceIte, aux_eq_lem_2442, h_step_5902]
      rw [sum_eq_lem_922]
      simp only [Sum.elim_inl, ← mul_sum]
      exact sum_eq_lem_921 _ _
    have c0 : c r.1 none = 1 := aux_eq_lem_16048 hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := aux_eq_lem_16048 hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).aux_sym_9758 (h_step_1143 := sd) (fun q => vr (cond q.1 (C.aux_sym_8561 r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => aux_sym_1515 fun p q => z (vr p q)
    simp [aux_sym_4185, aux_sym_1921.aux_sym_8561, c0, c1, q0, aux_sym_1323, wo, aux_sym_6589]
    ring
  · refine AuxNs200.aux_sym_256.congr fun z => ?_
    simp only [aux_sym_1921.sumDef_30, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [aux_eq_lem_2442, aux_sym_7818, zero_mul]
    rintro ⟨h1, h2⟩
    have aux_sym_6713 : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', aux_sym_1921.aux_sym_8561] using (h2 o).symm
    have aux_sym_10896 : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => aux_sym_6713 (some j)
    exact hQ ⟨fun o => (aux_sym_6713 o).trans (by rw [aux_sym_10896]), fun o => (g1 o).trans (by rw [aux_sym_10896])⟩
end

lemma card_sum_eq_lem_13 (hk : card J ≤ 2 ^ k) (h_step_18614 : 0 ≤ γ) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π)
    (C : aux_sym_1921 π) (α : J × aux_sym_9112 (Bool ⊕ R) → F) (s : Bool) :
    AuxNs200 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, aux_sym_4185 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.aux_sym_96, C.sumDef_30 A α (aux_sym_180 x v) r := by
  obtain ⟨vr, h_step_714⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have aux_sym_4289 : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [h_step_714]
    cases b <;> cases t <;> cases s <;> simp
  have h_step_8510 : ∀ x v, aux_sym_180 x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [aux_sym_180, h_step_714]; split_ifs <;> rfl
  have hb : ∀ r : C.aux_sym_96, AuxNs200 (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then aux_sym_4185 c (card L) w γ α r +
        (if C.aux_sym_8561 r = r then 0 else aux_sym_4185 c (card L) w γ α (C.aux_sym_8561 r)) else 0)
      fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.aux_sym_8561 r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact card_lem_151 h_step_18614 C n fun q => by rw [aux_sym_4289, if_pos ht]
      · rw [if_neg ht]
        exact aux_lem_8966 C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [aux_sym_4289, if_neg ht]) fun q => by rw [n, aux_sym_4289, if_neg ht]
    · have a0 : c r.1.1 none = 1 := aux_eq_lem_16048 hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := aux_eq_lem_16048 hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine card_lem_90 h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [aux_sym_4289, aux_sym_1921.aux_sym_8561, a0, a1]
      · rw [if_neg ht]
        exact aux_lem_8966 C (t := r.1.2) (fun q => by simp [aux_sym_4289, ht, a0])
          fun q => by simp [aux_sym_4289, aux_sym_1921.aux_sym_8561, ht, a1]
  refine ((AuxNs200.aux_sym_39 (fun q : J × L => decide (c q.1 none = 1) && !s) (AuxNs200.aux_decl_100 hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [h_step_8510]
  have hsum : ∑ j, aux_sym_4185 c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then aux_sym_4185 c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.aux_sym_71]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.aux_sym_8561 r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.aux_sym_8561 r = r <;> simp [ht, n, hm]

theorem card_sum_eq_lem_23 (hk : card J ≤ 2 ^ k) (h_step_18614 : 0 ≤ γ) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π)
    (α : J × aux_sym_9112 (Bool ⊕ R) → F) :
    AuxNs200 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  refine AuxNs200.congr ?_ fun x => sum_prod_eq_of_card_lem e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [aux_eq_lem_2840 hl, one_mul]
    have aux_sym_4293 : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have aux_sym_2416 : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [aux_sym_4293, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have aux_sym_9490 : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [aux_sym_4293, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, aux_sym_4185 c (card L) w γ α (j, false) + ∑ j, aux_sym_4185 c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [aux_sym_4293 (c · none), aux_sym_2416, aux_sym_9490, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [aux_sym_4185]; ring
    have := mul_nonneg h_step_18614 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, aux_sym_4185 c (card L) w γ α (j, false) ≤ ∑ j, aux_sym_4185 c (card L) w γ α (j, true)
    · exact (card_sum_eq_lem_13 hk h_step_18614 h hc C α false).mono (by linarith)
    · exact (card_sum_eq_lem_13 hk h_step_18614 h hc C α true).mono (by linarith)
  · simp only [aux_sym_7818 hl, zero_mul]
    exact AuxNs200.aux_sym_256
end
end aux_sym_4249.AuxNs385.AuxNs228
