module

public import Proofs.Finset.ExpFinsetCardDefs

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AuxNs841}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418} {c : J → Option (Bool × Fin τ) → F}

def aux_sym_1921.aux_sym_998 (C : aux_sym_1921 π) (α : J × aux_sym_9112 (Bool ⊕ R) → F) (r : J × Bool) (μ : aux_sym_5465 (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), aux_sym_294 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def aux_sym_1921.sumDef_30 (C : aux_sym_1921 π) (A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418) (α : J × aux_sym_9112 (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : aux_sym_7418 :=
  ∑ μ, (aux_sym_294 (C.aux_sym_998 α r μ) * if C.aux_sym_8561 r = r then 1 else aux_sym_294 (C.aux_sym_998 α (C.aux_sym_8561 r) μ)) * C.aux_sym_283 A X r μ
def aux_sym_4185 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × aux_sym_9112 (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_prod_eq_of_card_lem (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (α : J × aux_sym_9112 (Bool ⊕ R) → F) (x) :
    ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) =
      aux_sym_294 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.aux_sym_96, C.sumDef_30 A α (aux_sym_180 x v) r := by
  rw [sum_prod_of_card_lem_4 e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [aux_sym_1921.sumDef_30, ← sum_prod_eq_lem_34, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.aux_sym_120 e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.aux_sym_998 α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, aux_sym_1921.aux_sym_120, aux_eq_lem_15459, ne_of_card_lem_2 e₁ e₂ e₃ hk, aux_sym_1921.aux_sym_998]
  rw [aux_eq_lem_4920 split, aux_eq_lem_15625, ← prod_eq_lem_128 fun p => C.aux_sym_998 α p (μ (C.rep p)), prod_pair C.aux_sym_71]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356]; congr)

lemma aux_eq_lem_16048 (h : AuxNs5963 c π) (C : aux_sym_1921 π) {r : J × Bool} (n : C.aux_sym_8561 r ≠ r) (b : Bool) :
    c (cond b (C.aux_sym_8561 r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.aux_iff_lem_1839 r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × aux_sym_9112 (Bool ⊕ R) → F} {r : J × Bool}

lemma aux_lem_8966 (C : aux_sym_1921 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.aux_sym_8561 r) q) = t) :
    AuxNs200 sd 0 fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  refine .aux_decl_367 t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.aux_sym_8561 r) r) q) = z' (vr (cond b (C.aux_sym_8561 r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_283, this, fun q => e _ (h0 q)]

lemma card_lem_151 (h_step_18614 : 0 ≤ γ) (C : aux_sym_1921 π) (n : C.aux_sym_8561 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    AuxNs200 sd (aux_sym_4185 c (card L) w γ α r) fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  have n' := (C.aux_iff_lem_1839 r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact AuxNs200.aux_sym_256.congr fun z => by simp [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_998, n', t]
  refine ((AuxNs200.aux_decl_100 fun i => AuxNs200.aux_decl_669 (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [aux_sym_4185, h0, ← t, wt, u]
  · simp [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_998, aux_sym_1921.aux_sym_283, n, n', ← t, aux_eq_lem_15625, prod_eq_lem_128]

lemma card_lem_90 (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π) (C : aux_sym_1921 π) (n : C.aux_sym_8561 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.aux_sym_8561 r) r) q) = q.1) :
    AuxNs200 sd (aux_sym_4185 c (card L) w γ α r + aux_sym_4185 c (card L) w γ α (C.aux_sym_8561 r))
      fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.aux_iff_lem_1839 r).2 n
  have n1 : C.σ (C.aux_sym_8561 r).2 (C.aux_sym_8561 r).1 ≠ (C.aux_sym_8561 r).1 := mt (C.aux_iff_lem_1839 _).2 (by rw [C.aux_eq_lem_13882]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.aux_sym_8561 r).1, .inr ((C.aux_sym_8561 r).2, o)) = o.elim 1 a
  swap
  · refine AuxNs200.aux_sym_256.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, aux_eq_lem_2442] at e
    obtain ⟨a0, a1⟩ := aux_lem_23864 e
    simp only [aux_sym_1921.aux_sym_998, aux_eq_lem_2840 n0, aux_eq_lem_2840 n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : aux_sym_5465 (Bool ⊕ R) w → F, C.aux_sym_998 α r μ ∧ C.aux_sym_998 α (C.aux_sym_8561 r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [aux_sym_1921.aux_sym_998, aux_eq_lem_2840 n0, aux_eq_lem_2840 n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).aux_sym_9758 (fun q => vr (cond q.1 (C.aux_sym_8561 r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := aux_eq_lem_16048 hc C n false
    have u1 := aux_eq_lem_16048 hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [aux_sym_4185, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, aux_sym_6589]
    push_cast; ring
  · simp only [aux_sym_1921.sumDef_30, aux_sym_1921.aux_sym_283, if_neg n, aux_eq_lem_2442, am, sum_eq_lem_922 (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_eq_lem_921]
end

lemma card_sum_eq_lem_13 (hk : card J ≤ 2 ^ k) (h_step_18614 : 0 ≤ γ) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π) (C : aux_sym_1921 π)
    (α : J × aux_sym_9112 (Bool ⊕ R) → F) (s : Bool) :
    AuxNs200 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, aux_sym_4185 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.aux_sym_96, C.sumDef_30 A α (aux_sym_180 x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then aux_sym_4185 c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have aux_sym_805 : ∀ r : C.aux_sym_96, AuxNs200 sd (cs r + if C.aux_sym_8561 r = r then 0 else cs (C.aux_sym_8561 r))
      fun z => C.sumDef_30 A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have aux_sym_1112 : (C.aux_sym_8561 r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.aux_sym_8561 r = r <;> simp only [cs, aux_sym_1112, e, n, ite_true, ite_false, add_zero]
    · exact card_lem_151 h_step_18614 C n fun q => by simp [side, e]
    · refine card_lem_90 h hc C n fun b q => ?_
      rw [side, aux_eq_lem_16048 hc C n b]; cases b <;> simp [aux_sym_1112, e]
    · exact aux_lem_8966 C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := aux_eq_lem_16048 hc C n false
      have u1 := aux_eq_lem_16048 hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact aux_lem_8966 C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, aux_sym_1112]
  refine ((AuxNs200.aux_sym_39 _ (AuxNs200.aux_decl_100 aux_sym_805)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, aux_sym_4185 c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.aux_sym_71 cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem card_sum_eq_lem_23 (hk : card J ≤ 2 ^ k) (h_step_18614 : 0 ≤ γ) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π)
    (α : J × aux_sym_9112 (Bool ⊕ R) → F) :
    AuxNs200 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact AuxNs200.aux_sym_256.congr fun x => by rw [sum_prod_eq_of_card_lem e₁ e₂ e₃ hk h.mask hc C, aux_sym_7818 q, zero_mul]
  have total : ∑ j, aux_sym_4185 c (card L) w γ α (j, false) + ∑ j, aux_sym_4185 c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [aux_sym_4185, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, aux_sym_4185 c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((card_sum_eq_lem_13 hk h_step_18614 h hc C α s).mono hs).congr fun x => by
    rw [sum_prod_eq_of_card_lem e₁ e₂ e₃ hk h.mask hc C, aux_eq_lem_2840 q, one_mul]

end
end aux_sym_4249.AuxNs385.AuxNs228
