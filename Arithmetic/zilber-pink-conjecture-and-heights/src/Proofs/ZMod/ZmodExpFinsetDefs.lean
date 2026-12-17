module
public import Proofs.Finset.FinsetCardOption88
public import Proofs.General.AuxLemmas1412
public import Proofs.Finset.FinsetCardSum73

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

structure AuxStruct6 (D i : ℕ) (p : AuxNs841) (γ : ℝ) (A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418) : Prop where
  mask : auxDef_13779 A
  aux_sym_10761 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → aux_sym_6589 a ≤ 1
  aux_sym_9805 : ∀ y : Bool × Bool × L → F, AuxNs2322 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, aux_sym_294 (aux_sym_10362 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, AuxNs200 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * aux_sym_6589 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def aux_sym_4293 {T : Type} (y : (J × aux_sym_9112 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma aux_iff_lem_385 {a : Bool ⊕ R → F} (h : aux_sym_6589 a ≤ 1) : ∃ t, ∀ t', aux_sym_10362 a t' ↔ t' = t := by
  rcases aux_sym_5877 (a (.inl true)) with h1 | h1 <;> rcases aux_sym_5877 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [aux_sym_10362, Bool.forall_bool, h0, h1, aux_sym_294]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [aux_sym_10362, Bool.forall_bool, h0, h1, aux_sym_294]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [aux_sym_10362, Bool.forall_bool, h0, h1, aux_sym_294]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [aux_sym_6589, wt, e] at h

lemma AuxStruct6.exp (h : AuxStruct6 D i p γ A) : AuxNs408 D i p 1 0
    (fun y : Bool × Bool × L → F => aux_sym_294 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : aux_sym_5465 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (AuxNs408.aux_sym_62 h.aux_sym_9805).congr (fun _ => rfl) fun y k => ?_
  rw [sum_eq_lem_922]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : aux_sym_6589 a ≤ 1
  · obtain ⟨t0, aux_sym_9449⟩ := aux_iff_lem_385 hl
    have e1 : ∀ t, (aux_sym_294 (aux_sym_10362 a t) : aux_sym_7418) = aux_sym_294 (t = t0) := fun t => aux_eq_lem_4920 (aux_sym_9449 t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (aux_sym_9449 t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [aux_sym_294, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, aux_sym_7818 ht]) (by simp)]
    rw [e1, aux_eq_lem_2840 rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (aux_sym_294 (f = k) : aux_sym_7418) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra aux_sym_8036
        exact hl (h.aux_sym_10761 true a θ _ aux_sym_8036))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma aux_lem_6987 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → aux_sym_7418} {f' : X → B → aux_sym_7418} {n : X → B → Bool → ℕ}
    (h : AuxNs408 D i p u m f f' n) (r : X' → X) :
    AuxNs408 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma aux_lem_25130 (h : AuxStruct6 D i p γ A) (C : aux_sym_1921 π) (r : J × Bool) : AuxNs408 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      aux_sym_294 (∀ b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)))
    (fun X μ => C.aux_sym_283 A X r μ) fun _ μ b => if C.aux_sym_8561 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.aux_sym_8561 r = r
  · have hc : AuxNs408 D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        aux_sym_294 (∀ b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)))
        (fun X (_ : Unit) => aux_sym_294 (∀ b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)))
        fun _ _ _ => 0 :=
      AuxNs408.const (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) fun _ => by simpa using aux_le_lem_3759 (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : aux_sym_5465 (Bool ⊕ R) w → F,
        C.aux_sym_283 A X r μ = aux_sym_294 (μ = 0) * aux_sym_294 (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [aux_sym_1921.aux_sym_283, hr, ↓reduceIte, aux_eq_lem_2442]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [aux_sym_7818 hμ]; ring) (by simp)]
    simp
  · refine (aux_lem_6987 h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.aux_sym_8561 r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [aux_sym_1921.aux_sym_283, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma aux_iff_lem_1574 (C : aux_sym_1921 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.aux_sym_96) b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.aux_sym_8561 p) (true, k) := by
  constructor
  · intro H p k
    rcases C.aux_sym_5137 p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.aux_eq_lem_13882] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.aux_eq_lem_13882] using H (C.aux_sym_8561 r) k

lemma eq_of_card_lem_29 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J × Bool → aux_sym_5465 (Bool ⊕ R) w → F) (b) :
    aux_sym_4293 (C.aux_sym_120 e₁ e₂ e₃ c m) b = #{p : J × Bool | C.aux_sym_8154 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold aux_sym_4293
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [aux_sym_1921.aux_sym_120, ne_of_card_lem_2 e₁ e₂ e₃ hk, eq_of_card_lem_23 e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.aux_sym_8154 q.2 q.1 := by
      by_contra hq
      simp [aux_sym_7818 hq] at h2
    refine ⟨hq, ?_⟩
    simpa [aux_eq_lem_2840 (C.aux_ne_lem_83 hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [aux_eq_lem_2840 hq, aux_eq_lem_2840 (C.aux_ne_lem_83 hq), h1]

lemma sum_ne_of_card_lem (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (μ : C.aux_sym_96 → aux_sym_5465 (Bool ⊕ R) w → F) (b) :
    aux_sym_4293 (C.aux_sym_120 e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.aux_sym_96, if C.aux_sym_8561 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.aux_sym_8154 q.2 q.1 → (C.rep q).1 = C.aux_sym_8561 q := fun q hq => by
    simp [aux_sym_1921.rep, hq]
  have aux_sym_8036 : ∀ q : J × Bool, C.aux_sym_8154 q.2 q.1 → C.aux_sym_8561 q ≠ q := fun q hq e =>
    C.aux_ne_lem_83 hq ((C.aux_iff_lem_1839 q).1 e)
  rw [eq_of_card_lem_29 e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.aux_sym_8561 r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.aux_eq_lem_13882]
    exact ⟨fun e => aux_sym_8036 q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.aux_iff_lem_1839 r.1).2 e)
    refine ⟨(C.aux_iff_lem_1471 hs).2 r.2, ?_⟩
    rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.aux_sym_8561 (C.rep q).1 = q
    rw [hrep q hq.1, C.aux_eq_lem_13882]
  · intro r _
    rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356]

theorem card_eq_lem_206 (hk : card J ≤ 2 ^ k) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π) :
    AuxNs408 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => aux_sym_294 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) fun _ y => aux_sym_4293 y := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  have H := (AuxNs408.aux_decl_100 fun r : C.aux_sym_96 => aux_lem_25130 h C r.1).aux_sym_234 (fun _ (_ : J × L → F) => (1 : aux_sym_7418))
    (fun x v => aux_sym_180 x v) (fun _ _ => AuxNs5954.aux_sym_62.aux_sym_2) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.aux_sym_96 => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [sum_eq_lem_637 C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, prod_eq_lem_128, aux_eq_lem_4920 (aux_iff_lem_1574 C (aux_sym_180 x v))]
  · rw [sum_prod_of_card_lem_4 e₁ e₂ e₃ hk h.mask hc C x (fun y => aux_sym_294 (aux_sym_4293 y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (aux_sym_4293 (C.aux_sym_120 e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (sum_ne_of_card_lem e₁ e₂ e₃ hk C μ)]

theorem le_of_card_lem_10 (hk : card J ≤ 2 ^ k) (h : auxDef_13779 A) (hc : AuxNs5963 c π) {x y}
    (n : aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * aux_sym_4293 y b := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  obtain ⟨m, hm, rfl⟩ := eq_of_card_lem_24 e₁ e₂ e₃ hk h hc C n
  rw [eq_of_card_lem_29 e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.aux_sym_8154 q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.aux_sym_8561) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.aux_sym_8561) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aux_sym_1921.aux_sym_120, ne_of_card_lem_2 e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [aux_eq_lem_2840 hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.aux_sym_8154 r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.aux_sym_8561 r, ?_, C.aux_eq_lem_13882 r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.aux_iff_lem_1471 hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem ne_zero_of_card_lem (hk : card J ≤ 2 ^ k) (h : auxDef_13779 A) (hc : AuxNs5963 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  refine ⟨fun j s => aux_sym_294 (C.aux_sym_8154 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := eq_of_card_lem_24 e₁ e₂ e₃ hk h hc C n
  exact eq_of_card_lem_23 e₁ e₂ e₃ hk C _ j s o

end
end aux_sym_4249.AuxNs385.AuxNs228
