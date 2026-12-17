module

public import Proofs.ZMod.ZmodFinsetCard10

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
variable {J : Type} [Fintype J]

structure aux_sym_1921 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  aux_sym_5829 : ∀ b : J → Fin 3 → ℕ, (∀ y, aux_sym_6093 (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma aux_nonempty_lem_66 (π : Equiv.Perm J) : Nonempty (aux_sym_1921 π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := aux_decl_229 π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace aux_sym_1921
variable {π : Equiv.Perm J} (C : aux_sym_1921 π) {k : ℕ}

def aux_sym_8154 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := aux_sym_7789 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma aux_iff_lem_1801 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma aux_ne_lem_83 {s y} (h : C.aux_sym_8154 s y) : C.σ s y ≠ y :=
  fun e => by simp [aux_sym_8154, e] at h
lemma aux_iff_lem_1471 {s y} (h : C.σ s y ≠ y) : C.aux_sym_8154 s (C.σ s y) ↔ ¬ C.aux_sym_8154 s y := by
  have := (C.aux_iff_lem_1801 s y).not.1 h
  simp only [aux_sym_8154, C.inv]; omega
lemma aux_sym_6095 (s y) : (aux_sym_294 (C.aux_sym_8154 s y) + aux_sym_294 (C.aux_sym_8154 s (C.σ s y)) : F) = aux_sym_294 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, aux_sym_7818 fun r => C.aux_ne_lem_83 r h]
  · rw [aux_eq_lem_2840 (p := C.σ s y ≠ y) h, aux_eq_lem_4920 (C.aux_iff_lem_1471 h)]
    by_cases r : C.aux_sym_8154 s y <;> simp [r]
lemma eq_of_card_lem_5 (hk : card J ≤ 2 ^ k) (y b i) : aux_sym_386 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [aux_sym_386, aux_sym_1921.u]; exact aux_sym_845 ((C.lt _ _).trans_le hk)
lemma aux_sym_7378 (hk : card J ≤ 2 ^ k) (e s y b) :
    aux_sym_3044 e (C.u k y) (some (s, b)) = aux_sym_294 (C.aux_sym_8154 s (cond b y (C.σ s y))) := by
  cases b <;> simp [aux_sym_3044, C.eq_of_card_lem_5 hk, aux_sym_8154, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma iff_of_card_lem_6 (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    aux_sym_7789 k (C.a y i) = aux_sym_7789 k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← aux_sym_845 ((C.lt y i).trans_le hk), e, aux_sym_845 ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma aux_lem_8967 (s y) : auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s y)) =
    Function.extend e₁ (fun q => aux_sym_7789 k (C.a (cond q.1 (if C.aux_sym_8154 s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.aux_sym_8154 s y <;>
    simp only [auxDef_13900, r, aux_eq_lem_14101, aux_eq_zero_lem_1899, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [aux_sym_1921.u, C.pos]
lemma iff_of_card_lem_4 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s y)) = auxDef_13900 e₁ (C.u k z) s (aux_sym_294 (C.aux_sym_8154 s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.aux_iff_lem_1801 s y).not.1 n
  have := C.aux_iff_lem_1471 n
  rw [C.aux_lem_8967 e₁, C.aux_lem_8967 e₁]
  refine (funext_iff.trans (aux_lem_10008 e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.iff_of_card_lem_6 hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.aux_sym_8154 s y <;> by_cases r2 : C.aux_sym_8154 s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end aux_sym_1921

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure AuxNs5963 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma AuxNs5963.aux_sym_47 {c : J → Option (Bool × Fin τ) → F} (h : AuxNs5963 c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def aux_sym_69 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × aux_sym_5465 R w → F) (p : (J × aux_sym_9112 R) × aux_sym_9070 R τ
    w) : F :=
  aux_sym_2944 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (aux_sym_3044 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma aux_eq_lem_3202 (h : AuxNs5963 c π) (C : aux_sym_1921 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    aux_sym_5465 R w → F}
    (h1 : ∀ j, aux_sym_6093 (Fintype.equivFin J j) (aux_sym_386 (u j) true) (aux_sym_386 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : aux_sym_7730 (aux_sym_69 e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [aux_lem_780] at h3; replace h3 := aux_sym_4249.AuxNs385.aux_lem_23864 h3
  have aux_sym_3262 : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((aux_lem_10008 e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [aux_sym_69, aux_sym_2944] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.aux_sym_5829 fun z => aux_sym_386 (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show aux_sym_386 (u (π y)) true = aux_sym_386 (u y) false from
      funext fun i => congrArg aux_sym_8261 (funext fun j => aux_sym_3262 y (i, j))] at this
  have hl : ∀ z b i, aux_sym_386 (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [aux_sym_386, aux_sym_3262, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (aux_sym_4108 (hl z b i)) j

lemma option_eq_lem_10 (h : AuxNs5963 c π) (C : aux_sym_1921 π) :
    auxDef_5885 (fun p : J × Bool => c p.1 none = 1) (fun p => aux_sym_294 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (aux_sym_294 (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.aux_sym_47 _).1 (by rwa [hi])
  refine (aux_iff_lem_1707 (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [aux_sym_1921.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.aux_sym_47 y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.aux_sym_47 y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma iff_of_card_option_lem (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (aux_sym_2124 : J → V) :
    auxDef_5885 (fun y => aux_sym_294 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => aux_sym_294 (C.aux_sym_8154
            s y))
      (fun y => Sum.elim (fun i => (aux_sym_294 (some (s, o) = i) : F)) (auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s
          y)))) aux_sym_2124 ↔
    ∀ y, aux_sym_294 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → aux_sym_2124 y = aux_sym_2124 (C.σ s y) := by
  have n : ∀ y, aux_sym_294 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => aux_sym_4249.AuxNs385.aux_lem_23864 (left_ne_zero_of_mul_eq_one a)
  refine aux_iff_lem_1707 (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show aux_sym_294 (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.aux_sym_8154 s y <;> simp [r, C.aux_iff_lem_1471 (n y a)]
  · rw [← C.iff_of_card_lem_4 e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma eq_of_card_lem_12 (hk : card J ≤ 2 ^ k) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    aux_sym_7730 (aux_sym_69 e₁ e₂ e₃ c (C.u k) m) = aux_sym_294 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (aux_sym_294 (some (s, o) = i) : F)) (auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [aux_sym_69, aux_sym_2944, C.aux_sym_7378 hk]
  have aux_sym_6198 : ∀ y s o, aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      aux_sym_294 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [aux_sym_69, aux_sym_2944, C.aux_sym_7378 hk, C.aux_sym_6095]
  have sr : ∀ y s o, aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      aux_sym_294 (C.aux_sym_8154 s y) := by
    intro y s o; simp [aux_sym_69, aux_sym_2944, C.aux_sym_7378 hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × aux_sym_9112 R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [aux_lem_780]; refine aux_eq_lem_4920 ((aux_iff_lem_790 E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, aux_sym_69, aux_sym_2944] at this ⊢
    first | exact (aux_sym_4249.AuxNs385.aux_sym_9302.1 this.symm).symm | exact (aux_sym_4249.AuxNs385.aux_sym_9302.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, aux_sym_6198, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (aux_lem_10008 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((iff_of_card_option_lem e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, aux_sym_6198, sr, st] at H1
      exact congrFun ((iff_of_card_option_lem e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact option_eq_lem_10 e₂ h C
    simp only [Function.comp_def, E, aux_sym_6198, sr, st]
    refine (iff_of_card_option_lem e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma ne_of_card_lem_2 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (y s o) :
    aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      aux_sym_294 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [aux_sym_69, aux_sym_2944, C.aux_sym_7378 hk, C.aux_sym_6095]
lemma eq_of_card_lem_23 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (y s o) :
    aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = aux_sym_294 (C.aux_sym_8154 s y) := by
  simp [aux_sym_69, aux_sym_2944, C.aux_sym_7378 hk]
lemma aux_eq_lem_15459 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × aux_sym_5465 R w → F) (y b) :
    aux_sym_69 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end aux_sym_4249.AuxNs385.AuxNs228
