module

public import Proofs.ZMod.ZmodFinsetCard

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
  obtain ⟨a, σ, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_decl_229 π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (aux_sym_6438 s y).1, fun s y => (aux_sym_6438 s y).2.1, fun s y => (aux_sym_6438 s y).2.2.1,
    fun s y => (aux_sym_6438 s y).2.2.2, aux_sym_6135⟩

namespace aux_sym_1921
variable {π : Equiv.Perm J} (C : aux_sym_1921 π) {k : ℕ}

def aux_sym_8154 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := aux_sym_7789 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma aux_iff_lem_1801 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma aux_ne_lem_83 {s y} (h : C.aux_sym_8154 s y) : C.σ s y ≠ y := fun e => by simp [aux_sym_8154, e] at h
lemma aux_iff_lem_1471 {s y} (h : C.σ s y ≠ y) : C.aux_sym_8154 s (C.σ s y) ↔ ¬ C.aux_sym_8154 s y := by
  simp only [aux_sym_8154, C.inv, Ne, C.aux_iff_lem_1801] at h ⊢; omega
lemma aux_sym_6095 (s y) : (aux_sym_294 (C.aux_sym_8154 s y) + aux_sym_294 (C.aux_sym_8154 s (C.σ s y)) : F) = aux_sym_294 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.aux_sym_8154 s y := fun t => C.aux_ne_lem_83 t h
    simp [h, this]
  · by_cases t : C.aux_sym_8154 s y <;> simp [C.aux_iff_lem_1471 h, h, t]
lemma eq_of_card_lem_5 (hk : card J ≤ 2 ^ k) (y b i) : aux_sym_386 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  aux_sym_845 ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma aux_sym_7378 (hk : card J ≤ 2 ^ k) (e s y b) :
    aux_sym_3044 e (C.u k y) (some (s, b)) = aux_sym_294 (C.aux_sym_8154 s (cond b y (C.σ s y))) := by
  cases b <;> simp [aux_sym_3044, C.eq_of_card_lem_5 hk, aux_sym_8154, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma iff_of_card_lem_4 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s y)) = auxDef_13900 e₁ (C.u k z) s (aux_sym_294 (C.aux_sym_8154 s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, aux_sym_7789 k (C.a i j) t = aux_sym_7789 k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← aux_injective_lem_145.eq_iff, aux_sym_845 ((C.lt ..).trans_le hk), aux_sym_845 ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.aux_iff_lem_1801 s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.aux_sym_8154 s y <;> by_cases b : C.aux_sym_8154 s z <;>
    simp only [funext_iff, auxDef_13900, aux_sym_9302, a, b, ite_true, ite_false, aux_lem_10008, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold aux_sym_8154 at a b <;> grind

end aux_sym_1921

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure AuxNs5963 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma AuxNs5963.aux_sym_47 {c : J → Option (Bool × Fin τ) → F} (h : AuxNs5963 c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def aux_sym_69 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × aux_sym_5465 R w → F) (p : (J × aux_sym_9112 R) × aux_sym_9070 R τ w) : F :=
  aux_sym_2944 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (aux_sym_3044 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma aux_eq_lem_3202 (h : AuxNs5963 c π) (C : aux_sym_1921 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × aux_sym_5465 R w → F}
    (h1 : ∀ j, aux_sym_6093 (Fintype.equivFin J j) (aux_sym_386 (u j) true) (aux_sym_386 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : aux_sym_7730 (aux_sym_69 e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [aux_lem_780] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := aux_lem_23864 h3 (z, .inl false) t
      rw [funext_iff] at aux_sym_6691 aux_sym_9087
      rcases s with (_ | _) | s
      · exact absurd rfl aux_sym_5404
      · rw [← (h.tag z j t aux_sym_8407).1 fun i => aux_sym_6691 (.inr i)]
        exact ((aux_lem_10008 e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 aux_sym_9087 p).symm
      · simpa [aux_sym_69, aux_sym_2944] using aux_sym_6691 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.aux_sym_5829 fun z => aux_sym_386 (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [aux_sym_386, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (aux_sym_4108 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (aux_sym_4108 (this _ i)) j)

lemma option_eq_lem_10 (h : AuxNs5963 c π) (C : aux_sym_1921 π) :
    auxDef_5885 (fun p : J × Bool => c p.1 none = 1) (fun p => aux_sym_294 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (aux_sym_294 (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (aux_iff_lem_1707 (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [aux_sym_1921.u])
  rintro ⟨y, b⟩ t
  have t' := (h.aux_sym_47 (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.aux_sym_47 y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.aux_sym_47 y).2 t)
  have := h.tag z _ t₁ ((h.aux_sym_47 y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma iff_of_card_option_lem (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (aux_sym_2124 : J → V) :
    auxDef_5885 (fun y => aux_sym_294 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => aux_sym_294 (C.aux_sym_8154 s y))
      (fun y => Sum.elim (fun i => (aux_sym_294 (some (s, o) = i) : F)) (auxDef_13900 e₁ (C.u k y) s (aux_sym_294 (C.aux_sym_8154 s y)))) aux_sym_2124 ↔
    ∀ y, aux_sym_294 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → aux_sym_2124 y = aux_sym_2124 (C.σ s y) := by
  refine aux_iff_lem_1707 (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := aux_lem_23864 (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.iff_of_card_lem_4 e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.aux_sym_8154 s y <;> simp [C.aux_iff_lem_1471 n', a]

lemma eq_of_card_lem_12 (hk : card J ≤ 2 ^ k) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    aux_sym_7730 (aux_sym_69 e₁ e₂ e₃ c (C.u k) m) = aux_sym_294 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [aux_lem_780]
  refine aux_eq_lem_4920 ?_
  rw [aux_iff_lem_790 (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (aux_sym_9302.1 (this.symm.trans (aux_sym_9302.2 rfl))).symm), Option.forall]
  refine (and_iff_right (option_eq_lem_10 e₂ h C)).trans ?_
  simp only [Function.comp_def, aux_sym_69, aux_sym_2944, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.aux_sym_7378 hk, C.aux_sym_6095, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (iff_of_card_option_lem e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (aux_lem_10008 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((iff_of_card_option_lem e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((iff_of_card_option_lem e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma ne_of_card_lem_2 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (y s o) :
    aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      aux_sym_294 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [aux_sym_69, aux_sym_2944, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.aux_sym_7378 hk, C.aux_sym_6095]
lemma eq_of_card_lem_23 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J → Bool × aux_sym_5465 R w → F) (y s o) :
    aux_sym_69 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = aux_sym_294 (C.aux_sym_8154 s y) := by
  simp only [aux_sym_69, aux_sym_2944, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.aux_sym_7378 hk]
lemma aux_eq_lem_15459 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × aux_sym_5465 R w → F) (y b) :
    aux_sym_69 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end aux_sym_4249.AuxNs385.AuxNs228
