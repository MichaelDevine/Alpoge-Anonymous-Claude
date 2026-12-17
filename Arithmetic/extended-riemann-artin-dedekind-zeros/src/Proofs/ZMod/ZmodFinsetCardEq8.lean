module

public import Proofs.Finset.FinsetCardSum36
import Proofs.Finset.FinsetMod32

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
variable [V₀ : Val]
lemma aux_eq_lem_15625 (p q : Prop) : (aux_sym_294 (p ∧ q) : aux_sym_7418) = aux_sym_294 p * aux_sym_294 q := (aux_eq_lem_2442 p q).symm
lemma prod_eq_lem_133 {J : Type} [Fintype J] (p : J → Prop) : (aux_sym_294 (∀ j, p j) : aux_sym_7418) = ∏ j, aux_sym_294 (p j) :=
  (prod_eq_lem_128 p).symm
lemma ZmodFinsetNs5.sum_eq_lem_914 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (aux_sym_294 (p b) : aux_sym_7418) = aux_sym_294 q := by
  simp only [h, ← aux_eq_lem_2442]
  simp [aux_sym_1225]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418}

namespace aux_sym_5976
lemma mono (h : aux_sym_5976 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : aux_sym_5976 s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : aux_sym_5976 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, aux_sym_9419 fun x => g x i) :
    aux_sym_5976 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).aux_sym_60 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [aux_sym_1505.aux_lem_20678]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → aux_sym_7418)
    (hp : ∀ a b c, AuxNs5954 (p a b c) := by h_step_20072) : aux_sym_5976 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma aux_sym_10417 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.AuxNs346 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, aux_sym_9419 (g · k)) : aux_sym_5976 1 fun x => AuxNs385.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [aux_sym_1505.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @aux_sym_5976 V _ s Φ) : @aux_sym_5976 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => aux_sym_1505.aux_lem_477 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : auxDef_9346 s Φ) : aux_sym_5976 s Φ := lift' (Val.aux_lem_8733 _) H
lemma aux_sym_62 {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → Prop) :
    aux_sym_5976 1 fun x => aux_sym_294 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => aux_sym_294 (p a b c)
lemma aux_sym_5300 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 (s j) (Φ j)) :
    aux_sym_5976 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (sum_prod_eq_lem_5 _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ) : aux_sym_5976 (s + s') fun x => Φ x * Ψ x :=
  (aux_sym_5300 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma aux_decl_400 {p q : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (h' : aux_sym_5976 s' fun x => aux_sym_294 (q x)) :
    aux_sym_5976 (s + s') fun x => aux_sym_294 (p x ∧ q x) := (h.mul h').mono le_rfl fun x => aux_eq_lem_2442 _ _
lemma aux_sym_39 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (sum_eq_lem_922 _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    aux_sym_5976 (Fintype.card B + s) fun x => aux_sym_294 (q x) :=
  h.aux_sym_39.mono le_rfl fun x => ZmodFinsetNs5.sum_eq_lem_914 (p := fun b => p (Sum.elim x b)) (f x) (e x)
end aux_sym_5976

private lemma aux_sym_2763 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma aux_lem_9311 (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases aux_sym_2763 a with rfl | rfl <;> rcases aux_sym_2763 b with rfl | rfl <;> rcases aux_sym_2763 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma ZmodFinsetNs5.aux_iff_lem_1013 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, aux_sym_9419 fun x => a x i) →
    (∀ i, aux_sym_9419 fun x => b x i) → aux_sym_9419 ci → aux_sym_9419 co →
    aux_sym_5976 (5 * n + 1) fun x =>
      aux_sym_294 (co x = 1 ↔ aux_sym_8261 (a x) < aux_sym_8261 (b x) ∨ aux_sym_8261 (a x) = aux_sym_8261 (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci aux_sym_8282
    exact aux_sym_5976.mono (aux_sym_5976.aux_sym_62 aux_sym_8282 hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [aux_sym_4844]
  | succ n ih =>
    intro ι a b ci co ha hb hci aux_sym_8282
    have E := aux_sym_9419.aux_sym_353 (ι := ι ⊕ Bool) (.inr false)
    have C := aux_sym_9419.aux_sym_353 (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, aux_sym_8261 v = (v 0).val + 2 * aux_sym_8261 fun i => v i.succ := fun v => by
      simp only [aux_sym_4844, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine aux_sym_5976.mono (aux_sym_5976.elim (aux_sym_5976.aux_decl_400 (aux_sym_5976.aux_decl_400 (aux_sym_5976.aux_decl_400
      (aux_sym_5976.aux_sym_62 E ((ha 0).aux_sym_9758 Sum.inl) ((hb 0).aux_sym_9758 Sum.inl) fun e u v => e = u + v)
      (aux_sym_5976.aux_sym_62 E C (hci.aux_sym_9758 Sum.inl) fun e c d => e = 0 → c = d))
      (aux_sym_5976.aux_sym_62 E C ((hb 0).aux_sym_9758 Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).aux_sym_9758 Sum.inl) (fun i => (hb i.succ).aux_sym_9758 Sum.inl) C
        (aux_sym_8282.aux_sym_9758 Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact aux_lem_9311 ..

private lemma aux_iff_lem_67 (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.aux_sym_294 (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.aux_sym_294 (A' < B')) ↔ t () = Comp.aux_sym_294 (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases aux_sym_2763 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.aux_sym_294, ← key]

lemma aux_sym_5976.aux_lem_453 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, aux_sym_9419 fun x => a x i) (hb : ∀ i, aux_sym_9419 fun x => b x i) (ha' : ∀ i, aux_sym_9419 fun x => a' x i)
    (hb' : ∀ i, aux_sym_9419 fun x => b' x i) : aux_sym_5976 (5 * (n + n') + 3) fun x =>
      aux_sym_294 (aux_sym_8261 (a x) * 2 ^ n' + aux_sym_8261 (a' x) < aux_sym_8261 (b x) * 2 ^ n' + aux_sym_8261 (b' x)) := by
  have u := aux_sym_9419.aux_sym_353 (ι := ι ⊕ Unit) (.inr ())
  exact aux_sym_5976.mono (aux_sym_5976.elim (aux_sym_5976.aux_decl_400 (ZmodFinsetNs5.aux_iff_lem_1013 n' (fun i => (ha' i).aux_sym_9758 Sum.inl)
    (fun i => (hb' i).aux_sym_9758 Sum.inl) (aux_sym_9419.const 0) u)
    (ZmodFinsetNs5.aux_iff_lem_1013 n (fun i => (ha i).aux_sym_9758 Sum.inl) (fun i => (hb i).aux_sym_9758 Sum.inl) u (aux_sym_9419.const 1)))
    (fun x _ => Comp.aux_sym_294 (aux_sym_8261 (a' x) < aux_sym_8261 (b' x))) fun x t =>
      aux_iff_lem_67 t (aux_sym_8261 (a x)) (aux_sym_8261 (b x)) (aux_sym_8261 (a' x)) (aux_sym_8261 (b' x)) _ (aux_lt_lem_699 _) (aux_lt_lem_699 _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma aux_eq_lem_3674 (a : F) : aux_sym_294 (a = 1) = a := Comp.aux_sym_1225 a
lemma card_sum_iff_lem_2 : aux_sym_5976 s Φ ↔ ∃ (A aux_sym_10149 : Type) (_ : Fintype A) (_ : Fintype aux_sym_10149) (arg : aux_sym_10149 → aux_sym_6599 → ι ⊕ A)
    (rel : aux_sym_10149 → aux_sym_1505), card A ≤ s ∧ card aux_sym_10149 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma aux_lem_18852 (h : aux_sym_5976 s Φ) (hs : s ≤ s') : aux_sym_5976 s' Φ := h.mono hs fun _ => rfl
lemma aux_lem_33111 (h : aux_sym_5976 s Φ) (e : ∀ x, Ψ x = Φ x) : aux_sym_5976 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma aux_lem_20789 (h : aux_sym_5976 s Φ) (r : ι → κ) : aux_sym_5976 s fun x => Φ fun i => x (r i) :=
  h.comp fun i => aux_sym_9419.aux_sym_353 (r i)
lemma aux_sym_8141 {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → Prop) :
    aux_sym_5976 1 fun x => aux_sym_294 (p (f x) (g x) (k x)) := aux_sym_5976.aux_sym_62 hf hg hk p
lemma card_prod_lem_3 {J : Type} [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 s (Φ j)) :
    aux_sym_5976 (Fintype.card J * s) fun x => ∏ j, Φ j x := (aux_sym_5976.aux_sym_5300 h).mono (by simp) fun _ => rfl
lemma aux_lem_26413 {p q : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x))
    (h' : aux_sym_5976 s' fun x => aux_sym_294 (q x)) : aux_sym_5976 (s + s') fun x => aux_sym_294 (p x ∧ q x) := h.aux_decl_400 h'
lemma card_lem_107 {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, aux_sym_5976 s fun x => aux_sym_294 (p j x)) : aux_sym_5976 (Fintype.card J * s) fun x => aux_sym_294 (∀ j, p j x) :=
  (card_prod_lem_3 h).mono le_rfl fun x => prod_eq_lem_128 fun j => p j x
lemma card_sum_lem_7 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.aux_sym_39
lemma card_lem_40 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : aux_sym_5976 (Fintype.card B + s) fun x => aux_sym_294 (q x) :=
  h.elim f e

lemma aux_sym_6047.use [Fintype κ] {g : (ι → F) → κ → F} (h : aux_sym_6047 s g) {Φ : (ι ⊕ κ → F) → aux_sym_7418}
    (h' : aux_sym_5976 s' Φ) : aux_sym_5976 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  aux_lem_33111 (card_sum_lem_7 ((aux_sym_5976.lift h).mul h')) fun x => (sum_eq_lem_921 (g x) fun b => Φ (Sum.elim x b)).symm

def aux_sym_332 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def aux_decl_384 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ aux_sym_332 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma aux_lt_lem_1161 (h : S j) : aux_sym_332 S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma aux_sym_2180 (h : S i) (h' : S j) (e : aux_sym_332 S i = aux_sym_332 S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → aux_sym_332 S i < aux_sym_332 S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma aux_eq_lem_9502 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ aux_sym_332 S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => aux_sym_332 S j)
    (fun j hj => Finset.mem_range.2 (aux_lt_lem_1161 (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => aux_sym_2180 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma aux_eq_lem_5703 (h : S j) : aux_decl_384 S v (aux_sym_332 S j) = v j := by
  have hx : ∃ i, S i ∧ aux_sym_332 S i = aux_sym_332 S j := ⟨j, h, rfl⟩
  rw [aux_decl_384, dif_pos hx, aux_sym_2180 hx.choose_spec.1 h hx.choose_spec.2]
lemma aux_eq_zero_lem_2060 {n : ℕ} (h : #{j | S j} ≤ n) : aux_decl_384 S v n = 0 := by
  rw [aux_decl_384, dif_neg]
  rintro ⟨j, hj, e⟩
  have := aux_lt_lem_1161 hj
  omega
end

end
end aux_sym_4249.AuxNs385
