import Mathlib
set_option autoImplicit false

namespace AuxNs1903.AuxNs988
open Filter

def aux_sym_8606 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∃ (b : ℕ → ℕ) (p : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel p ∧
  ∀ e t u, (∀ a < b e, t a ↔ u / 2 ^ a % 2 = 1) → (P e t ↔ p e u)

variable {P Q : ℕ → (ℕ → Prop) → Prop} {f : ℕ → ℕ}

theorem aux_sym_4335 : Primrec fun a : ℕ => 2 ^ a := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id

theorem aux_sym_8606.aux_decl_256 (hf : Primrec f) : aux_sym_8606 fun e t => t (f e) :=
  ⟨fun e => f e + 1, fun e u => u / 2 ^ f e % 2 = 1, Primrec.succ.comp hf, Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp .snd (aux_sym_4335.comp (hf.comp .fst))) (.const 2)) (.const 1), fun _ _ _ h => h _ (Nat.lt_succ_self _)⟩

theorem aux_sym_8606.aux_decl_246 : aux_sym_8606 P → aux_sym_8606 fun e t => ¬ P e t
  | ⟨b, p, hb, hp, h⟩ => ⟨b, fun e u => ¬ p e u, hb, PrimrecPred.not hp, fun e t u k => not_congr (h e t u k)⟩

theorem aux_sym_8606.aux_decl_400 : aux_sym_8606 P → aux_sym_8606 Q → aux_sym_8606 fun e t => P e t ∧ Q e t
  | ⟨b, p, hb, hp, h⟩, ⟨b', p', hb', hp', h'⟩ => ⟨fun e => b e + b' e, fun e u => p e u ∧ p' e u, Primrec.nat_add.comp hb hb',
    PrimrecPred.and hp hp', fun e t u k => and_congr (h e t u fun a l => k a (Nat.lt_add_right _ l))
      (h' e t u fun a l => k a (Nat.lt_add_left _ l))⟩

theorem aux_sym_8606.comp (hf : Primrec f) : aux_sym_8606 P → aux_sym_8606 fun e t => P (f e) t
  | ⟨b, p, hb, hp, h⟩ => ⟨fun e => b (f e), fun e u => p (f e) u, hb.comp hf, hp.comp (hf.comp .fst) .snd, fun e => h (f e)⟩

theorem aux_sym_8606.congr (h : aux_sym_8606 P) (e : ∀ e t, P e t ↔ Q e t) : aux_sym_8606 Q :=
  (funext fun a => funext fun t => propext (e a t) : P = Q) ▸ h

theorem aux_sym_8606.aux_lem_508 (h : aux_sym_8606 P) (h' : aux_sym_8606 Q) : aux_sym_8606 fun e t => P e t → Q e t :=
  (h.aux_decl_400 h'.aux_decl_246).aux_decl_246.congr fun _ _ => by tauto

theorem aux_sym_8606.iff (h : aux_sym_8606 P) (h' : aux_sym_8606 Q) : aux_sym_8606 fun e t => P e t ↔ Q e t :=
  ((h.aux_lem_508 h').aux_decl_400 (h'.aux_lem_508 h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem aux_sym_8606.true : aux_sym_8606 fun _ _ => True := ((aux_sym_8606.aux_decl_256 .id).aux_lem_508 (aux_sym_8606.aux_decl_256 .id)).congr fun _ _ => by simp

theorem aux_sym_8606.aux_decl_239 (h : aux_sym_8606 P) (H : ∀ k t, ∃ e, ¬ P (Nat.pair k e) t) :
    ∃ G : ℕ → ℕ, Computable G ∧ ∀ k t, ∃ e ≤ G k, ¬ P (Nat.pair k e) t := by
  classical
  obtain ⟨b, p, hb, hp, h⟩ := h
  let R : ℕ → ℕ → Prop := fun k n => ∀ u < 2 ^ n, ∃ e < n, b (Nat.pair k e) ≤ n ∧ ¬ p (Nat.pair k e) u
  have h1 : PrimrecRel fun (e : ℕ) (y : ℕ × ℕ × ℕ) => b (Nat.pair y.2.1 e) ≤ y.2.2 ∧ ¬ p (Nat.pair y.2.1 e) y.1 :=
    have a : Primrec fun x : ℕ × ℕ × ℕ × ℕ => Nat.pair x.2.2.1 x.1 :=
      Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst
    PrimrecPred.and (Primrec.nat_le.comp (hb.comp a) (Primrec.snd.comp (Primrec.snd.comp .snd)))
      (PrimrecPred.not (hp.comp a (Primrec.fst.comp .snd)))
  have h2 : PrimrecRel fun (u : ℕ) (y : ℕ × ℕ) => ∃ e < y.2, b (Nat.pair y.1 e) ≤ y.2 ∧ ¬ p (Nat.pair y.1 e) u :=
    (h1.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .snd)) .id).of_eq fun _ => by simp
  have h3 : PrimrecPred fun y : ℕ × ℕ => R y.1 y.2 := 
    (h2.forall_mem_list.comp (Primrec.list_range.comp (aux_sym_4335.comp .snd)) .id).of_eq fun _ => by simp [R]
  have ex : ∀ k, ∃ n, R k n := fun k => by
    by_contra aux_sym_8036
    simp only [R, not_exists, not_forall, not_and, not_not] at aux_sym_8036
    choose u _ hu using aux_sym_8036
    obtain ⟨e, he⟩ := H k fun a => ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
    have e1 : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ Set.Iio (b (Nat.pair k e)),
        ((∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1) ↔ u n / 2 ^ a % 2 = 1) :=
      (eventually_all_finite (Set.finite_Iio _)).2 fun a _ => by
        by_cases c : ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
        · exact c.mono fun n h => iff_of_true c h
        · exact (Ultrafilter.eventually_not.2 c).mono fun n h => iff_of_false c h
    obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ := (e1.and (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop e).and (eventually_ge_atTop (b (Nat.pair k e)))))).exists
    exact he ((h _ _ _ n1).2 (hu n e aux_sym_6544 aux_sym_1186))
  refine ⟨fun k => Nat.find (ex k), Computable.find h3.computablePred ex, fun k t => ?_⟩
  obtain ⟨e, e1, e2, aux_sym_7858⟩ := Nat.find_spec (ex k) (Nat.ofBits fun a : Fin (Nat.find (ex k)) => decide (t a))
    (Nat.ofBits_lt_two_pow _)
  refine ⟨e, e1.le, fun c => aux_sym_7858 ((h _ _ _ fun a l => ?_).1 c)⟩
  have := Nat.testBit_ofBits_lt (fun a : Fin (Nat.find (ex k)) => decide (t a)) a (l.trans_le e2)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
  exact this.symm

def aux_decl_87 (e i : ℕ) : ℕ := ((fun e : ℕ => e.unpair.2)^[i] e).unpair.1
theorem aux_eq_lem_5724 (e i : ℕ) : aux_decl_87 e (i + 1) = aux_decl_87 e.unpair.2 i := rfl
@[simp] theorem aux_eq_lem_659 (x e : ℕ) : aux_decl_87 (Nat.pair x e) 0 = x := by simp [aux_decl_87]
@[simp] theorem aux_eq_lem_16335 (x e i : ℕ) : aux_decl_87 (Nat.pair x e) (i + 1) = aux_decl_87 e i := by rw [aux_eq_lem_5724, Nat.unpair_pair]
theorem aux_le_lem_5369 (e i : ℕ) : aux_decl_87 e i ≤ e := by
  induction i generalizing e with
  | zero => exact Nat.unpair_left_le e
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le e)
theorem computable_lem_728 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp .unpair
theorem computable_lem_841 (i : ℕ) : Primrec fun e => aux_decl_87 e i := by
  induction i with
  | zero => exact Primrec.fst.comp .unpair
  | succ i ih => exact ih.comp computable_lem_728

variable {U : Type}
abbrev aux_sym_9860 (U : Type) : Type := ((ℕ → U) → U) × (U → U → Prop)
def val (D : ℕ → aux_sym_9860 U) (B : U) : ℕ → U
  | 0 => B
  | n + 1 => (D n.unpair.1).1 fun i => val D B (aux_decl_87 n.unpair.2 i)
decreasing_by exact Nat.lt_succ_of_le ((aux_le_lem_5369 _ _).trans (Nat.unpair_right_le _))
def aux_decl_176 (c e : ℕ) : ℕ := Nat.pair c e + 1
def aux_sym_4839 (c x y : ℕ) : ℕ := Nat.pair c (Nat.pair x y)
def aux_decl_513 (D : ℕ → aux_sym_9860 U) (B : U) (a : ℕ) : Prop := (D a.unpair.1).2 (val D B a.unpair.2.unpair.1) (val D B a.unpair.2.unpair.2)
theorem aux_sym_290 (D : ℕ → aux_sym_9860 U) (B : U) : val D B 0 = B := by rw [val]
theorem aux_eq_lem_10899 {D : ℕ → aux_sym_9860 U} {c : ℕ} {y : aux_sym_9860 U} (h : D c = y) (B : U) (e : ℕ) :
    val D B (aux_decl_176 c e) = y.1 fun i => val D B (aux_decl_87 e i) := by rw [aux_decl_176, val, Nat.unpair_pair, h]
theorem aux_iff_lem_99 {D : ℕ → aux_sym_9860 U} {c : ℕ} {y : aux_sym_9860 U} (h : D c = y) (B : U) (x x' : ℕ) :
    aux_decl_513 D B (aux_sym_4839 c x x') ↔ y.2 (val D B x) (val D B x') := by simp only [aux_decl_513, aux_sym_4839, Nat.unpair_pair, h]
theorem computable_lem_729 (c : ℕ) (hf : Primrec f) : Primrec fun e => aux_decl_176 c (f e) := Primrec.succ.comp (Primrec₂.natPair.comp (.const c) hf)
theorem computable_lem_732 {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun e => Nat.pair (f e) (Nat.pair (g e) 0) :=
  Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (.const 0))
theorem aux_sym_8606.aux_sym_4839 (c : ℕ) {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : aux_sym_8606 fun e t => t (aux_sym_4839 c (f e) (g e)) :=
  .aux_decl_256 (Primrec₂.natPair.comp (.const c) (Primrec₂.natPair.comp hf hg))

def AuxNs149 (C : (aux_sym_9860 U → ℕ) → (ℕ → Prop) → Prop) (C₀ : (aux_sym_9860 U → ℕ) → (ℕ → aux_sym_9860 U) → U → Prop) : Prop :=
  ∃ S : Set (aux_sym_9860 U), S.Finite ∧ ∀ c, ∃ P, aux_sym_8606 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ D B, (∀ y ∈ S, D (c y) = y) → (∀ e, P e (aux_decl_513 D B)) ∧ C₀ c D B
variable {C C' : (aux_sym_9860 U → ℕ) → (ℕ → Prop) → Prop} {C₀ C₀' : (aux_sym_9860 U → ℕ) → (ℕ → aux_sym_9860 U) → U → Prop}
theorem AuxNs149.mono (h : AuxNs149 C C₀) (i : ∀ c t, C c t → C' c t) (i₀ : ∀ c D B, C₀ c D B → C₀' c D B) : AuxNs149 C' C₀' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).imp fun _ h => ⟨h.1, fun t k => i c t (h.2.1 t k), fun D B k =>
    ⟨(h.2.2 D B k).1, i₀ c D B (h.2.2 D B k).2⟩⟩⟩
theorem AuxNs149.aux_decl_400 : AuxNs149 C C₀ → AuxNs149 C' C₀' → AuxNs149 (fun c t => C c t ∧ C' c t) fun c D B => C₀ c D B ∧ C₀' c D B
  | ⟨S, f, h⟩, ⟨S', f', h'⟩ => ⟨S ∪ S', f.union f', fun c =>
    let ⟨_, a, b, d⟩ := h c
    let ⟨_, a', b', d'⟩ := h' c
    ⟨_, a.aux_decl_400 a', fun t k => ⟨b t fun e => (k e).1, b' t fun e => (k e).2⟩, fun D B k =>
      have r := d D B fun y m => k y (.inl m)
      have r' := d' D B fun y m => k y (.inr m)
      ⟨fun e => ⟨r.1 e, r'.1 e⟩, r.2, r'.2⟩⟩⟩
theorem AuxNs149.sym (y : aux_sym_9860 U) : AuxNs149 (fun _ _ => True) fun c D _ => D (c y) = y :=
  ⟨{y}, Set.finite_singleton y, fun _ => ⟨_, .true, fun _ _ => trivial, fun _ _ k => ⟨fun _ => trivial, k y rfl⟩⟩⟩
theorem AuxNs149.triv (h : ∀ c t, C c t) (h₀ : ∀ c D B, C₀ c D B) : AuxNs149 C C₀ :=
  ⟨∅, Set.finite_empty, fun c => ⟨_, .true, fun t _ => h c t, fun D B _ => ⟨fun _ => trivial, h₀ c D B⟩⟩⟩
theorem AuxNs149.aux_sym_3354 (h : AuxNs149 C C₀) {A : (aux_sym_9860 U → ℕ) → ℕ → (ℕ → Prop) → Prop} (g : ∀ c, aux_sym_8606 (A c))
    (s : ∀ c D B, C₀ c D B → ∀ e, A c e (aux_decl_513 D B)) : AuxNs149 (fun c t => C c t ∧ ∀ e, A c e t) C₀ :=
  h.imp fun _ h => ⟨h.1, fun c =>
    let ⟨_, a, b, d⟩ := h.2 c
    ⟨_, a.aux_decl_400 (g c), fun t k => ⟨b t fun e => (k e).1, fun e => (k e).2⟩, fun D B k =>
      ⟨fun e => ⟨(d D B k).1 e, s c D B (d D B k).2 e⟩, (d D B k).2⟩⟩⟩
theorem AuxNs149.aux_sym_249 [Nonempty U] (h : AuxNs149 C C₀) : ∃ c D P, aux_sym_8606 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ B, (∀ e, P e (aux_decl_513 D B)) ∧ C₀ c D B := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨D, hD⟩ := Set.countable_iff_exists_subset_range.1 f.countable
  obtain ⟨P, a, b, d⟩ := h (Function.invFun D)
  exact ⟨_, D, P, a, b, fun B => d D B fun y m => Function.invFun_eq (hD m)⟩

theorem aux_eq_lem_2183 {β : Type} {r : ℕ → ℕ → Prop} (h : ℕ → β) (H : ∀ x y, r x y → h x = h y) (x : ℕ) :
    h (Quot.mk r x).out = h x := congrArg (Quot.lift h H) (Quot.out_eq (Quot.mk r x))
theorem aux_lem_17813 {A : ℕ → ℕ → ℕ → Prop} (h : ∀ e, A (aux_decl_87 e 0) (aux_decl_87 e 1) (aux_decl_87 e 2)) (x y z : ℕ) : A x y z := by
  simpa using h (Nat.pair x (Nat.pair y (Nat.pair z 0)))
end AuxNs1903.AuxNs988
