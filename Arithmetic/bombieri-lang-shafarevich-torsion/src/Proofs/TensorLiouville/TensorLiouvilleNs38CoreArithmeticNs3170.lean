import Mathlib
set_option autoImplicit false

namespace CoreArithmeticNs1040.TensorLiouvilleNs38
open Filter

def CoreArithmeticNs3170 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∃ (b : ℕ → ℕ) (p : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel p ∧
  ∀ e t u, (∀ a < b e, t a ↔ u / 2 ^ a % 2 = 1) → (P e t ↔ p e u)

variable {P Q : ℕ → (ℕ → Prop) → Prop} {f : ℕ → ℕ}

theorem tensor_liouville_eq_lem_354 : Primrec fun a : ℕ => 2 ^ a := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id

theorem CoreArithmeticNs3170.coreArithmeticDef_56 (hf : Primrec f) : CoreArithmeticNs3170 fun e t => t (f e) :=
  ⟨fun e => f e + 1, fun e u => u / 2 ^ f e % 2 = 1, Primrec.succ.comp hf, Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp .snd (tensor_liouville_eq_lem_354.comp (hf.comp .fst))) (.const 2)) (.const 1), fun _ _ _ h => h _ (Nat.lt_succ_self _)⟩

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_174 : CoreArithmeticNs3170 P → CoreArithmeticNs3170 fun e t => ¬ P e t
  | ⟨b, p, hb, hp, h⟩ => ⟨b, fun e u => ¬ p e u, hb, PrimrecPred.not hp, fun e t u k => not_congr (h e t u k)⟩

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_264 : CoreArithmeticNs3170 P → CoreArithmeticNs3170 Q → CoreArithmeticNs3170 fun e t => P e t ∧ Q e t
  | ⟨b, p, hb, hp, h⟩, ⟨b', p', hb', hp', h'⟩ => ⟨fun e => b e + b' e, fun e u => p e u ∧ p' e u, Primrec.nat_add.comp hb hb',
    PrimrecPred.and hp hp', fun e t u k => and_congr (h e t u fun a l => k a (Nat.lt_add_right _ l))
      (h' e t u fun a l => k a (Nat.lt_add_left _ l))⟩

theorem CoreArithmeticNs3170.comp (hf : Primrec f) : CoreArithmeticNs3170 P → CoreArithmeticNs3170 fun e t => P (f e) t
  | ⟨b, p, hb, hp, h⟩ => ⟨fun e => b (f e), fun e u => p (f e) u, hb.comp hf, hp.comp (hf.comp .fst) .snd, fun e => h (f e)⟩

theorem CoreArithmeticNs3170.congr (h : CoreArithmeticNs3170 P) (e : ∀ e t, P e t ↔ Q e t) : CoreArithmeticNs3170 Q :=
  (funext fun a => funext fun t => propext (e a t) : P = Q) ▸ h

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_240 (h : CoreArithmeticNs3170 P) (h' : CoreArithmeticNs3170 Q) : CoreArithmeticNs3170 fun e t => P e t → Q e t :=
  (h.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ => by tauto

theorem CoreArithmeticNs3170.iff (h : CoreArithmeticNs3170 P) (h' : CoreArithmeticNs3170 Q) : CoreArithmeticNs3170 fun e t => P e t ↔ Q e t :=
  ((h.core_arithmetic_eq_lem_240 h').core_arithmetic_eq_lem_264 (h'.core_arithmetic_eq_lem_240 h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem CoreArithmeticNs3170.true : CoreArithmeticNs3170 fun _ _ => True := ((CoreArithmeticNs3170.coreArithmeticDef_56 .id).core_arithmetic_eq_lem_240 (CoreArithmeticNs3170.coreArithmeticDef_56 .id)).congr fun _ _ => by simp

theorem CoreArithmeticNs3170.coreArithmeticDef_52 (h : CoreArithmeticNs3170 P) (H : ∀ k t, ∃ e, ¬ P (Nat.pair k e) t) :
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
    (h2.forall_mem_list.comp (Primrec.list_range.comp (tensor_liouville_eq_lem_354.comp .snd)) .id).of_eq fun _ => by simp [R]
  have ex : ∀ k, ∃ n, R k n := fun k => by
    by_contra coeff_ne_zero_of_val_lem
    simp only [R, not_exists, not_forall, not_and, not_not] at coeff_ne_zero_of_val_lem
    choose u _ hu using coeff_ne_zero_of_val_lem
    obtain ⟨e, he⟩ := H k fun a => ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
    have e1 : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ Set.Iio (b (Nat.pair k e)),
        ((∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1) ↔ u n / 2 ^ a % 2 = 1) :=
      (eventually_all_finite (Set.finite_Iio _)).2 fun a _ => by
        by_cases c : ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
        · exact c.mono fun n h => iff_of_true c h
        · exact (Ultrafilter.eventually_not.2 c).mono fun n h => iff_of_false c h
    obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (e1.and (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop e).and (eventually_ge_atTop (b (Nat.pair k e)))))).exists
    exact he ((h _ _ _ n1).2 (hu n e polynomial_rings_not_lem_24 convexMeasureDef_106))
  refine ⟨fun k => Nat.find (ex k), Computable.find h3.computablePred ex, fun k t => ?_⟩
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := Nat.find_spec (ex k) (Nat.ofBits fun a : Fin (Nat.find (ex k)) => decide (t a))
    (Nat.ofBits_lt_two_pow _)
  refine ⟨e, e1.le, fun c => matrix_linear_eq_lem_9940 ((h _ _ _ fun a l => ?_).1 c)⟩
  have := Nat.testBit_ofBits_lt (fun a : Fin (Nat.find (ex k)) => decide (t a)) a (l.trans_le e2)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
  exact this.symm

def core_arithmetic_eq_lem_62 (e i : ℕ) : ℕ := ((fun e : ℕ => e.unpair.2)^[i] e).unpair.1
theorem tensor_liouville_eq_lem_314 (e i : ℕ) : core_arithmetic_eq_lem_62 e (i + 1) = core_arithmetic_eq_lem_62 e.unpair.2 i := rfl
@[simp] theorem tensor_liouville_eq_lem_48 (x e : ℕ) : core_arithmetic_eq_lem_62 (Nat.pair x e) 0 = x := by simp [core_arithmetic_eq_lem_62]
@[simp] theorem tensor_liouville_le_lem_274 (x e i : ℕ) : core_arithmetic_eq_lem_62 (Nat.pair x e) (i + 1) = core_arithmetic_eq_lem_62 e i := by rw [tensor_liouville_eq_lem_314, Nat.unpair_pair]
theorem abs_le_lem_1218 (e i : ℕ) : core_arithmetic_eq_lem_62 e i ≤ e := by
  induction i generalizing e with
  | zero => exact Nat.unpair_left_le e
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le e)
theorem tensor_liouville_eq_lem_802 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp .unpair
theorem abs_eq_lem_1504 (i : ℕ) : Primrec fun e => core_arithmetic_eq_lem_62 e i := by
  induction i with
  | zero => exact Primrec.fst.comp .unpair
  | succ i ih => exact ih.comp tensor_liouville_eq_lem_802

variable {U : Type}
abbrev PolynomialRingsNs2078 (U : Type) : Type := ((ℕ → U) → U) × (U → U → Prop)
def val (D : ℕ → PolynomialRingsNs2078 U) (B : U) : ℕ → U
  | 0 => B
  | n + 1 => (D n.unpair.1).1 fun i => val D B (core_arithmetic_eq_lem_62 n.unpair.2 i)
decreasing_by exact Nat.lt_succ_of_le ((abs_le_lem_1218 _ _).trans (Nat.unpair_right_le _))
def polynomial_rings_eq_lem_48 (c e : ℕ) : ℕ := Nat.pair c e + 1
def tensorLiouvilleDef_108 (c x y : ℕ) : ℕ := Nat.pair c (Nat.pair x y)
def core_arithmetic_eq_of_matrix_lem_106 (D : ℕ → PolynomialRingsNs2078 U) (B : U) (a : ℕ) : Prop := (D a.unpair.1).2 (val D B a.unpair.2.unpair.1) (val D B a.unpair.2.unpair.2)
theorem artin_galois_eq_zero_lem_6 (D : ℕ → PolynomialRingsNs2078 U) (B : U) : val D B 0 = B := by rw [val]
theorem tensor_liouville_eq_lem_638 {D : ℕ → PolynomialRingsNs2078 U} {c : ℕ} {y : PolynomialRingsNs2078 U} (h : D c = y) (B : U) (e : ℕ) :
    val D B (polynomial_rings_eq_lem_48 c e) = y.1 fun i => val D B (core_arithmetic_eq_lem_62 e i) := by rw [polynomial_rings_eq_lem_48, val, Nat.unpair_pair, h]
theorem tensor_liouville_iff_lem_4 {D : ℕ → PolynomialRingsNs2078 U} {c : ℕ} {y : PolynomialRingsNs2078 U} (h : D c = y) (B : U) (x x' : ℕ) :
    core_arithmetic_eq_of_matrix_lem_106 D B (tensorLiouvilleDef_108 c x x') ↔ y.2 (val D B x) (val D B x') := by simp only [core_arithmetic_eq_of_matrix_lem_106, tensorLiouvilleDef_108, Nat.unpair_pair, h]
theorem tensor_liouville_eq_lem_804 (c : ℕ) (hf : Primrec f) : Primrec fun e => polynomial_rings_eq_lem_48 c (f e) := Primrec.succ.comp (Primrec₂.natPair.comp (.const c) hf)
theorem tensor_liouville_eq_lem_806 {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun e => Nat.pair (f e) (Nat.pair (g e) 0) :=
  Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (.const 0))
theorem CoreArithmeticNs3170.tensorLiouvilleDef_108 (c : ℕ) {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : CoreArithmeticNs3170 fun e t => t (tensorLiouvilleDef_108 c (f e) (g e)) :=
  .coreArithmeticDef_56 (Primrec₂.natPair.comp (.const c) (Primrec₂.natPair.comp hf hg))

def ConvexMeasureSitesNs2 (C : (PolynomialRingsNs2078 U → ℕ) → (ℕ → Prop) → Prop) (C₀ : (PolynomialRingsNs2078 U → ℕ) → (ℕ → PolynomialRingsNs2078 U) → U → Prop) : Prop :=
  ∃ S : Set (PolynomialRingsNs2078 U), S.Finite ∧ ∀ c, ∃ P, CoreArithmeticNs3170 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ D B, (∀ y ∈ S, D (c y) = y) → (∀ e, P e (core_arithmetic_eq_of_matrix_lem_106 D B)) ∧ C₀ c D B
variable {C C' : (PolynomialRingsNs2078 U → ℕ) → (ℕ → Prop) → Prop} {C₀ C₀' : (PolynomialRingsNs2078 U → ℕ) → (ℕ → PolynomialRingsNs2078 U) → U → Prop}
theorem ConvexMeasureSitesNs2.mono (h : ConvexMeasureSitesNs2 C C₀) (i : ∀ c t, C c t → C' c t) (i₀ : ∀ c D B, C₀ c D B → C₀' c D B) : ConvexMeasureSitesNs2 C' C₀' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).imp fun _ h => ⟨h.1, fun t k => i c t (h.2.1 t k), fun D B k =>
    ⟨(h.2.2 D B k).1, i₀ c D B (h.2.2 D B k).2⟩⟩⟩
theorem ConvexMeasureSitesNs2.core_arithmetic_eq_lem_264 : ConvexMeasureSitesNs2 C C₀ → ConvexMeasureSitesNs2 C' C₀' → ConvexMeasureSitesNs2 (fun c t => C c t ∧ C' c t) fun c D B => C₀ c D B ∧ C₀' c D B
  | ⟨S, f, h⟩, ⟨S', f', h'⟩ => ⟨S ∪ S', f.union f', fun c =>
    let ⟨_, a, b, d⟩ := h c
    let ⟨_, a', b', d'⟩ := h' c
    ⟨_, a.core_arithmetic_eq_lem_264 a', fun t k => ⟨b t fun e => (k e).1, b' t fun e => (k e).2⟩, fun D B k =>
      have r := d D B fun y m => k y (.inl m)
      have r' := d' D B fun y m => k y (.inr m)
      ⟨fun e => ⟨r.1 e, r'.1 e⟩, r.2, r'.2⟩⟩⟩
theorem ConvexMeasureSitesNs2.sym (y : PolynomialRingsNs2078 U) : ConvexMeasureSitesNs2 (fun _ _ => True) fun c D _ => D (c y) = y :=
  ⟨{y}, Set.finite_singleton y, fun _ => ⟨_, .true, fun _ _ => trivial, fun _ _ k => ⟨fun _ => trivial, k y rfl⟩⟩⟩
theorem ConvexMeasureSitesNs2.triv (h : ∀ c t, C c t) (h₀ : ∀ c D B, C₀ c D B) : ConvexMeasureSitesNs2 C C₀ :=
  ⟨∅, Set.finite_empty, fun c => ⟨_, .true, fun t _ => h c t, fun D B _ => ⟨fun _ => trivial, h₀ c D B⟩⟩⟩
theorem ConvexMeasureSitesNs2.matrixDef_332 (h : ConvexMeasureSitesNs2 C C₀) {A : (PolynomialRingsNs2078 U → ℕ) → ℕ → (ℕ → Prop) → Prop} (g : ∀ c, CoreArithmeticNs3170 (A c))
    (s : ∀ c D B, C₀ c D B → ∀ e, A c e (core_arithmetic_eq_of_matrix_lem_106 D B)) : ConvexMeasureSitesNs2 (fun c t => C c t ∧ ∀ e, A c e t) C₀ :=
  h.imp fun _ h => ⟨h.1, fun c =>
    let ⟨_, a, b, d⟩ := h.2 c
    ⟨_, a.core_arithmetic_eq_lem_264 (g c), fun t k => ⟨b t fun e => (k e).1, fun e => (k e).2⟩, fun D B k =>
      ⟨fun e => ⟨(d D B k).1 e, s c D B (d D B k).2 e⟩, (d D B k).2⟩⟩⟩
theorem ConvexMeasureSitesNs2.core_arithmetic_eq_zero_lem_8 [Nonempty U] (h : ConvexMeasureSitesNs2 C C₀) : ∃ c D P, CoreArithmeticNs3170 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ B, (∀ e, P e (core_arithmetic_eq_of_matrix_lem_106 D B)) ∧ C₀ c D B := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨D, hD⟩ := Set.countable_iff_exists_subset_range.1 f.countable
  obtain ⟨P, a, b, d⟩ := h (Function.invFun D)
  exact ⟨_, D, P, a, b, fun B => d D B fun y m => Function.invFun_eq (hD m)⟩

theorem tensor_liouville_eq_lem_128 {β : Type} {r : ℕ → ℕ → Prop} (h : ℕ → β) (H : ∀ x y, r x y → h x = h y) (x : ℕ) :
    h (Quot.mk r x).out = h x := congrArg (Quot.lift h H) (Quot.out_eq (Quot.mk r x))
theorem tensor_liouville_eq_lem_516 {A : ℕ → ℕ → ℕ → Prop} (h : ∀ e, A (core_arithmetic_eq_lem_62 e 0) (core_arithmetic_eq_lem_62 e 1) (core_arithmetic_eq_lem_62 e 2)) (x y z : ℕ) : A x y z := by
  simpa using h (Nat.pair x (Nat.pair y (Nat.pair z 0)))
end CoreArithmeticNs1040.TensorLiouvilleNs38
