module

public import Proofs.ZMod.ZmodFinsetCardEq8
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
variable [Val]
def auxDef_11876 : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → aux_sym_7418) (b : (ι → F) → F), aux_sym_9419 b → aux_sym_5976 s Φ →
  aux_sym_5976 (10 * s) fun x => if b x = 1 then Φ x else 1
def cardDef_51 : Prop := ∀ (ι J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → AuxStruct224 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, aux_sym_9419 (tag · j k)) → (∀ j k, aux_sym_9419 (val · j k)) →
  aux_sym_5976 (1000 * card J * (card AuxStruct224 + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    aux_sym_294 (∀ j j', tag x j = tag x j' → val x j = val x j')
def cardDef_97 : Prop := ∀ (ι J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → AuxStruct224 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, aux_sym_9419 (tag · j k)) → (∀ j k, aux_sym_9419 (val · j k)) → ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418,
  AuxNs5964 (1000 * card J * (card AuxStruct224 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = aux_sym_294 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def AuxNs118 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, aux_sym_9419 (act · j)) → (∀ j k, aux_sym_9419 (val · j k)) → (∀ j k, aux_sym_9419 (out · j k)) →
  aux_sym_5976 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    aux_sym_294 (∀ i : Fin n, out x i = aux_decl_384 (act x · = 1) (val x) i)
def AuxNs93 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (zmodDef T → D ⊕ P → F) → aux_sym_7418),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    AuxNs5964 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (zmodDef T × P → F) → aux_sym_7418, auxDef_9346 (s * 2 ^ T) Φ → ∃ d : zmodDef T → D → F,
      ∀ x : zmodDef T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure CardSumProdStruct : Prop where
  mono : ∀ {T ι s s'} {Θ : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → s ≤ s' → AuxNs5964 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → aux_sym_7418}, aux_sym_5976 s Φ → AuxNs5964 s fun x : zmodDef T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → AuxNs5964 s' aux_sym_2771 →
    AuxNs5964 (s + s') fun x => Θ x * aux_sym_2771 x
  add : ∀ {T ι s s'} {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → AuxNs5964 s' aux_sym_2771 →
    AuxNs5964 (10 * (s + s') + T + 1) fun x => Θ x + aux_sym_2771 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (zmodDef T → ι ⊕ B → F) → aux_sym_7418}, AuxNs5964 s Θ →
    AuxNs5964 (card B + s) fun x => ∑ b : zmodDef T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (zmodDef T → ι → F) → aux_sym_7418} {f : (κ → F) → ι → F}, AuxNs5964 s Θ →
    (∀ i, aux_sym_9419 (f · i)) →
    AuxNs5964 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ →
    aux_sym_5976 (2 ^ T * s) fun x : zmodDef T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma aux_lem_2250 : aux_sym_5976 s fun _ : ι → F => 1 :=
  (aux_sym_5976.aux_sym_5300 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma aux_sym_10292 {v o : (ι → F) → F} (aux_sym_6589 : aux_sym_9419 v) (ho : aux_sym_9419 o) {G : F → (ι → F) → aux_sym_7418}
    {t : F → ℕ} (hG : ∀ c, aux_sym_5976 (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    aux_sym_5976 (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := card_lem_107 fun c : F => aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr c)) (aux_sym_6589.aux_sym_9758 Sum.inl) (ho.aux_sym_9758 Sum.inl)
    fun u w z => u = aux_sym_294 (w = c) * z
  refine (card_sum_lem_7 (hr.mul (aux_sym_5976.aux_sym_5300 hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_eq_lem_921]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [aux_sym_294, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [aux_sym_294]

lemma aux_le_lem_4054 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → aux_sym_7418),
    (∀ y, AuxNs5954 (f y)) → (∀ i, aux_sym_9419 (a · i)) → aux_sym_9419 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ aux_sym_5976 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (aux_sym_5976.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => AuxNs5954.aux_lem_591 (hf 0) AuxNs5954.aux_sym_62).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).aux_sym_9758 _) (aux_sym_9419.aux_sym_353 _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (aux_sym_10292 (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma sum_eq_lem_164 (G : (Unit → F) → aux_sym_7418) (c : F) :
    ∑ b : Unit → F, aux_sym_294 (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [aux_sym_294]
  · intro b hb
    rw [aux_sym_7818, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem card_lem_50 (ι : Type) [Fintype ι] (Φ : (ι → F) → aux_sym_7418) (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) :
    aux_sym_5976 (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := aux_le_lem_4054 (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => aux_sym_9419.aux_sym_353 _)
    (aux_sym_9419.aux_sym_353 _)
  refine (card_sum_lem_7 ((aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr ())) (aux_sym_9419.aux_sym_353 (Sum.inr ())) (aux_sym_9419.aux_sym_353 (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_eq_lem_164]
  simp

private lemma aux_lem_31179 (arg : aux_sym_6599 → ι) (rel : aux_sym_1505) : aux_sym_5976 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma aux_eq_lem_16224 {b : (ι → F) → F} (hb : aux_sym_9419 b) (arg : aux_sym_6599 → ι) (rel : aux_sym_1505) :
    aux_sym_5976 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (aux_sym_10292 (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : aux_sym_7418))
      (aux_sym_9419.aux_sym_353 (arg (Sum.inl 0))) hb fun c => aux_sym_5976.val (aux_sym_9419.aux_sym_353 (Sum.inr c))
      (aux_sym_9419.aux_sym_353 (Sum.inl (arg (Sum.inl 1)))) (aux_sym_9419.aux_sym_353 (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : aux_sym_7418) else 1).mono (by simp) fun x => ?_
    simp only [aux_sym_1505.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := aux_lem_31179 (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : aux_sym_1505)
  refine (card_sum_lem_7 ((aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr ())) (hb.aux_sym_9758 Sum.inl)
    (aux_sym_9419.aux_sym_353 (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = aux_sym_294 (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_eq_lem_164]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [aux_sym_1505.ev, hx, aux_sym_294]

theorem aux_lem_14572 : auxDef_11876 := by
  rintro ι s Φ b hb ⟨A, aux_sym_10149, _, _, arg, rel, hA, hC, hΦ⟩
  refine (card_sum_lem_7 ((card_prod_lem_3 fun c => aux_eq_lem_16224 (hb.aux_sym_9758 Sum.inl) (arg c) (rel c)).mul
    (card_lem_107 fun a => aux_sym_8141 (hb.aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (Sum.inr a)) (aux_sym_9419.aux_sym_353 (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, aux_sym_294, ← funext_iff]

lemma sum_eq_lem_218 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}
lemma aux_lem_11290 (h : AuxNs5964 s Θ) (hs : s ≤ s') (e : ∀ x, aux_sym_2771 x = Θ x) : AuxNs5964 s' aux_sym_2771 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma aux_lem_20457 {Ψ : (zmodDef T × ι → F) → aux_sym_7418} (h : aux_sym_5976 s Ψ) :
    AuxNs5964 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_eq_lem_34]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma sum_lem_71 {B : Type} [Fintype B] {Θ : (zmodDef T → ι ⊕ B → F) → aux_sym_7418} (h : AuxNs5964 s Θ) :
    AuxNs5964 (card B + s) fun x => ∑ b : zmodDef T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [sum_eq_lem_218]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma aux_lem_7235 (h : AuxNs5964 s Θ) (h' : AuxNs5964 s' aux_sym_2771) : AuxNs5964 (s + s') fun x => Θ x * aux_sym_2771 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', aux_sym_7245, h_step_48525, h2', h_step_54981⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel aux_sym_7245,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, h_step_54981]
  rw [sum_eq_lem_218, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma aux_lem_22940 {f : (κ → F) → ι → F} (h : AuxNs5964 s Θ) (hf : ∀ i, aux_sym_9419 (f · i)) :
    AuxNs5964 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).aux_sym_60 fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, aux_sym_1505.aux_lem_20678]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma aux_lem_10375 (h : AuxNs5964 s Θ) : aux_sym_5976 (2 ^ T * s) fun x : zmodDef T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨zmodDef T × A, zmodDef T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (zmodDef T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma aux_eq_lem_7089 (h : AuxNs5964 s Θ) (b : ι) (v : F) : ∃ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (10 * s) aux_sym_2771 ∧
    ∀ x c, (∀ g, x g b = c) → aux_sym_2771 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : aux_sym_9419 fun y : zmodDef T × (ι ⊕ A) → F => (aux_sym_294 (y (0, Sum.inl b) = v) : F) :=
    (aux_sym_9419.aux_sym_353 ((0 : zmodDef T), (Sum.inl b : ι ⊕ A))).map fun u => aux_sym_294 (u = v)
  refine ⟨_, aux_lem_11290 (sum_lem_71 (aux_lem_20457 ((card_prod_lem_3 fun c => aux_eq_lem_16224 hf (arg c) (rel c)).mul
    (card_lem_107 fun a => aux_sym_8141 (aux_sym_9419.aux_sym_353 (0, Sum.inl b)) (aux_sym_9419.aux_sym_353 (0, Sum.inr a))
      (aux_sym_9419.aux_sym_353 (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [aux_sym_294, h3]
  · simp only [ne_eq, hc, AuxNs385.aux_eq_zero_lem_1899, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      AuxNs385.prod_eq_lem_128]
    rw [Fintype.sum_eq_single 0 fun u hu => aux_sym_7818 fun h => hu (funext fun g => funext (h g))]
    simp
lemma aux_lem_24965 {b : zmodDef T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma aux_lem_14232 (h : AuxNs5964 s Θ) (h' : AuxNs5964 s' aux_sym_2771) : AuxNs5964 (10 * (s + s') + T + 1) fun x => Θ x + aux_sym_2771 x := by
  obtain ⟨P, hP, aux_sym_2418⟩ := aux_eq_lem_7089 (aux_lem_22940 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => aux_sym_9419.aux_sym_353 _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, aux_sym_1855⟩ := aux_eq_lem_7089 (aux_lem_22940 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => aux_sym_9419.aux_sym_353 _) (Sum.inr ()) 1
  refine aux_lem_11290 (sum_lem_71 (aux_lem_7235 (aux_lem_7235 hP hQ) (aux_lem_20457 (card_lem_107 fun i : Fin T =>
    aux_sym_8141 (aux_sym_9419.aux_sym_353 (0, Sum.inr ())) (aux_sym_9419.aux_sym_353 (Pi.single i 1, Sum.inr ())) (aux_sym_9419.aux_sym_353 (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have h_step_27128 := fun c => aux_sym_2418 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have h_step_13649 := fun c => aux_sym_1855 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : zmodDef T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [h_step_27128, h_step_13649]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, AuxNs385.prod_eq_lem_128]
    rw [aux_sym_7818, mul_zero]
    intro aux_sym_3246
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (aux_lem_24965 (b := fun g => u g ()) (fun g i => (aux_sym_3246 g i).symm) g).symm⟩

theorem aux_sym_8938 : CardSumProdStruct :=
  ⟨fun h hs => aux_lem_11290 h hs fun _ => rfl,
    fun h => aux_lem_11290 (aux_lem_20457 (aux_lem_20789 h fun i => ((0 : zmodDef _), i))) le_rfl fun x => by simp,
    aux_lem_7235, aux_lem_14232, sum_lem_71, aux_lem_22940, aux_lem_10375⟩
lemma AuxNs5964.lift' {V V' : Val} (h : V.Le V') {Θ : (zmodDef T → ι → F) → aux_sym_7418} (H : @AuxNs5964 V _ _ s Θ) :
    @AuxNs5964 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => aux_sym_1505.aux_lem_477 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma AuxNs5964.lift (H : @AuxNs5964 Val.aux_sym_209 _ _ s Θ) : AuxNs5964 s Θ := AuxNs5964.lift' (Val.aux_lem_8733 _) H
end
end aux_sym_4249.AuxNs385
