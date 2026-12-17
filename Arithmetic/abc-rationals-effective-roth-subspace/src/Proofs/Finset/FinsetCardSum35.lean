module

public import Proofs.ZMod.ZmodFinsetCardEq
import Proofs.Finset.FinsetMod6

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
def cardDef_97 : Prop := ∀ (ι J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → AuxStruct224 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, aux_sym_9419 (tag · j k)) → (∀ j k, aux_sym_9419 (val · j k)) → ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418,
  AuxNs5964 (1000 * card J * (card AuxStruct224 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = aux_sym_294 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def AuxNs118 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, aux_sym_9419 (act · j)) → (∀ j k, aux_sym_9419 (val · j k)) → (∀ j k, aux_sym_9419 (out · j k)) →
  aux_sym_5976 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    aux_sym_294 (∀ i : Fin n, out x i = aux_decl_384 (act x · = 1) (val x) i)
def AuxNs93 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (zmodDef T → D ⊕ P → F) → aux_sym_7418),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ AuxNs5964 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (zmodDef T × P → F) → aux_sym_7418, auxDef_9346 (s * 2 ^ T) Φ → ∃ d : zmodDef T → D → F,
      ∀ x : zmodDef T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure CardSumProdStruct : Prop where
  mono : ∀ {T ι s s'} {Θ : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → s ≤ s' → AuxNs5964 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → aux_sym_7418}, aux_sym_5976 s Φ → AuxNs5964 s fun x : zmodDef T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → AuxNs5964 s' aux_sym_2771 → AuxNs5964 (s + s') fun x => Θ x * aux_sym_2771 x
  add : ∀ {T ι s s'} {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ → AuxNs5964 s' aux_sym_2771 →
    AuxNs5964 (10 * (s + s') + T + 1) fun x => Θ x + aux_sym_2771 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (zmodDef T → ι ⊕ B → F) → aux_sym_7418}, AuxNs5964 s Θ →
    AuxNs5964 (card B + s) fun x => ∑ b : zmodDef T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (zmodDef T → ι → F) → aux_sym_7418} {f : (κ → F) → ι → F}, AuxNs5964 s Θ → (∀ i, aux_sym_9419 (f · i)) →
    AuxNs5964 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (zmodDef T → ι → F) → aux_sym_7418}, AuxNs5964 s Θ →
    aux_sym_5976 (2 ^ T * s) fun x : zmodDef T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma aux_lem_2250 : aux_sym_5976 s fun _ : ι → F => 1 :=
  (aux_sym_5976.aux_sym_5300 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma aux_le_lem_4054 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → aux_sym_7418),
    (∀ y, AuxNs5954 (f y)) → (∀ i, aux_sym_9419 (a · i)) → aux_sym_9419 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ aux_sym_5976 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, aux_lem_33111 (aux_sym_5976.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).aux_lem_591 .aux_sym_62) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, aux_sym_9419 fun x : ι ⊕ F → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).aux_sym_9758 Sum.inl) (v c)
    obtain ⟨s0, h0, aux_sym_5270⟩ := k 0
    obtain ⟨s1, h1, aux_sym_5336⟩ := k 1
    refine ⟨_, ?_, aux_lem_33111 (card_sum_lem_7 ((card_lem_107 fun c => aux_sym_8141 ((ha 0).aux_sym_9758 Sum.inl) (ho.aux_sym_9758 Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (aux_sym_5270.mul aux_sym_5336))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem card_lem_50 (ι : Type) [Fintype ι] (Φ : (ι → F) → aux_sym_7418) (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) :
    aux_sym_5976 (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := aux_le_lem_4054 (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => aux_sym_9419.aux_sym_353 _)
    (aux_sym_9419.aux_sym_353 _)
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_eq_lem_921 (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma aux_lem_31179 (arg : aux_sym_6599 → ι) (rel : aux_sym_1505) : aux_sym_5976 1 fun x => rel.ev fun t => x (arg t) :=
  card_sum_iff_lem_2.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma aux_eq_lem_13124 {b : (ι → F) → F} (hb : aux_sym_9419 b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    aux_sym_5976 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ F → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => aux_sym_9419.aux_sym_353 _
  have k := fun c => aux_sym_5976.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((card_lem_107 fun c => aux_sym_8141 (w 0) (hb.aux_sym_9758 Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma aux_eq_lem_16224 {b : (ι → F) → F} (hb : aux_sym_9419 b) (arg : aux_sym_6599 → ι) (rel : aux_sym_1505) :
    aux_sym_5976 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact aux_eq_lem_13124 hb (fun t => arg (.inl t)) rel
  have v : aux_sym_9419 fun x : ι ⊕ Unit → F => x (.inr ()) := aux_sym_9419.aux_sym_353 _
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_sym_8141 (hb.aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (aux_lem_31179 (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → aux_sym_7418), ∑ u : Unit → F, aux_sym_294 (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_eq_lem_921 (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, aux_sym_1505.ev]
theorem aux_lem_14572 : auxDef_11876 := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := card_sum_iff_lem_2.1 h
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((card_prod_lem_3 fun c => aux_eq_lem_16224 (hb.aux_sym_9758 Sum.inl) (arg c) (rel c)).mul
    (card_lem_107 fun a : A => aux_sym_8141 (hb.aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (.inr a)) (aux_sym_9419.aux_sym_353 (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_eq_lem_921 (K := aux_sym_7418) (0 : A → F) fun _ => 1).symm

lemma sum_eq_lem_218 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418}
lemma aux_lem_11290 (h : AuxNs5964 s Θ) (hs : s ≤ s') (e : ∀ x, aux_sym_2771 x = Θ x) : AuxNs5964 s' aux_sym_2771 := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma aux_lem_20457 {Ψ : (zmodDef T × ι → F) → aux_sym_7418} (h : aux_sym_5976 s Ψ) :
    AuxNs5964 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := card_sum_iff_lem_2.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_eq_lem_34]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma sum_lem_71 {B : Type} [Fintype B] {Θ : (zmodDef T → ι ⊕ B → F) → aux_sym_7418} (h : AuxNs5964 s Θ) :
    AuxNs5964 (card B + s) fun x => ∑ b : zmodDef T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, sum_eq_lem_218]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma aux_lem_7235 (h : AuxNs5964 s Θ) (h' : AuxNs5964 s' aux_sym_2771) : AuxNs5964 (s + s') fun x => Θ x * aux_sym_2771 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', aux_sym_7245, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel aux_sym_7245, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, aux_sym_3657, sum_eq_lem_218, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma aux_lem_22940 {f : (κ → F) → ι → F} (h : AuxNs5964 s Θ) (hf : ∀ i, aux_sym_9419 (f · i)) :
    AuxNs5964 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).aux_sym_60 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [aux_sym_1505.aux_lem_20678]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma aux_lem_10375 (h : AuxNs5964 s Θ) : aux_sym_5976 (2 ^ T * s) fun x : zmodDef T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine card_sum_iff_lem_2.2 ⟨zmodDef T × A, zmodDef T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma aux_eq_lem_7089 (h : AuxNs5964 s Θ) (b : ι) (v : F) : ∃ aux_sym_2771 : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (10 * s) aux_sym_2771 ∧
    ∀ x c, (∀ g, x g b = c) → aux_sym_2771 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : aux_sym_9419 fun x : zmodDef T × (ι ⊕ A) → F => aux_sym_294 (x (0, .inl b) = v) :=
    (aux_sym_9419.aux_sym_353 _).map fun c => aux_sym_294 (c = v)
  refine ⟨_, aux_lem_11290 (sum_lem_71 (aux_lem_20457 ((card_prod_lem_3 fun c => aux_eq_lem_16224 hb (arg c) (rel c)).mul
    (card_lem_107 fun a : A => aux_sym_8141 hb (aux_sym_9419.aux_sym_353 (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_eq_lem_128] using (sum_eq_lem_921 (K := aux_sym_7418) (0 : zmodDef T → A → F) fun _ => 1)
lemma aux_lem_24965 {b : zmodDef T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma aux_lem_14232 (h : AuxNs5964 s Θ) (h' : AuxNs5964 s' aux_sym_2771) : AuxNs5964 (10 * (s + s') + T + 1) fun x => Θ x + aux_sym_2771 x := by
  obtain ⟨A, a1, a2⟩ := aux_eq_lem_7089 (aux_lem_22940 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => aux_sym_9419.aux_sym_353 _) (.inr ()) 0
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_7089 (aux_lem_22940 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => aux_sym_9419.aux_sym_353 _) (.inr ()) 1
  refine aux_lem_11290 (sum_lem_71 (aux_lem_7235 (aux_lem_20457 (card_lem_107 fun i : Fin T => aux_sym_8141 (aux_sym_9419.aux_sym_353 (Pi.single i 1, .inr ()))
    (aux_sym_9419.aux_sym_353 (0, .inr ())) (aux_sym_9419.aux_sym_353 (0, .inr ())) fun p q _ => p = q)) (aux_lem_7235 a1 aux_sym_8407))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then aux_sym_2771 x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra aux_sym_8036
    rw [prod_eq_lem_128] at aux_sym_8036
    have := aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036)
    exact hu ⟨u 0 (), funext₂ fun g _ => (aux_lem_24965 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, aux_sym_6691 _ c fun _ => rfl]; simp

theorem aux_sym_8938 : CardSumProdStruct := ⟨fun h hs => aux_lem_11290 h hs fun _ => rfl,
  fun h => aux_lem_11290 (aux_lem_20457 (aux_lem_20789 h (0, ·))) le_rfl fun _ => by simp, aux_lem_7235, aux_lem_14232, sum_lem_71, aux_lem_22940, aux_lem_10375⟩
lemma AuxNs5964.lift' {V V' : Val} (h : V.Le V') {Θ : (zmodDef T → ι → F) → aux_sym_7418} (H : @AuxNs5964 V _ _ s Θ) :
    @AuxNs5964 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose aux_sym_7245 r e using fun c => aux_sym_1505.aux_lem_477 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), aux_sym_7245, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma AuxNs5964.lift (H : @AuxNs5964 Val.aux_sym_209 _ _ s Θ) : AuxNs5964 s Θ := AuxNs5964.lift' (Val.aux_lem_8733 _) H
end
end aux_sym_4249.AuxNs385
