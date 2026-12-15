module

public import Proofs.TensorLiouville.PlaquetteModelsProdEq524
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic12

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
def TensorLiouvilleStruct44 : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → ConvexMeasureNs1494) (b : (ι → F) → F), LinearRecurrenceNs152 b → TensorLiouvilleNs122 s Φ →
  TensorLiouvilleNs122 (10 * s) fun x => if b x = 1 then Φ x else 1
def IsTensorLiouvilleLePred2 : Prop := ∀ (ι J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → WittSubspaceNs754 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, LinearRecurrenceNs152 (tag · j k)) → (∀ j k, LinearRecurrenceNs152 (val · j k)) →
  TensorLiouvilleNs122 (1000 * card J * (card WittSubspaceNs754 + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    propIndicator (∀ j j', tag x j = tag x j' → val x j = val x j')
def IsTensorLiouvilleExistsPred48 : Prop := ∀ (ι J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → WittSubspaceNs754 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, LinearRecurrenceNs152 (tag · j k)) → (∀ j k, LinearRecurrenceNs152 (val · j k)) → ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494,
  TensorLiouvilleNs180 (1000 * card J * (card WittSubspaceNs754 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = propIndicator (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def CoreArithmeticNs66 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, LinearRecurrenceNs152 (act · j)) → (∀ j k, LinearRecurrenceNs152 (val · j k)) → (∀ j k, LinearRecurrenceNs152 (out · j k)) →
  TensorLiouvilleNs122 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    propIndicator (∀ i : Fin n, out x i = convexMeasureDef_48 (act x · = 1) (val x) i)
def CoreArithmeticNs46 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BitHypercube T → D ⊕ P → F) → ConvexMeasureNs1494),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ TensorLiouvilleNs180 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BitHypercube T × P → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred58 (s * 2 ^ T) Φ → ∃ d : BitHypercube T → D → F,
      ∀ x : BitHypercube T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure ProdStruct10 : Prop where
  mono : ∀ {T ι s s'} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → s ≤ s' → TensorLiouvilleNs180 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs122 s Φ → TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → TensorLiouvilleNs180 s' witt_fld → TensorLiouvilleNs180 (s + s') fun x => Θ x * witt_fld x
  add : ∀ {T ι s s'} {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → TensorLiouvilleNs180 s' witt_fld →
    TensorLiouvilleNs180 (10 * (s + s') + T + 1) fun x => Θ x + witt_fld x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BitHypercube T → ι ⊕ B → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ →
    TensorLiouvilleNs180 (card B + s) fun x => ∑ b : BitHypercube T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {f : (κ → F) → ι → F}, TensorLiouvilleNs180 s Θ → (∀ i, LinearRecurrenceNs152 (f · i)) →
    TensorLiouvilleNs180 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ →
    TensorLiouvilleNs122 (2 ^ T * s) fun x : BitHypercube T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma tensor_liouville_eq_lem_76 : TensorLiouvilleNs122 s fun _ : ι → F => 1 :=
  (TensorLiouvilleNs122.sum_prod_eq_lem_80 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma TensorLiouvilleStruct22 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → ConvexMeasureNs1494),
    (∀ y, TensorLiouvilleNs178 (f y)) → (∀ i, LinearRecurrenceNs152 (a · i)) → LinearRecurrenceNs152 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ TensorLiouvilleNs122 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).computable_eq_lem_50 .mvpoly_poly_eq_lem) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ F → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).core_arithmetic_eq_lem_22754 Sum.inl) (v c)
    obtain ⟨s0, h0, linear_recurrence_eq_lem_476⟩ := k 0
    obtain ⟨s1, h1, linear_recurrence_eq_lem_486⟩ := k 1
    refine ⟨_, ?_, tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem ((card_eq_lem_458 fun c => tensor_liouville_eq_lem_718 ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) (ho.core_arithmetic_eq_lem_22754 Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (linear_recurrence_eq_lem_476.mul linear_recurrence_eq_lem_486))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem tensor_liouville_prop_lem_96 (ι : Type) [Fintype ι] (Φ : (ι → F) → ConvexMeasureNs1494) (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) :
    TensorLiouvilleNs122 (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := TensorLiouvilleStruct22 (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_exists_lem_338 (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma tensor_liouville_eq_lem_888 (arg : ArtinGaloisNs1916 → ι) (rel : CoreArithmeticNs638) : TensorLiouvilleNs122 1 fun x => rel.ev fun t => x (arg t) :=
  prod_eq_of_sum_lem_30.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma tensor_liouville_eq_lem_778 {b : (ι → F) → F} (hb : LinearRecurrenceNs152 b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    TensorLiouvilleNs122 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ F → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have k := fun c => TensorLiouvilleNs122.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((card_eq_lem_458 fun c => tensor_liouville_eq_lem_718 (w 0) (hb.core_arithmetic_eq_lem_22754 Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma tensor_liouville_eq_lem_942 {b : (ι → F) → F} (hb : LinearRecurrenceNs152 b) (arg : ArtinGaloisNs1916 → ι) (rel : CoreArithmeticNs638) :
    TensorLiouvilleNs122 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact tensor_liouville_eq_lem_778 hb (fun t => arg (.inl t)) rel
  have v : LinearRecurrenceNs152 fun x : ι ⊕ Unit → F => x (.inr ()) := LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_718 (hb.core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (tensor_liouville_eq_lem_888 (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → ConvexMeasureNs1494), ∑ u : Unit → F, propIndicator (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_exists_lem_338 (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, CoreArithmeticNs638.ev]
theorem tensor_liouville_eq_lem_424 : TensorLiouvilleStruct44 := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_eq_of_sum_lem_30.1 h
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_942 (hb.core_arithmetic_eq_lem_22754 Sum.inl) (arg c) (rel c)).mul
    (card_eq_lem_458 fun a : A => tensor_liouville_eq_lem_718 (hb.core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr a)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_exists_lem_338 (K := ConvexMeasureNs1494) (0 : A → F) fun _ => 1).symm

lemma tensor_liouville_eq_of_sum_lem {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
lemma tensor_liouville_eq_lem_310 (h : TensorLiouvilleNs180 s Θ) (hs : s ≤ s') (e : ∀ x, witt_fld x = Θ x) : TensorLiouvilleNs180 s' witt_fld := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma prod_eq_lem_326 {Ψ : (BitHypercube T × ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Ψ) :
    TensorLiouvilleNs180 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_eq_of_sum_lem_30.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_eq_lem_138]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma tensor_liouville_eq_of_sum_lem_2 {B : Type} [Fintype B] {Θ : (BitHypercube T → ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs180 s Θ) :
    TensorLiouvilleNs180 (card B + s) fun x => ∑ b : BitHypercube T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, tensor_liouville_eq_of_sum_lem]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma matrix_eq_lem_692 (h : TensorLiouvilleNs180 s Θ) (h' : TensorLiouvilleNs180 s' witt_fld) : TensorLiouvilleNs180 (s + s') fun x => Θ x * witt_fld x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', sumDef_440, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel sumDef_440, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, linear_recurrence_eq_lem_320, tensor_liouville_eq_of_sum_lem, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma tensor_liouville_eq_lem_668 {f : (κ → F) → ι → F} (h : TensorLiouvilleNs180 s Θ) (hf : ∀ i, LinearRecurrenceNs152 (f · i)) :
    TensorLiouvilleNs180 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).core_arithmetic_prop_lem_12 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [CoreArithmeticNs638.core_arithmetic_eq_lem_15990]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma tensor_liouville_eq_lem_290 (h : TensorLiouvilleNs180 s Θ) : TensorLiouvilleNs122 (2 ^ T * s) fun x : BitHypercube T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine prod_eq_of_sum_lem_30.2 ⟨BitHypercube T × A, BitHypercube T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma tensor_liouville_eq_lem_420 (h : TensorLiouvilleNs180 s Θ) (b : ι) (v : F) : ∃ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (10 * s) witt_fld ∧
    ∀ x c, (∀ g, x g b = c) → witt_fld x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : LinearRecurrenceNs152 fun x : BitHypercube T × (ι ⊕ A) → F => propIndicator (x (0, .inl b) = v) :=
    (LinearRecurrenceNs152.polynomialRingsDef_42 _).map fun c => propIndicator (c = v)
  refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (prod_eq_lem_326 ((card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_942 hb (arg c) (rel c)).mul
    (card_eq_lem_458 fun a : A => tensor_liouville_eq_lem_718 hb (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_eq_lem_438] using (sum_exists_lem_338 (K := ConvexMeasureNs1494) (0 : BitHypercube T → A → F) fun _ => 1)
lemma sum_mem_lem_1602 {b : BitHypercube T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma tensor_liouville_eq_lem_414 (h : TensorLiouvilleNs180 s Θ) (h' : TensorLiouvilleNs180 s' witt_fld) : TensorLiouvilleNs180 (10 * (s + s') + T + 1) fun x => Θ x + witt_fld x := by
  obtain ⟨A, a1, a2⟩ := tensor_liouville_eq_lem_420 (tensor_liouville_eq_lem_668 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (.inr ()) 0
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tensor_liouville_eq_lem_420 (tensor_liouville_eq_lem_668 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (.inr ()) 1
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (prod_eq_lem_326 (card_eq_lem_458 fun i : Fin T => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Pi.single i 1, .inr ()))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr ())) fun p q _ => p = q)) (matrix_eq_lem_692 a1 mvpoly_poly_eq_lem_1986))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then witt_fld x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra coeff_ne_zero_of_val_lem
    rw [prod_eq_lem_438] at coeff_ne_zero_of_val_lem
    have := prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    exact hu ⟨u 0 (), funext₂ fun g _ => (sum_mem_lem_1602 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, polynomial_rings_eq_lem_4406 _ c fun _ => rfl]; simp

theorem tensor_liouville_eq_lem_788 : ProdStruct10 := ⟨fun h hs => tensor_liouville_eq_lem_310 h hs fun _ => rfl,
  fun h => tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 h (0, ·))) le_rfl fun _ => by simp, matrix_eq_lem_692, tensor_liouville_eq_lem_414, tensor_liouville_eq_of_sum_lem_2, tensor_liouville_eq_lem_668, tensor_liouville_eq_lem_290⟩
lemma TensorLiouvilleNs180.lift' {V V' : Val} (h : V.Le V') {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @TensorLiouvilleNs180 V _ _ s Θ) :
    @TensorLiouvilleNs180 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose sumDef_440 r e using fun c => CoreArithmeticNs638.convex_measure_prop_lem_20 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), sumDef_440, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma TensorLiouvilleNs180.lift (H : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ s Θ) : TensorLiouvilleNs180 s Θ := TensorLiouvilleNs180.lift' (Val.core_arithmetic_eq_lem_6808 _) H
end
end PlacedTensorLiouville.PlaquetteModels
