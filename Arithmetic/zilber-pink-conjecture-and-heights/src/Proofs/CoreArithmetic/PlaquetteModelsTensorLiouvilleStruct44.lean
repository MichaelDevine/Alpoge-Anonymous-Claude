module

public import Proofs.TensorLiouville.PlaquetteModelsProdEq524Part2
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic12Part2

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
def IsTensorLiouvilleExistsPred48 : Prop := ∀ (ι J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → WittSubspaceNs754 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, LinearRecurrenceNs152 (tag · j k)) → (∀ j k, LinearRecurrenceNs152 (val · j k)) → ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494,
  TensorLiouvilleNs180 (1000 * card J * (card WittSubspaceNs754 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = propIndicator (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def CoreArithmeticNs66 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, LinearRecurrenceNs152 (act · j)) → (∀ j k, LinearRecurrenceNs152 (val · j k)) → (∀ j k, LinearRecurrenceNs152 (out · j k)) →
  TensorLiouvilleNs122 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    propIndicator (∀ i : Fin n, out x i = convexMeasureDef_48 (act x · = 1) (val x) i)
def CoreArithmeticNs46 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BitHypercube T → D ⊕ P → F) → ConvexMeasureNs1494),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    TensorLiouvilleNs180 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BitHypercube T × P → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred58 (s * 2 ^ T) Φ → ∃ d : BitHypercube T → D → F,
      ∀ x : BitHypercube T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure ProdStruct10 : Prop where
  mono : ∀ {T ι s s'} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → s ≤ s' → TensorLiouvilleNs180 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs122 s Φ → TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → TensorLiouvilleNs180 s' witt_fld →
    TensorLiouvilleNs180 (s + s') fun x => Θ x * witt_fld x
  add : ∀ {T ι s s'} {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ → TensorLiouvilleNs180 s' witt_fld →
    TensorLiouvilleNs180 (10 * (s + s') + T + 1) fun x => Θ x + witt_fld x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BitHypercube T → ι ⊕ B → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ →
    TensorLiouvilleNs180 (card B + s) fun x => ∑ b : BitHypercube T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {f : (κ → F) → ι → F}, TensorLiouvilleNs180 s Θ →
    (∀ i, LinearRecurrenceNs152 (f · i)) →
    TensorLiouvilleNs180 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}, TensorLiouvilleNs180 s Θ →
    TensorLiouvilleNs122 (2 ^ T * s) fun x : BitHypercube T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma tensor_liouville_eq_lem_76 : TensorLiouvilleNs122 s fun _ : ι → F => 1 :=
  (TensorLiouvilleNs122.sum_prod_eq_lem_80 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma sum_eq_lem_2458 {v o : (ι → F) → F} (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs152 v) (ho : LinearRecurrenceNs152 o) {G : F → (ι → F) → ConvexMeasureNs1494}
    {t : F → ℕ} (hG : ∀ c, TensorLiouvilleNs122 (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    TensorLiouvilleNs122 (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := card_eq_lem_458 fun c : F => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr c)) (core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_22754 Sum.inl) (ho.core_arithmetic_eq_lem_22754 Sum.inl)
    fun u w z => u = propIndicator (w = c) * z
  refine (tensor_liouville_prop_of_card_sum_lem (hr.mul (TensorLiouvilleNs122.sum_prod_eq_lem_80 hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_exists_lem_338]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [propIndicator, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [propIndicator]

lemma TensorLiouvilleStruct22 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → ConvexMeasureNs1494),
    (∀ y, TensorLiouvilleNs178 (f y)) → (∀ i, LinearRecurrenceNs152 (a · i)) → LinearRecurrenceNs152 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ TensorLiouvilleNs122 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (TensorLiouvilleNs122.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => TensorLiouvilleNs178.computable_eq_lem_50 (hf 0) TensorLiouvilleNs178.mvpoly_poly_eq_lem).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).core_arithmetic_eq_lem_22754 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (sum_eq_lem_2458 (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma core_arithmetic_eq_of_sum_lem_14 (G : (Unit → F) → ConvexMeasureNs1494) (c : F) :
    ∑ b : Unit → F, propIndicator (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [propIndicator]
  · intro b hb
    rw [core_arithmetic_eq_zero_lem_742, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem tensor_liouville_prop_lem_96 (ι : Type) [Fintype ι] (Φ : (ι → F) → ConvexMeasureNs1494) (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) :
    TensorLiouvilleNs122 (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := TensorLiouvilleStruct22 (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_of_sum_lem_14]
  simp

private lemma tensor_liouville_eq_lem_888 (arg : ArtinGaloisNs1916 → ι) (rel : CoreArithmeticNs638) : TensorLiouvilleNs122 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma tensor_liouville_eq_lem_942 {b : (ι → F) → F} (hb : LinearRecurrenceNs152 b) (arg : ArtinGaloisNs1916 → ι) (rel : CoreArithmeticNs638) :
    TensorLiouvilleNs122 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (sum_eq_lem_2458 (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : ConvexMeasureNs1494))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (arg (Sum.inl 0))) hb fun c => TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr c))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (arg (Sum.inl 1)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : ConvexMeasureNs1494) else 1).mono (by simp) fun x => ?_
    simp only [CoreArithmeticNs638.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := tensor_liouville_eq_lem_888 (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : CoreArithmeticNs638)
  refine (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (hb.core_arithmetic_eq_lem_22754 Sum.inl)
    (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = propIndicator (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_of_sum_lem_14]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [CoreArithmeticNs638.ev, hx, propIndicator]

theorem tensor_liouville_eq_lem_424 : TensorLiouvilleStruct44 := by
  rintro ι s Φ b hb ⟨A, ArtinGaloisNs2926, _, _, arg, rel, hA, hC, hΦ⟩
  refine (tensor_liouville_prop_of_card_sum_lem ((card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_942 (hb.core_arithmetic_eq_lem_22754 Sum.inl) (arg c) (rel c)).mul
    (card_eq_lem_458 fun a => tensor_liouville_eq_lem_718 (hb.core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr a)) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, propIndicator, ← funext_iff]

lemma tensor_liouville_eq_of_sum_lem {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
lemma tensor_liouville_eq_lem_310 (h : TensorLiouvilleNs180 s Θ) (hs : s ≤ s') (e : ∀ x, witt_fld x = Θ x) : TensorLiouvilleNs180 s' witt_fld := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma prod_eq_lem_326 {Ψ : (BitHypercube T × ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Ψ) :
    TensorLiouvilleNs180 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_eq_lem_138]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma tensor_liouville_eq_of_sum_lem_2 {B : Type} [Fintype B] {Θ : (BitHypercube T → ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs180 s Θ) :
    TensorLiouvilleNs180 (card B + s) fun x => ∑ b : BitHypercube T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [tensor_liouville_eq_of_sum_lem]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma matrix_eq_lem_692 (h : TensorLiouvilleNs180 s Θ) (h' : TensorLiouvilleNs180 s' witt_fld) : TensorLiouvilleNs180 (s + s') fun x => Θ x * witt_fld x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', sumDef_440, h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel sumDef_440,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, h_eq_hyp_9622]
  rw [tensor_liouville_eq_of_sum_lem, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma tensor_liouville_eq_lem_668 {f : (κ → F) → ι → F} (h : TensorLiouvilleNs180 s Θ) (hf : ∀ i, LinearRecurrenceNs152 (f · i)) :
    TensorLiouvilleNs180 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).core_arithmetic_prop_lem_12 fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, CoreArithmeticNs638.core_arithmetic_eq_lem_15990]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma tensor_liouville_eq_lem_290 (h : TensorLiouvilleNs180 s Θ) : TensorLiouvilleNs122 (2 ^ T * s) fun x : BitHypercube T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨BitHypercube T × A, BitHypercube T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (BitHypercube T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma tensor_liouville_eq_lem_420 (h : TensorLiouvilleNs180 s Θ) (b : ι) (v : F) : ∃ witt_fld : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (10 * s) witt_fld ∧
    ∀ x c, (∀ g, x g b = c) → witt_fld x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : LinearRecurrenceNs152 fun y : BitHypercube T × (ι ⊕ A) → F => (propIndicator (y (0, Sum.inl b) = v) : F) :=
    (LinearRecurrenceNs152.polynomialRingsDef_42 ((0 : BitHypercube T), (Sum.inl b : ι ⊕ A))).map fun u => propIndicator (u = v)
  refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (prod_eq_lem_326 ((card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_942 hf (arg c) (rel c)).mul
    (card_eq_lem_458 fun a => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (0, Sum.inl b)) (LinearRecurrenceNs152.polynomialRingsDef_42 (0, Sum.inr a))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [propIndicator, h3]
  · simp only [ne_eq, hc, PlaquetteModels.core_arithmetic_iff_lem_920, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      PlaquetteModels.prod_eq_lem_438]
    rw [Fintype.sum_eq_single 0 fun u hu => core_arithmetic_eq_zero_lem_742 fun h => hu (funext fun g => funext (h g))]
    simp
lemma sum_mem_lem_1602 {b : BitHypercube T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma tensor_liouville_eq_lem_414 (h : TensorLiouvilleNs180 s Θ) (h' : TensorLiouvilleNs180 s' witt_fld) : TensorLiouvilleNs180 (10 * (s + s') + T + 1) fun x => Θ x + witt_fld x := by
  obtain ⟨P, hP, coreArithmeticDef_660⟩ := tensor_liouville_eq_lem_420 (tensor_liouville_eq_lem_668 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := tensor_liouville_eq_lem_420 (tensor_liouville_eq_lem_668 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (Sum.inr ()) 1
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (matrix_eq_lem_692 hP hQ) (prod_eq_lem_326 (card_eq_lem_458 fun i : Fin T =>
    tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (0, Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (Pi.single i 1, Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have h_step_hyp_30730 := fun c => coreArithmeticDef_660 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have h_eq_hyp_2390 := fun c => coreArithmeticDef_482 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : BitHypercube T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [h_step_hyp_30730, h_eq_hyp_2390]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, PlaquetteModels.prod_eq_lem_438]
    rw [core_arithmetic_eq_zero_lem_742, mul_zero]
    intro core_arithmetic_eq_lem_7230
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (sum_mem_lem_1602 (b := fun g => u g ()) (fun g i => (core_arithmetic_eq_lem_7230 g i).symm) g).symm⟩

theorem tensor_liouville_eq_lem_788 : ProdStruct10 :=
  ⟨fun h hs => tensor_liouville_eq_lem_310 h hs fun _ => rfl,
    fun h => tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 h fun i => ((0 : BitHypercube _), i))) le_rfl fun x => by simp,
    matrix_eq_lem_692, tensor_liouville_eq_lem_414, tensor_liouville_eq_of_sum_lem_2, tensor_liouville_eq_lem_668, tensor_liouville_eq_lem_290⟩
lemma TensorLiouvilleNs180.lift' {V V' : Val} (h : V.Le V') {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @TensorLiouvilleNs180 V _ _ s Θ) :
    @TensorLiouvilleNs180 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => CoreArithmeticNs638.convex_measure_prop_lem_20 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma TensorLiouvilleNs180.lift (H : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ s Θ) : TensorLiouvilleNs180 s Θ := TensorLiouvilleNs180.lift' (Val.core_arithmetic_eq_lem_6808 _) H
end
end PlacedTensorLiouville.PlaquetteModels
