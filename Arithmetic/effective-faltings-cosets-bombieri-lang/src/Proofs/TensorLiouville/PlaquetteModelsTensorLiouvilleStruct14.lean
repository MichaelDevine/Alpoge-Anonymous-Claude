module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure372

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

lemma TensorLiouvilleStruct14 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F}, (∀ i, LinearRecurrenceNs152 (a · i)) →
    (∀ i, LinearRecurrenceNs152 (b · i)) → (∀ i, LinearRecurrenceNs152 (c · i)) → LinearRecurrenceNs152 ci →
    TensorLiouvilleNs122 (6 * n + 1) fun x => propIndicator (matrixDef_726 (c x) = matrixDef_726 (a x) + matrixDef_726 (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_718 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [inj_sum_eq_lem_4]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (v false) ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e p q => e = p + q) (tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (v false) (v true) ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e c i => e = 0 → c = i) (tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (v false) (v true) (hi.core_arithmetic_eq_lem_22754 Sum.inl) fun e c q => e = 1 → c = q)
      (tensor_liouville_eq_lem_718 (v false) ((hc 0).core_arithmetic_eq_lem_22754 Sum.inl) (hi.core_arithmetic_eq_lem_22754 Sum.inl) fun e c q => c = e + q))))
      (ih (fun i => (ha i.succ).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb i.succ).core_arithmetic_eq_lem_22754 Sum.inl)
        (fun i => (hc i.succ).core_arithmetic_eq_lem_22754 Sum.inl) (v true)))
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0)) fun x u => ?_)
      (by simp; omega)
    have e : ∀ c : Fin (n + 1) → F, matrixDef_726 c = (c 0).val + 2 * matrixDef_726 fun i => c i.succ := fun c => by
      simp only [inj_sum_eq_lem_4, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool, cond]
    generalize (matrixDef_726 fun i => a x i.succ) = A, (matrixDef_726 fun i => b x i.succ) = B, (matrixDef_726 fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y, u true = z
    have k : ∀ p q r i y z : F, y = p + q ∧ (y = 0 → z = p) ∧ (y = 1 → z = i) ∧ r = y + i ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r.val + 2 * z.val = p.val + q.val + i.val := by decide
    have linear_recurrence_eq_lem_500 : ∀ p q i : F, (if p = q then p else i).val = (p.val + q.val + i.val) / 2 := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    have := ZMod.val_lt r
    rw [h.2, linear_recurrence_eq_lem_500]; omega

def matrix_linear_le_lem_368 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ := #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma abs_eq_lem_686 {J : Type} [Fintype J] (S : J → Prop) : matrix_linear_le_lem_368 S (card J) = #{j | S j} := by simp [matrix_linear_le_lem_368]
lemma tensor_liouville_eq_lem_648 {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (hr : ∀ t k, LinearRecurrenceNs152 (r · t k)) :
    TensorLiouvilleNs122 ((card J + 1) * (6 * w + 1)) fun x =>
      propIndicator (∀ t, matrixDef_726 (r x t) = matrix_linear_le_lem_368 (act x · = 1) t) := by
  let e := Fintype.equivFin J
  have z : ∀ i : Fin w, LinearRecurrenceNs152 fun _ : ι → F => (0 : Fin w → F) i := fun _ => LinearRecurrenceNs152.const _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w z z (hr 0) (LinearRecurrenceNs152.const 0)) (card_eq_lem_458 fun t : Fin (card J) =>
    TensorLiouvilleStruct14 w (hr t.castSucc) z (hr t.succ) (ha (e.symm t)))) (by simp [add_mul, add_comm])) fun x => core_arithmetic_eq_lem_7614 ?_
  have k : ∀ t : Fin (card J), matrix_linear_le_lem_368 (act x · = 1) (t + 1) =
      matrix_linear_le_lem_368 (act x · = 1) t + (act x (e.symm t)).val := fun t => by
    have : (act x (e.symm t)).val = ∑ j, if j = e.symm t then (if act x j = 1 then 1 else 0) else 0 := by
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (act x (e.symm t)) with c | c <;> simp [c, ZMod.val_one]
    simp only [this, matrix_linear_le_lem_368, card_filter, ← sum_add_distrib, Equiv.eq_symm_apply, Fin.ext_iff]
    exact sum_congr rfl fun j _ => by grind
  have z0 : matrixDef_726 (0 : Fin w → F) = 0 := by simp [inj_sum_eq_lem_4]
  simp only [z0, ZMod.val_zero, add_zero]
  refine ⟨fun h => ⟨by simp [h, matrix_linear_le_lem_368], fun t => by rw [h, h]; exact k t⟩, fun h t => ?_⟩
  induction t using Fin.induction with
  | zero => simp [h.1, matrix_linear_le_lem_368]
  | succ t ih => rw [h.2, ih]; exact (k t).symm

theorem abs_eq_lem_42 : CoreArithmeticNs66 := fun ι J Kv _ _ σ n act val out matrix_eq_zero_lem_168 ha core_arithmetic_eq_lem_15176 ho => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp
  let e := Fintype.equivFin J
  let B := Fin (card J + 1) × Fin (σ + 1) ⊕ Fin n
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ B → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hlt : ∀ m ≤ card J + n, matrixDef_726 (normDef_18 (σ + 1) m) = m := fun m hm => abs_le_lem_134 (by rw [pow_succ]; omega)
  have hc : ∀ (p : J → Prop) t, matrix_linear_le_lem_368 p t ≤ card J + n := fun p t => (card_le_univ _).trans (by omega)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun t k => w (.inl (t, k)))
    (card_eq_lem_458 fun i : Fin n => PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 (σ + 1) (fun k => LinearRecurrenceNs152.const (normDef_18 (σ + 1) i k))
      (fun k => w (.inl (.last _, k))) (LinearRecurrenceNs152.const 0) (w (.inr i)))) (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun i : Fin n × Kv => tensor_liouville_eq_lem_718 (w (.inr i.1)) ((ho i.1 i.2).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const 0)
      fun a b _ => a ≠ 1 → b = 0)
    (core_arithmetic_eq_lem_12736 _ (J ⊕ Fin n) (Bool × Fin (σ + 1)) Kv σ
      (fun x j k => j.elim (fun j => cond k.1 (x (.inr (.inl ((e j).castSucc, k.2))))
        (if act (fun i => x (.inl i)) j = 1 then 0 else normDef_18 (σ + 1) (e j + 1) k.2))
        fun i : Fin n => cond k.1 (normDef_18 (σ + 1) i k.2) 0)
      (fun x j => j.elim (val fun i => x (.inl i)) (out fun i => x (.inl i))) (by simpa using matrix_eq_zero_lem_168) ?_ ?_)))
    (fun x => Sum.elim (fun p => normDef_18 (σ + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2)
      fun i => propIndicator (i < matrix_linear_le_lem_368 (act x · = 1) (card J))) fun x b => ?_) ?_
  · rintro (j | j) ⟨_ | _, k⟩
    exacts [((ha j).core_arithmetic_eq_lem_22754 Sum.inl).map fun c => if c = 1 then 0 else _, w _, LinearRecurrenceNs152.const _, LinearRecurrenceNs152.const _]
  · rintro (j | j) k
    exacts [(core_arithmetic_eq_lem_15176 j k).core_arithmetic_eq_lem_22754 Sum.inl, (ho j k).core_arithmetic_eq_lem_22754 Sum.inl]
  swap
  · simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    generalize card J = m, card Kv = k
    have a1 : (m + n) * (k + σ + 1) * 1 ≤ (m + n) * (k + σ + 1) * (σ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 : (m + n) * (2 * (σ + 1) + k + 1) * (σ + 1) ^ 2 ≤ (m + n) * (3 * (k + σ + 1)) * (σ + 1) ^ 2 := by
      gcongr; omega
    nlinarith [Nat.zero_le (m * k), Nat.zero_le (n * k), Nat.zero_le (m * σ), Nat.le_mul_of_pos_left σ hn]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (⟨t, k⟩ | i)
    · exact congrFun (inj_eq_lem_192 ((h.1 t).trans (hlt _ (hc _ _)).symm)) k
    · have := h.2 i
      rw [h.1, hlt _ (by omega)] at this
      exact core_arithmetic_iff_lem_458.2 this
  · rintro rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun t => hlt (matrix_linear_le_lem_368 (act x · = 1) t) (hc _ _), fun i => ?_⟩
    rw [hlt _ (hc _ _), hlt _ (by omega), ← core_arithmetic_iff_lem_458]; rfl
  rintro rfl
  have core_arithmetic_eq_lem_15176 : ∀ a ≤ card J + n, ∀ b ≤ card J + n, (∀ k, normDef_18 (σ + 1) a k = normDef_18 (σ + 1) b k) → a = b :=
    fun a h b h' H => by rw [← hlt a h, funext H, hlt b h']
  have h0 : ∀ j, ¬ ∀ k, normDef_18 (σ + 1) (e j + 1) k = 0 := fun j H => by
    have := hlt (e j + 1) (by omega)
    rw [funext H] at this; simp [inj_sum_eq_lem_4] at this
  have hr : ∀ j, matrix_linear_le_lem_368 (act x · = 1) (e j) = artinGaloisDef_56 (act x · = 1) j := fun j => rfl
  have hr' : ∀ j, artinGaloisDef_56 (act x · = 1) j ≤ card J + n := fun j => hr j ▸ hc _ _
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Bool × _), Prod.forall,
    Bool.forall_bool, cond, Fin.val_castSucc, hr, ne_eq, core_arithmetic_iff_lem_458.1 rfl]
  refine ⟨fun h i => ?_, fun h => ⟨fun i k hi => ?_, ?_⟩⟩
  · by_cases hi : i < matrix_linear_le_lem_368 (act x · = 1) (card J)
    · obtain ⟨j, h1, h2⟩ := tensor_liouville_exists_of_abs_lem (S := (act x · = 1)) (hi.trans_eq (abs_eq_lem_686 _))
      rw [← h2, tensor_liouville_exists_lem_44 (S := (act x · = 1)) h1]
      exact ((h.2.1 j).2 i (by simp [h1, h2])).symm
    · rw [tensor_liouville_eq_zero_of_abs_lem_2 ((abs_eq_lem_686 _).ge.trans (not_lt.1 hi))]; exact funext fun k => h.1 i k hi
  · rw [h, tensor_liouville_eq_zero_of_abs_lem_2 ((abs_eq_lem_686 _).ge.trans (not_lt.1 hi))]; rfl
  have k : ∀ j (i : Fin n), (∀ k, (if act x j = 1 then 0 else normDef_18 (σ + 1) (e j + 1) k) = 0) →
      (∀ k, normDef_18 (σ + 1) (artinGaloisDef_56 (act x · = 1) j) k = normDef_18 (σ + 1) i k) → val x j = out x i := fun j i a b => by
    by_cases hj : act x j = 1
    · rw [h, ← core_arithmetic_eq_lem_15176 _ (hr' _) _ (by omega) b, tensor_liouville_exists_lem_44 (S := (act x · = 1)) hj]
    · exact absurd (by simpa [hj] using a) (h0 j)
  refine ⟨fun j => ⟨fun j' H => congrArg (val x) (?_ : j = j'), fun i H => k j i H.1 H.2⟩, fun i =>
    ⟨fun j H => (k j i (fun k => (H.1 k).symm) fun k => (H.2 k).symm).symm,
      fun i' H => congrArg _ (Fin.ext (core_arithmetic_eq_lem_15176 _ (by omega) _ (by omega) H.2))⟩⟩
  by_cases a : act x j = 1 <;> by_cases a' : act x j' = 1 <;> simp only [a, a', if_true, if_false] at H
  · exact tensor_liouville_lt_lem_4 (S := (act x · = 1)) a a' (core_arithmetic_eq_lem_15176 _ (hr' _) _ (hr' _) H.2)
  · exact absurd (fun k => (H.1 k).symm) (h0 _)
  · exact absurd H.1 (h0 _)
  · exact e.injective (Fin.ext (by have := core_arithmetic_eq_lem_15176 _ (by omega) _ (by omega) H.1; omega))

lemma sum_eq_lem_48 {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → ConvexMeasureNs1494) :
    ∑ u : J → V, propIndicator ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) * G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose s hs using h
  refine (Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j)) (fun a b e => funext fun i => by
    simpa [hs] using congrFun e (s i)) _ _ (fun u hu => ?_) fun a => ?_).symm
  · by_contra coeff_ne_zero_of_val_lem
    have := prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    refine hu ⟨fun a => u (s a), funext fun j => ?_⟩
    dsimp only
    rcases e : nm j with i | a
    exacts [(this.2 j i e).symm, this.1 _ _ (by rw [hs, e])]
  · rw [core_arithmetic_eq_lem_7614 (iff_true_intro ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩)]; simp

private lemma prod_eq_of_sum_lem_10 {ι : Type} {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : IsTensorLiouvilleEqPred58 s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A) (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : ConvexMeasureNs1494) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (.inl t), fun c => (rel c).elim id fun k => k.1.elim, h1, h2,
    fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | k
  exacts [rfl, k.1.elim]

private lemma prod_eq_of_sum_lem_12 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : IsTensorLiouvilleEqPred58 s Φ) (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A) (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : ConvexMeasureNs1494) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_eq_of_sum_lem_10 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.invFun f
  have hd : ∀ c, d (f c) = c := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun j => j.2.elim (.inr (Function.invFun e j.1)) fun t =>
    (d j.1).elim (.inr (.inr ())) fun c => (arg c t).map id .inl,
    fun c v => if c ∈ Set.range f then (d c).elim (if v 0 = 0 then 1 else 0) (rel · v) else 1, by simpa,
    fun a => ⟨(e a, none), congrArg _ (Function.leftInverse_invFun e.injective a)⟩, fun x => ?_⟩
  rw [h3, sum_eq_lem_2580]
  refine sum_congr rfl fun a _ => ?_
  refine (sum_exists_lem_338 (0 : Unit → F) fun _ => _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [← Fintype.prod_of_injective f f.injective _ _ (fun c hc => by simp only [hc, ite_false, SignType.coe_one])
    fun c => rfl, Fintype.prod_option]
  simp only [Set.mem_range_self, ite_true, hd, Option.elim, Sum.elim_inr, funext_iff, Unique.forall_iff]
  refine congrArg₂ _ (by by_cases q : u () = 0 <;> simp [q])
    (prod_congr rfl fun c _ => congrArg _ (congrArg _ (funext fun t => ?_)))
  cases arg c t <;> rfl

theorem tensor_liouville_eq_lem_296 : CoreArithmeticNs46 := fun P _ T s σ hσ hK => by
  let S := Fin (s + 1) × Option (Fin 3)
  let D := Fin T ⊕ Fin (s + 1) × (Fin 3 → F) × SignType ⊕ (S ⊕ P) × Fin (σ + T)
  have cS : card S = (s + 1) * 4 := by simp [S]
  have matrix_linear_eq_lem_12938 : card SignType = 3 := rfl
  obtain ⟨Θ, h1, h2⟩ := abs_lt_lem_260 ((D ⊕ P) ⊕ S) (S ⊕ P) (Fin (σ + T)) Unit (σ + 2) T (fun i => .inl (.inl (.inl i)))
    (fun x j k => x (.inl (.inl (.inr (.inr (j, k)))))) (fun x j _ => x (j.elim .inr fun p => .inl (.inr p)))
    (by rw [Fintype.card_sum, cS, pow_add]; omega) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ⟨D, inferInstance, _, ?_, tensor_liouville_eq_lem_788.mono (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 h1 (tensor_liouville_eq_lem_788.loc (card_prod_eq_lem_10 fun c : Fin (s + 1) =>
    card_prod_eq_lem_10 fun v : (Fin 3 → F) × SignType => tensor_liouville_eq_lem_942 (.polynomialRingsDef_42 (.inl (.inl (.inr (.inl (c, v))))))
      (Sum.elim (fun t => .inr (c, some t)) fun _ => .inr (c, none))
      (.inl fun y => if y = v.1 then v.2 else 1))))) ?_, fun Φ h => ?_⟩
  · simp [D, cS, matrix_linear_eq_lem_12938]
    nlinarith [Nat.zero_le (s * σ), Nat.zero_le (s * T), Nat.zero_le (card P * σ), Nat.zero_le (card P * T),
      Nat.mul_le_mul_left (s + 1) hK]
  · simp only [Fintype.card_sum, cS, matrix_linear_eq_lem_12938, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, ZMod.card,
      Fintype.card_prod]
    have a1 : ((s + 1) * 4 + card P) * (σ + T + 1 + 1) * (σ + 2 + T + 1) ^ 2 ≤
      (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by gcongr ?_ * ?_ * ?_ ^ 2 <;> omega
    have a2 : (s + card P + 1) * 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (card P)]
  have hT : 0 < 2 ^ T := by positivity
  obtain ⟨A, _, nm, rel, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := prod_eq_of_sum_lem_12 (S := BitHypercube T × Fin (s + 1)) h (by simp; nlinarith)
  clear h
  obtain ⟨cd⟩ : Nonempty ((BitHypercube T × P) ⊕ A ↪ BitHypercube (σ + T)) := Function.Embedding.nonempty_of_card_le (by
    simp [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ T) (by omega : s + card P + 1 ≤ 2 ^ σ)])
  refine ⟨fun g => Sum.elim g (Sum.elim (fun p => propIndicator (rel (g, p.1) p.2.1 = p.2.2)) fun p =>
    cd (p.1.elim (fun j => nm ((g, j.1), j.2)) fun q => .inl (g, q)) p.2), fun x => ?_⟩
  rw [linear_recurrence_eq_lem_320, ← sum_eq_lem_48 nm linear_recurrence_eq_lem_500 _ fun u => ∏ c, ((rel c fun t => u (c, t) : SignType) : ConvexMeasureNs1494)]
  refine Fintype.sum_equiv ⟨fun u j => u j.1.1 (j.1.2, j.2), fun u g j => u ((g, j.1), j.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun u => ?_
  rw [h2 _ fun _ _ => rfl, Fintype.prod_prod_type]
  refine congrArg₂ _ (core_arithmetic_eq_lem_7614 ?_) (prod_congr rfl fun g _ => prod_congr rfl fun c _ => by
    simp [Fintype.prod_prod_type, core_arithmetic_iff_lem_458.1 rfl, CoreArithmeticNs638.ev, apply_ite (SignType.cast : SignType → ConvexMeasureNs1494)])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Unit), forall_const, Equiv.coe_fn_mk]
  simp only [cd.injective.eq_iff, S, Prod.forall, Sum.inl.injEq, Prod.mk.injEq]
  grind
theorem tensor_liouville_eq_lem_526 : TensorLiouvilleStruct44 := tensor_liouville_eq_lem_424
theorem tensor_liouville_eq_lem_876 : IsTensorLiouvilleLePred2 := core_arithmetic_eq_lem_12736
theorem tensor_liouville_eq_lem_704 : CoreArithmeticNs66 := abs_eq_lem_42
theorem tensor_liouville_eq_lem_754 : CoreArithmeticNs46 := tensor_liouville_eq_lem_296
theorem matrixMatrixDef_14 : ProdStruct10 := tensor_liouville_eq_lem_788

end
end PlacedTensorLiouville.PlaquetteModels
