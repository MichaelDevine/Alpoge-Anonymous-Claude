module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2606CoreArithmeticIff
public import Proofs.CoreArithmetic.CoreArithmeticNs2606CombinatoricsGraphNs932Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : TensorLiouvilleNs32} {ι : Type}

def coreArithmeticDef_2186 (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) : Fin 4 → CoreArithmeticNs1946 x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def coreArithmeticDef_1248 (S : MatrixLinearNs1734 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × CoreArithmeticNs1946 x' w → F) : ConvexMeasureNs1494 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def IsCoreArithmeticLePred180 (S : MatrixLinearNs1734 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × CoreArithmeticNs1946 x' w → F) : ConvexMeasureNs1494 :=
  cond b (propIndicator (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : MatrixLinearNs1734 D i p x' w s)

lemma core_arithmetic_eq_lem_7936 [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × CoreArithmeticNs1946 x' w → F} (hz : ∀ k, LinearRecurrenceNs152 (z · k))
    (hy : ∀ k, LinearRecurrenceNs152 (y · k)) : CoreArithmeticNs3620 D i ((2 * x' + 3) * s) fun u => coreArithmeticDef_1248 S c b (z u) (y u) := by
  have hΦ : CoreArithmeticNs3620 D i (s + s) fun x : ι ⊕ CoreArithmeticNs1946 (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.prop_fld_486 c _ (fun k => (hz (none, k)).core_arithmetic_eq_lem_22754 Sum.inl) (fun k => (hy (false, k)).core_arithmetic_eq_lem_22754 Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).core_arithmetic_eq_lem_22754 Sum.inl) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr k)).mul
      (S.prop_fld_486 c _ (fun k => (hz (none, k)).core_arithmetic_eq_lem_22754 Sum.inl) (fun k => (hy (true, k)).core_arithmetic_eq_lem_22754 Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).core_arithmetic_eq_lem_22754 Sum.inl) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr k))
  refine hΦ.core_arithmetic_prop_lem_8.mono ?_ fun u => rfl
  simp only [CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma core_arithmetic_eq_lem_9472 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × CoreArithmeticNs1946 x' w → F} (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k)) :
    CoreArithmeticNs3620 D i ((2 * x' + 3) * s) fun u => IsCoreArithmeticLePred180 S h b (z u) (y u) := by
  cases b
  · refine (S.core_arithmetic_eq_lem_3536 h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (core_arithmetic_eq_lem_4814 hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma sum_eq_lem_1822 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → ConvexMeasureNs1494) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma sum_prod_eq_lem_180 (c : Fin (x' + 1)) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ z, ∏ b, coreArithmeticDef_1248 S c b z (fun q => y (b, q)) = hat S.P c (coreArithmeticDef_2186 y) := by
  refine (sum_eq_lem_1822 (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [coreArithmeticDef_2186]
  ring

lemma sum_prod_eq_lem_130 (h : Bool) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ z, ∏ b, IsCoreArithmeticLePred180 S h b z (fun q => y (b, q)) = S.G h (coreArithmeticDef_2186 y) := by
  simp only [IsCoreArithmeticLePred180, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [PlacedTensorLiouville.PlaquetteModels.sum_exists_lem_338]
  rfl

lemma sum_eq_lem_478 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → ConvexMeasureNs1494) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma core_arithmetic_eq_lem_17124 (P : CombinatoricsGraphNs932 x' w) (c : Fin (x' + 1)) : CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (coreArithmeticDef_2186 y) := by
  have key : ∀ θ t₀ t₁, CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (core_arithmetic_eq_lem_20982 (fun q : CoreArithmeticNs1946 x' w => ((false, false, q) : Bool × Bool × CoreArithmeticNs1946 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (core_arithmetic_eq_lem_20982 (fun q : CoreArithmeticNs1946 x' w => ((true, true, q) : Bool × Bool × CoreArithmeticNs1946 x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((sum_eq_lem_2196 fun θ => sum_eq_lem_2196 fun t₀ => sum_eq_lem_2196 fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sum_eq_lem_478]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [coreArithmeticDef_2186, mul_assoc]
    rfl
  · simp [Fintype.card_prod, CoreArithmeticNs1946]
    ring

lemma core_arithmetic_eq_lem_6508 (G : (Fin 4 → CoreArithmeticNs1946 x' w → F) → ConvexMeasureNs1494) : CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1) (2 * (x' * w))
    fun y => G (coreArithmeticDef_2186 y) := by
  have h := core_arithmetic_eq_lem_1282 (sd := fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1)
    (fun a : Bool × CoreArithmeticNs1946 x' w => ((a.1, true, a.2) : Bool × Bool × CoreArithmeticNs1946 x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => core_arithmetic_eq_lem_20982 (fun q : CoreArithmeticNs1946 x' w => ((false, false, q) : Bool × Bool × CoreArithmeticNs1946 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, CoreArithmeticNs1946]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def coreArithmeticDef_932 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => IsCoreArithmeticIffPred4 none (e c)) fun h => IsCoreArithmeticIffPred4 (some h) e'
lemma inj_eq_lem_412 (c) : wt (coreArithmeticDef_932 e e' (.inl c)) = 2 * c + 1 := by
  simp only [coreArithmeticDef_932, Sum.elim_inl]
  rw [core_arithmetic_eq_of_inj_lem_36 _ (e c).injective, core_arithmetic_eq_zero_lem_686]
  simp [Fintype.card_option, Fintype.card_prod]
lemma inj_abs_eq_lem_4 : (coreArithmeticDef_932 e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [inj_eq_lem_412, inj_eq_lem_412] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [coreArithmeticDef_932, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (core_arithmetic_eq_lem_21176 H) (by simp)
  · simp only [coreArithmeticDef_932, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (core_arithmetic_eq_lem_21176 H) (by simp)
  · simp only [coreArithmeticDef_932, Sum.elim_inr] at H
    simpa using core_arithmetic_eq_lem_21176 H

def coreArithmeticDef_1298 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × CoreArithmeticNs1946 x' w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticEqZeroPred28 a θ) * IsCoreArithmeticExistsPred22 (coreArithmeticDef_932 e e') a
    (Sum.elim (fun c => coreArithmeticDef_1248 S c b (injSumDef_2 (e c) θ) y) fun h => IsCoreArithmeticLePred180 S h b (injSumDef_2 e' θ) y)

lemma sum_prod_eq_lem_120 (m) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ θ, ∏ b, coreArithmeticDef_1298 S e e' b (coreArithmeticDef_932 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (coreArithmeticDef_2186 y)) (S.G · (coreArithmeticDef_2186 y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, coreArithmeticDef_1298 S e e' b (coreArithmeticDef_932 e e' (.inl c)) θ (fun q => y (b, q)) =
        propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none (e c)) θ) * ∏ b, coreArithmeticDef_1248 S c b (injSumDef_2 (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [coreArithmeticDef_1298, core_arithmetic_exists_of_inj_lem_2 (inj_abs_eq_lem_4 e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [coreArithmeticDef_932, Sum.elim_inl]
      by_cases hj : IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none (e c)) θ
      · simp only [core_arithmetic_eq_zero_lem_194 hj, one_mul]
      · simp only [core_arithmetic_eq_zero_lem_742 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_eq_of_inj_lem_20 none (e c).injective (fun z => ∏ b, coreArithmeticDef_1248 S c b z (fun q => y (b, q))), sum_prod_eq_lem_180]
    rfl
  · have key : ∀ θ, ∏ b, coreArithmeticDef_1298 S e e' b (coreArithmeticDef_932 e e' (.inr h)) θ (fun q => y (b, q)) =
        propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) e') θ) * ∏ b, IsCoreArithmeticLePred180 S h b (injSumDef_2 e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [coreArithmeticDef_1298, core_arithmetic_exists_of_inj_lem_2 (inj_abs_eq_lem_4 e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [coreArithmeticDef_932, Sum.elim_inr]
      by_cases hj : IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) e') θ
      · simp only [core_arithmetic_eq_zero_lem_194 hj, one_mul]
      · simp only [core_arithmetic_eq_zero_lem_742 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_eq_of_inj_lem_20 (some h) e'.injective (fun z => ∏ b, IsCoreArithmeticLePred180 S h b z (fun q => y (b, q))), sum_prod_eq_lem_130]
    rfl

lemma sum_prod_exists_lem_6 {b a θ y} (h : coreArithmeticDef_1298 S e e' b a θ y ≠ 0) : IsCoreArithmeticEqZeroPred28 a θ ∧ ∃ m, a = coreArithmeticDef_932 e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (core_arithmetic_eq_zero_lem_742 hj), core_arithmetic_exists_lem_708 (right_ne_zero_of_mul h)⟩
lemma core_arithmetic_exists_of_sum_prod_lem {a} {y : Bool × Bool × CoreArithmeticNs1946 x' w → F}
    (h : ∑ θ, ∏ b, coreArithmeticDef_1298 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = coreArithmeticDef_932 e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (sum_prod_exists_lem_6 S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem core_arithmetic_eq_lem_23828 (hx : x' ≤ x) (hs : w ≤ s) : IsCoreArithmeticExistsPred20 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, CoreArithmeticNs3620 D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × CoreArithmeticNs1946 x' w → F =>
        coreArithmeticDef_1298 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((core_arithmetic_eq_lem_19618 (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × CoreArithmeticNs1946 x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _).mul
      (core_arithmetic_eq_lem_22772 (tensorLiouvilleDef_48 := coreArithmeticDef_932 e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => coreArithmeticDef_1248 S c b (injSumDef_2 (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => IsCoreArithmeticLePred180 S h b (injSumDef_2 e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact core_arithmetic_eq_lem_7936 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × CoreArithmeticNs1946 x' w)
          S hs c b (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr (.inr (e c k.1), k.2)))) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k)
      · exact core_arithmetic_eq_lem_9472 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × CoreArithmeticNs1946 x' w)
          S hs t b (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr (.inr (e' k.1), k.2)))) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => coreArithmeticDef_1298 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨matrix_eq_zero_lem_168, m, hm⟩ := sum_prod_exists_lem_6 S e e' h
    replace hm : a = coreArithmeticDef_932 e e' m := hm
    subst hm
    refine ⟨fun j k hj => matrix_eq_zero_lem_168 (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [coreArithmeticDef_932, core_arithmetic_eq_zero_lem_686]
    · simp [coreArithmeticDef_932, inj_eq_lem_428]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (coreArithmeticDef_2186 y 0 = coreArithmeticDef_2186 y 2 ∧ coreArithmeticDef_2186 y 1 = coreArithmeticDef_2186 y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.det_eq_lem_342 (coreArithmeticDef_2186 y) using 1
    funext t
    refine (sum_eq_of_inj_lem_28 (f := fun a => propIndicator (IsCoreArithmeticEqPred2872 a t) * ∑ θ, ∏ b, coreArithmeticDef_1298 S e e' b a θ fun q => y (b, q))
      (inj_abs_eq_lem_4 e e') fun a ha => core_arithmetic_exists_of_sum_prod_lem S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [sum_prod_eq_lem_120]
    rw [Fintype.sum_sum_type]
    simp only [coreArithmeticDef_932, Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_82]
    exact sum_eq_lem_118 t _ _
  · intro a
    by_cases ha : ∃ m, a = coreArithmeticDef_932 e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((core_arithmetic_eq_lem_17124 S.P c).congr fun y => sum_prod_eq_lem_120 S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [inj_eq_lem_412]
        simp only [coreArithmeticDef_932, Sum.elim_inl, core_arithmetic_eq_zero_lem_686]
        push_cast
        ring
      · refine ((core_arithmetic_eq_lem_6508 (S.G t)).congr fun y => sum_prod_eq_lem_120 S e e' (.inr t) y).mono ?_
        simp only [coreArithmeticDef_932, Sum.elim_inr]
        rw [core_arithmetic_eq_of_inj_lem_36 _ e'.injective, inj_eq_lem_428]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun y => ?_
      by_contra coeff_ne_zero_of_val_lem
      exact ha (core_arithmetic_exists_of_sum_prod_lem S e e' coeff_ne_zero_of_val_lem)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
