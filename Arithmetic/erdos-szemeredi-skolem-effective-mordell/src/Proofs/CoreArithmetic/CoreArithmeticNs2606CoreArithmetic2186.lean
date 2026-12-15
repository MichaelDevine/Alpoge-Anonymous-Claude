module

public import Proofs.CoreArithmetic.CoreArithmeticNs2606CoreArithmeticIff
public import Proofs.CoreArithmetic.CoreArithmeticNs2606CombinatoricsGraphNs932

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
  have k : ∀ (v : Fin 4) (e : Bool), CoreArithmeticNs3620 D i s fun u : ι ⊕ CoreArithmeticNs1946 (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.prop_fld_486 c v (fun _ => (hz _).core_arithmetic_eq_lem_22754 _) (fun _ => (hy _).core_arithmetic_eq_lem_22754 _) (fun _ => (hz _).core_arithmetic_eq_lem_22754 _) fun _ => .polynomialRingsDef_42 _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).core_arithmetic_prop_lem_8.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma core_arithmetic_eq_lem_9472 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × CoreArithmeticNs1946 x' w → F} (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k)) :
    CoreArithmeticNs3620 D i ((2 * x' + 3) * s) fun u => IsCoreArithmeticLePred180 S h b (z u) (y u) := by
  cases b
  · refine (S.core_arithmetic_eq_lem_3536 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (core_arithmetic_eq_lem_4814 hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sum_eq_lem_1822 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → ConvexMeasureNs1494) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma sum_prod_eq_lem_180 (c : Fin (x' + 1)) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ z, ∏ b, coreArithmeticDef_1248 S c b z (fun q => y (b, q)) = hat S.P c (coreArithmeticDef_2186 y) := by
  rw [hat, ← sum_eq_lem_1822]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, coreArithmeticDef_1248, coreArithmeticDef_1248, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [coreArithmeticDef_2186, cond, Matrix.cons_val]
  ring

lemma sum_prod_eq_lem_130 (h : Bool) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ z, ∏ b, IsCoreArithmeticLePred180 S h b z (fun q => y (b, q)) = S.G h (coreArithmeticDef_2186 y) := by
  simp only [Fintype.prod_bool, IsCoreArithmeticLePred180, cond, sum_exists_lem_338]
  rfl

lemma sum_eq_lem_478 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → ConvexMeasureNs1494) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma core_arithmetic_eq_lem_17124 (P : CombinatoricsGraphNs932 x' w) (c : Fin (x' + 1)) : CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (coreArithmeticDef_2186 y) := by
  refine ((sum_eq_lem_2196 fun θ => sum_eq_lem_2196 fun t₀ => sum_eq_lem_2196 fun t₁ =>
    (core_arithmetic_eq_lem_20982 (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (core_arithmetic_eq_lem_20982 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_eq_lem_478 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma core_arithmetic_eq_lem_6508 (G : (Fin 4 → CoreArithmeticNs1946 x' w → F) → ConvexMeasureNs1494) : CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1) (2 * (x' * w))
    fun y => G (coreArithmeticDef_2186 y) :=
  (core_arithmetic_eq_lem_1282 (fun q : Bool × CoreArithmeticNs1946 x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    core_arithmetic_eq_lem_20982 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def coreArithmeticDef_932 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => IsCoreArithmeticIffPred4 none (e c)) fun h => IsCoreArithmeticIffPred4 (some h) e'
lemma inj_eq_lem_412 (c) : wt (coreArithmeticDef_932 e e' (.inl c)) = 2 * c + 1 := by
  simp [coreArithmeticDef_932, core_arithmetic_eq_of_inj_lem_36 none (e c).injective, core_arithmetic_eq_zero_lem_686]
lemma inj_abs_eq_lem_4 : (coreArithmeticDef_932 e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (inj_eq_lem_412 e e' c).symm.trans ((congrArg wt k).trans (inj_eq_lem_412 e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases core_arithmetic_eq_lem_21176 k
  · cases core_arithmetic_eq_lem_21176 k
  · cases core_arithmetic_eq_lem_21176 k; rfl

def coreArithmeticDef_1298 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × CoreArithmeticNs1946 x' w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticEqZeroPred28 a θ) * IsCoreArithmeticExistsPred22 (coreArithmeticDef_932 e e') a
    (Sum.elim (fun c => coreArithmeticDef_1248 S c b (injSumDef_2 (e c) θ) y) fun h => IsCoreArithmeticLePred180 S h b (injSumDef_2 e' θ) y)

lemma sum_prod_eq_lem_120 (m) (y : Bool × Bool × CoreArithmeticNs1946 x' w → F) :
    ∑ θ, ∏ b, coreArithmeticDef_1298 S e e' b (coreArithmeticDef_932 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (coreArithmeticDef_2186 y)) (S.G · (coreArithmeticDef_2186 y)) := by
  simp only [coreArithmeticDef_1298, core_arithmetic_exists_of_inj_lem_2 (inj_abs_eq_lem_4 e e'), prod_mul_distrib, prod_eq_lem_438, forall_const]
  rcases m with c | h
  · exact (sum_eq_of_inj_lem_20 none (e c).injective fun z => ∏ b, coreArithmeticDef_1248 S c b z fun q => y (b, q)).trans (sum_prod_eq_lem_180 ..)
  · exact (sum_eq_of_inj_lem_20 (some h) e'.injective fun z => ∏ b, IsCoreArithmeticLePred180 S h b z fun q => y (b, q)).trans (sum_prod_eq_lem_130 ..)

lemma sum_prod_exists_lem_6 {b a θ y} (h : coreArithmeticDef_1298 S e e' b a θ y ≠ 0) : IsCoreArithmeticEqZeroPred28 a θ ∧ ∃ m, a = coreArithmeticDef_932 e e' m :=
  ⟨prod_eq_lem_388 (left_ne_zero_of_mul h), core_arithmetic_exists_lem_708 (right_ne_zero_of_mul h)⟩
lemma core_arithmetic_exists_of_sum_prod_lem {a} {y : Bool × Bool × CoreArithmeticNs1946 x' w → F}
    (h : ∑ θ, ∏ b, coreArithmeticDef_1298 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = coreArithmeticDef_932 e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (sum_prod_exists_lem_6 S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem core_arithmetic_eq_lem_23828 (hx : x' ≤ x) (hs : w ≤ s) : IsCoreArithmeticExistsPred20 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have core_arithmetic_eq_lem_23790 : ∀ b, CoreArithmeticNs3620 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => coreArithmeticDef_1298 S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((core_arithmetic_eq_lem_19618 (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _).mul (core_arithmetic_eq_lem_22772 (s := (2 * x' + 3) * s) (fun _ => .polynomialRingsDef_42 _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [core_arithmetic_eq_lem_7936 S hs c b (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _,
        core_arithmetic_eq_lem_9472 S hs h b (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (core_arithmetic_eq_lem_23790 b).1, fun b => (core_arithmetic_eq_lem_23790 b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := sum_prod_exists_lem_6 S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(core_arithmetic_eq_zero_lem_686 _).trans_le zero_le_one, (inj_eq_lem_428 ..).le]
  · have := S.det_eq_lem_342 (coreArithmeticDef_2186 y)
    convert this using 1
    · simp [coreArithmeticDef_2186, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_of_inj_lem_28 (inj_abs_eq_lem_4 e e') fun a h => core_arithmetic_exists_of_sum_prod_lem S e e' (right_ne_zero_of_mul h)]
      simp only [sum_prod_eq_lem_120, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [coreArithmeticDef_932, Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_82, sum_eq_lem_118]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = coreArithmeticDef_932 e e' m
    swap
    · exact CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun y => by_contra fun k => q (core_arithmetic_exists_of_sum_prod_lem S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((core_arithmetic_eq_lem_17124 S.P c).mono (le_of_eq ?_)).congr fun y => sum_prod_eq_lem_120 ..
      rw [inj_eq_lem_412, show core_arithmetic_eq_lem_15176 (coreArithmeticDef_932 e e' (.inl c)) = 0 from core_arithmetic_eq_zero_lem_686 _]
      push_cast; ring
    · refine ((core_arithmetic_eq_lem_6508 (S.G h)).mono ?_).congr fun y => sum_prod_eq_lem_120 ..
      have h1 : core_arithmetic_eq_lem_15176 (coreArithmeticDef_932 e e' (.inr h)) = 1 := inj_eq_lem_428 ..
      have h2 : wt (coreArithmeticDef_932 e e' (.inr h)) = _ := core_arithmetic_eq_of_inj_lem_36 _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, inj_eq_lem_428, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
