module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254MatrixLinearNs1182Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J WittSubspaceNs754 T : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T]
  (A : CoreArithmeticNs2606 x w) (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (c : J → Bool ⊕ WittSubspaceNs754 → F)

abbrev coreArithmeticDef_230 (J WittSubspaceNs754 : Type) (x w : ℕ) := J × ((Bool ⊕ WittSubspaceNs754) ⊕ CoreArithmeticNs1946 x w) ⊕ Bool × J × CoreArithmeticNs1946 x w
def IsSumProdEqPred2 : Prop := ∀ h a m,
  CutOutInWeight (Sum.elim (fun q : Bool × (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × CoreArithmeticNs1946 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def wittSubspaceDef_534 (x w : ℕ) (α : J × combinatoricsGraphDef_322 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def IsSumEqPred10 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ WittSubspaceNs754) → F), convexMeasureDef_100 (fun j k => c (j, k))
    →
  ∀ α : J × combinatoricsGraphDef_322 (x + 1) → F, CutOutInWeight (fun r : J × CoreArithmeticNs1946 κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + wittSubspaceDef_534 x w α)
    fun z => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (PolynomialRingsNs2010 κ (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2
        y)
def Core (m : J → MatrixLinearNs2044 x → F) (α : combinatoricsGraphDef_198 x → J × combinatoricsGraphDef_322 (x + 1) → F) (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) : ConvexMeasureNs1494 :=
  ∑ σ : J × PolynomialRingsNs1658 x w → F, (∑ θ : J → PolynomialRingsNs1248 x × Fin w → F, propIndicator (∀ j, θ j = θ (coreArithmeticDef_2282 c j)) *
    MatrixLinearNs1182 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, propIndicator (∀ j, Y (j, .inl (.inl true)) = α κ j) * (mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c m (fun j q => σ (j, q)) κ Y *
        CoreArithmeticInjNs2 Y)

lemma core_arithmetic_eq_lem_15362 {Λ : Type} (sd : Λ → Bool) (r : Bool × CoreArithmeticNs1946 x w → Λ) : CutOutInWeight sd (x * w) fun z => IsCoreArithmeticEqPred2136 fun q
    => z (r q) := by
  refine ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun k : CoreArithmeticNs1946 x w => CutOutInWeight.core_arithmetic_eq_lem_10314 (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : CoreArithmeticNs1946 x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [IsCoreArithmeticEqPred2136, prod_eq_lem_438]

def coreArithmeticDef_60 (h : Bool) : coreArithmeticDef_230 J WittSubspaceNs754 x w ⊕ J × PolynomialRingsNs1658 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def tendstoCardNcardDef (h : Bool) (m : MatrixLinearNs2044 x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def sumDef_278 (m : J → MatrixLinearNs2044 x → F) (z : coreArithmeticDef_230 J WittSubspaceNs754 x w ⊕ J × PolynomialRingsNs1658 x w → F) (j : J) (θ : PolynomialRingsNs1248 x × Fin w → F) : ConvexMeasureNs1494
    :=
  val_exists_lem A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A PolynomialRingsNs2010 c} {π : J → J} {m : J → MatrixLinearNs2044 x → F}
lemma sum_eq_lem_2204 (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight (coreArithmeticDef_60 c h) (tendstoCardNcardDef h (m j) w) fun y => ∑ θ, sumDef_278 A c m y j θ := by
  refine (((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun q : PolynomialRingsNs1658 x w => CutOutInWeight.core_arithmetic_eq_lem_236 (sd := coreArithmeticDef_60 c h) (T := fun y => propIndicator (y (.inr (j,
      q)) = 0))
      (coreArithmeticDef_60 c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (core_arithmetic_eq_lem_15362 (coreArithmeticDef_60 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [tendstoCardNcardDef, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [sumDef_278, val_exists_lem, a, z, prod_eq_lem_438, funext_iff]
    · intro θ n
      simp only [sumDef_278, val_exists_lem, if_neg a, z]
      rw [core_arithmetic_eq_zero_lem_742 fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma sum_eq_lem_706 (h0 : CombinatoricsGraphNs858 A) (h2 : IsSumProdEqPred2 A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight (coreArithmeticDef_60 c h) (tendstoCardNcardDef h (m j) w + tendstoCardNcardDef h (m j') w) fun y => ∑ θ, sumDef_278 A c m y j θ * sumDef_278 A
            c m y j' θ := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).core_arithmetic_eq_lem_22754 (h_step_hyp_1342 := coreArithmeticDef_60 c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (core_arithmetic_eq_lem_15362 (coreArithmeticDef_60 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [coreArithmeticDef_60, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844]
  · rw [← e]; simp only [tendstoCardNcardDef]; linarith
  · simp only [sumDef_278, val_exists_lem, if_pos linear_recurrence_eq_lem_486, if_pos linear_recurrence_eq_lem_500, if_pos linear_recurrence_eq_lem_320, if_neg linear_recurrence_eq_lem_844, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma sum_eq_lem_1580 (h3 : IsSumEqPred10 PolynomialRingsNs2010 γ) (h : Bool) (κ : combinatoricsGraphDef_198 x) (v : convexMeasureDef_100 fun j k => coreArithmeticDef_926 c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × combinatoricsGraphDef_322 (x + 1) → F) : CutOutInWeight (coreArithmeticDef_60 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + wittSubspaceDef_534 x w α else 0)
      fun y => ∑ Y, propIndicator (∀ j, Y (j, .inl (.inl true)) = α j) * (mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c m (fun j q => y (.inr (j,
          q))) κ Y * CoreArithmeticInjNs2 Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (coreArithmeticDef_926 c fun j => m j (.inr κ)) v α).core_arithmetic_eq_lem_22754 (h_step_hyp_1342 := coreArithmeticDef_60 c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [coreArithmeticDef_60, coreArithmeticDef_926, hκ]
  · rw [if_neg hκ]
    exact CutOutInWeight.core_arithmetic_eq_lem_236 false fun y y' hy => by
      simp only [mvpoly_poly_eq_lem_4, fun p : J × CoreArithmeticNs1946 κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [coreArithmeticDef_60, hκ])]

lemma core_arithmetic_le_of_sum_lem_38 (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, tendstoCardNcardDef h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (sum_eq_zero_lem_268 fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [sum_eq_lem_726, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [tendstoCardNcardDef, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma sum_eq_lem_1574 (h0 : CombinatoricsGraphNs858 A) (h2 : IsSumProdEqPred2 A) (h3 : IsSumEqPred10 PolynomialRingsNs2010 γ) (v : convexMeasureDef_100 c) (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (coreArithmeticDef_2282 c j)) (α : combinatoricsGraphDef_198 x → J × combinatoricsGraphDef_322 (x + 1) → F) (h : Bool) :
    CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, wittSubspaceDef_534 x w (α (h, κ))) (Core A PolynomialRingsNs2010 c m
          α) := by
  have core_arithmetic_eq_lem_15176 := core_arithmetic_iff_lem_406 c v
  have hP : ∀ j : {j // CoreArithmeticNs42 c j}, CutOutInWeight (coreArithmeticDef_60 c h)
      (tendstoCardNcardDef h (m j) w + if coreArithmeticDef_2282 c j.1 = j.1 then 0 else tendstoCardNcardDef h (m (coreArithmeticDef_2282 c j)) w)
      fun y => ∑ θ, sumDef_278 A c m y j θ * if coreArithmeticDef_2282 c j.1 = j.1 then 1 else sumDef_278 A c m y (coreArithmeticDef_2282 c j) θ
          :=
    fun j => if n : coreArithmeticDef_2282 c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using sum_eq_lem_2204 h (core_arithmetic_ne_lem_114 core_arithmetic_eq_lem_15176 n) ((z j).1 (core_arithmetic_ne_lem_114
          core_arithmetic_eq_lem_15176 n))
    else by simpa only [if_neg n] using sum_eq_lem_706 h0 h2 h (core_arithmetic_ne_lem_134 core_arithmetic_eq_lem_15176 n j.2) (e j)
  have ha := core_arithmetic_le_of_sum_lem_38 (m := m) (w := w) h fun j => (z j).2.1 h
  refine (CutOutInWeight.core_arithmetic_prop_lem_8 (sd := Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h)
    (fun q : J × PolynomialRingsNs1658 x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem hP).mul
      (CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun κ => sum_eq_lem_1580 h3 h κ ((core_arithmetic_iff_lem_512 (L := Unit) (b := fun j => m j (.inr κ)) core_arithmetic_eq_lem_15176 fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (computable_abs_exists_lem (core_arithmetic_iff_lem_964 core_arithmetic_eq_lem_15176) fun j => sumDef_278 A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (core_arithmetic_iff_lem_964 core_arithmetic_eq_lem_15176) fun j => tendstoCardNcardDef h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
