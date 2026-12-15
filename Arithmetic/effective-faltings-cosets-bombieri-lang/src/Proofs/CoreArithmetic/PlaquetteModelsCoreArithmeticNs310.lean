module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def CoreArithmeticNs310 (c : S → C) (v : S → ConvexMeasureNs1494) (n : A → C) (v' : A → ConvexMeasureNs1494) : Prop :=
  ∀ k, ∑ s, propIndicator (c s = k) * v s = ∑ a, propIndicator (n a = k) * v' a

namespace CoreArithmeticNs310
variable {c : S → C} {v : S → ConvexMeasureNs1494} {n : A → C} {v' : A → ConvexMeasureNs1494}

private lemma sum_mem_lem_1722 (G : C → ConvexMeasureNs1494) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, propIndicator (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [core_arithmetic_eq_zero_lem_742 hk.symm, zero_mul, mul_zero], core_arithmetic_eq_zero_lem_194 rfl,
    one_mul]

lemma mvpolyPolyIdealDef (h : CoreArithmeticNs310 c v n v') (G : C → ConvexMeasureNs1494) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_mem_lem_1722 G (T := univ.image c ∪ univ.image n) (by simp),
    sum_mem_lem_1722 G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma coreArithmeticDef_34 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → ConvexMeasureNs1494} {n : J → A → C}
    {v' : J → A → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs310 (c j) (v j) (n j) (v' j)) :
    CoreArithmeticNs310 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_eq_lem_438, ← prod_mul_distrib]
  rw [sum_prod_eq_lem_138 fun j s => propIndicator (c j s = k j) * v j s, sum_prod_eq_lem_138 fun j a => propIndicator (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end CoreArithmeticNs310
end

def absDef_506 {U : Type} [Fintype U] (st : U → tensorLiouvilleDef_140) (c : Bool) : ℕ := #{v | st v = some c}

def CoreArithmeticNs2704 (D i : ℕ) (p : TensorLiouvilleNs32) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : ConvexMeasureNs1494) (w' : A → ConvexMeasureNs1494)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → ConvexMeasureNs1494) (I : Y → U → Prop) (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494),
    (∀ y, WittSubspaceNs1200 0 i (L y)) ∧ ∑ y, norm_integral_eq_of_measurable_lem D (L y) ≤ 2 ^ m ∧ (∀ y v, CoreArithmeticNs1322 D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, propIndicator (I y v) ∧
    ∀ G : (Bool → ℕ) → ConvexMeasureNs1494, ∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, G (absDef_506 st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma core_arithmetic_eq_lem_6520 (e : U' ≃ U) (st : U → tensorLiouvilleDef_140) : absDef_506 (fun v => st (e v)) = absDef_506 st := by
  funext c
  simp only [absDef_506, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma sum_eq_lem_430 (st : U → tensorLiouvilleDef_140) : absDef_506 (Sum.elim st fun _ : U' => none) = absDef_506 st := by
  funext c
  simp only [absDef_506, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma sum_prod_eq_lem_182 (st : J × U → tensorLiouvilleDef_140) : absDef_506 st = ∑ j, absDef_506 fun v => st (j, v) := by
  funext c
  simp only [absDef_506, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma prod_prop_of_sum_lem_36 (L : Y → ConvexMeasureNs1494) (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (G : (Bool → ℕ) → ConvexMeasureNs1494) :
    ∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, G (absDef_506 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → tensorLiouvilleDef_140), G (absDef_506 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace CoreArithmeticNs2704
variable {D i u m m' : ℕ} {p : TensorLiouvilleNs32} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : ConvexMeasureNs1494} {w' : A → ConvexMeasureNs1494} {n : A → Bool → ℕ}

lemma rename (h : CoreArithmeticNs2704 D i p U m w w' n) (e : U' ≃ U) : CoreArithmeticNs2704 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => propIndicator (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← core_arithmetic_eq_lem_6520 e, ← e.prod_comp]
    simp

lemma IsWittSubspaceLtPred2 (h : CoreArithmeticNs2704 D i p U m w w' n) (U' : Type) [Fintype U'] : CoreArithmeticNs2704 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => propIndicator (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, CoreArithmeticNs1322.core_arithmetic_eq_lem_36 p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_eq_lem_2580]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_eq_lem_438, ← funext_iff, ← mul_assoc,
      mul_comm _ (propIndicator _)]
    simp only [mul_assoc]
    rw [sum_exists_lem_338 (fun _ => none) fun st' : U' → tensorLiouvilleDef_140 => G (absDef_506 (Sum.elim st st')) * ∏ v, g y v (st v),
      sum_eq_lem_430]

lemma fin (h : CoreArithmeticNs2704 D i p U m w w' n) (hu : card U ≤ u) : CoreArithmeticNs2704 D i p (Fin u) m w w' n :=
  (h.IsWittSubspaceLtPred2 (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma sum_prod_mem_of_mvpoly_poly_lem {w : J → ConvexMeasureNs1494} {w' : J → A → ConvexMeasureNs1494} {n : J → A → Bool → ℕ} (h : ∀ j, CoreArithmeticNs2704 D i p U m (w j) (w' j) (n j)) :
    CoreArithmeticNs2704 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, norm_integral_eq_of_measurable_lem D (L j (y j)) := sum_le_sum fun y _ => abs_prod_le_lem_24 _ _
      _ = ∏ j, ∑ y, norm_integral_eq_of_measurable_lem D (L j y) := sum_prod_eq_lem_138 fun j y => norm_integral_eq_of_measurable_lem D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => convex_measure_eq_zero_lem_728 _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_prod_eq_lem_138, prod_mul_distrib, Fintype.prod_prod_type]
  · have h_prod_eq_hyp_4 j : CoreArithmeticNs310 (fun t : Y j × (U → tensorLiouvilleDef_140) => absDef_506 t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (prod_prop_of_sum_lem_36 (L j) (g j) fun c => propIndicator (c = k)).symm.trans (hG j fun c => propIndicator (c = k))
    rw [← (CoreArithmeticNs310.coreArithmeticDef_34 h_prod_eq_hyp_4).mvpolyPolyIdealDef fun k => G (∑ j, k j), prod_prop_of_sum_lem_36]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, sum_prod_eq_lem_182 t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma sum_eq_lem_44 {w : B → ConvexMeasureNs1494} {w' : B → A → ConvexMeasureNs1494} {n : B → A → Bool → ℕ} (h : ∀ b, CoreArithmeticNs2704 D i p U m (w b) (w' b) (n b))
    (M : B → ConvexMeasureNs1494) (he : ∀ b, WittSubspaceNs1200 0 i (M b)) (hM : ∑ b, norm_integral_eq_of_measurable_lem D (M b) ≤ 2 ^ m') :
    CoreArithmeticNs2704 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, norm_integral_eq_of_measurable_lem D (M y.1) * norm_integral_eq_of_measurable_lem D (L y.1 y.2) := sum_le_sum fun y _ => card_le_of_matrix_lem_6
      _ = ∑ b, norm_integral_eq_of_measurable_lem D (M b) * ∑ y, norm_integral_eq_of_measurable_lem D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, norm_integral_eq_of_measurable_lem D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (convex_measure_eq_zero_lem_728 _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end CoreArithmeticNs2704

end
end PlacedTensorLiouville.PlaquetteModels
