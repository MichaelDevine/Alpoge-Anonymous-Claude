module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLePart2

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
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [core_arithmetic_eq_zero_lem_194 rfl, one_mul]
  · intro k _ hk
    rw [core_arithmetic_eq_zero_lem_742 (Ne.symm hk), zero_mul, mul_zero]

lemma mvpolyPolyIdealDef (h : CoreArithmeticNs310 c v n v') (G : C → ConvexMeasureNs1494) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_mem_lem_1722 G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_mem_lem_1722 (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma coreArithmeticDef_34 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → ConvexMeasureNs1494} {n : J → A → C}
    {v' : J → A → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs310 (c j) (v j) (n j) (v' j)) :
    CoreArithmeticNs310 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (propIndicator ((fun j => c j (s j)) = k) : ConvexMeasureNs1494) * ∏ j, v j (s j) =
      ∏ j, propIndicator (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, prod_eq_lem_438, core_arithmetic_eq_lem_7614 funext_iff]
  have e2 : ∀ a : J → A, (propIndicator ((fun j => n j (a j)) = k) : ConvexMeasureNs1494) * ∏ j, v' j (a j) =
      ∏ j, propIndicator (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, prod_eq_lem_438, core_arithmetic_eq_lem_7614 funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sum_prod_eq_lem_138 (fun j x => (propIndicator (c j x = k j) : ConvexMeasureNs1494) * v j x),
    sum_prod_eq_lem_138 (X := fun _ => A) (fun j x => (propIndicator (n j x = k j) : ConvexMeasureNs1494) * v' j x)]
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
  funext b
  simp only [absDef_506, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma sum_eq_lem_430 (st : U → tensorLiouvilleDef_140) : absDef_506 (Sum.elim st fun _ : U' => none) = absDef_506 st := by
  funext b
  simp only [absDef_506, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma sum_prod_eq_lem_182 (st : J × U → tensorLiouvilleDef_140) : absDef_506 st = ∑ j, absDef_506 fun v => st (j, v) := by
  funext b
  simp only [absDef_506, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma prod_prop_of_sum_lem_36 (L : Y → ConvexMeasureNs1494) (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (G : (Bool → ℕ) → ConvexMeasureNs1494) :
    ∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, G (absDef_506 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → tensorLiouvilleDef_140), G (absDef_506 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace CoreArithmeticNs2704
variable {D i u m m' : ℕ} {p : TensorLiouvilleNs32} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : ConvexMeasureNs1494} {w' : A → ConvexMeasureNs1494} {n : A → Bool → ℕ}

lemma rename (h : CoreArithmeticNs2704 D i p U m w w' n) (e : U' ≃ U) : CoreArithmeticNs2704 D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (propIndicator (I y v) : ConvexMeasureNs1494)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl tensorLiouvilleDef_140)) _ _ fun st => ?_
    show _ = G (absDef_506 fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [core_arithmetic_eq_lem_6520 e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma IsWittSubspaceLtPred2 (h : CoreArithmeticNs2704 D i p U m w w' n) (U' : Type) [Fintype U'] : CoreArithmeticNs2704 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => propIndicator (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact CoreArithmeticNs1322.core_arithmetic_eq_lem_36 p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [sum_eq_lem_2580]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → tensorLiouvilleDef_140,
        G (absDef_506 (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : tensorLiouvilleDef_140) => (propIndicator (x = none) : ConvexMeasureNs1494)) v (Sum.elim s t v)
          = propIndicator (t = fun _ => none) * (G (absDef_506 (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prod_eq_lem_438, core_arithmetic_eq_lem_7614 (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [sum_exists_lem_338, sum_eq_lem_430]

lemma fin (h : CoreArithmeticNs2704 D i p U m w w' n) (hu : card U ≤ u) : CoreArithmeticNs2704 D i p (Fin u) m w w' n := by
  exact (h.IsWittSubspaceLtPred2 (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma sum_prod_mem_of_mvpoly_poly_lem {w : J → ConvexMeasureNs1494} {w' : J → A → ConvexMeasureNs1494} {n : J → A → Bool → ℕ} (h : ∀ j, CoreArithmeticNs2704 D i p U m (w j) (w' j) (n j)) :
    CoreArithmeticNs2704 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), norm_integral_eq_of_measurable_lem D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, norm_integral_eq_of_measurable_lem D (L j (y j)) :=
          sum_le_sum fun y _ => abs_prod_le_lem_24 _ _
      _ = ∏ j, ∑ y, norm_integral_eq_of_measurable_lem D (L j y) := sum_prod_eq_lem_138 fun j y => norm_integral_eq_of_measurable_lem D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => convex_measure_eq_zero_lem_728 _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sum_prod_eq_lem_138 fun j y => L j y * ∏ v, (propIndicator (I j y v) : ConvexMeasureNs1494)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, CoreArithmeticNs310 (fun t : Y j × (U → tensorLiouvilleDef_140) => absDef_506 t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => propIndicator (x = k)
      rw [prod_prop_of_sum_lem_36 (L j) (g j) fun x => propIndicator (x = k)] at hk
      exact hk
    have core_arithmetic_exists_lem_718 := (CoreArithmeticNs310.coreArithmeticDef_34 ht).mvpolyPolyIdealDef fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → tensorLiouvilleDef_140)) ≃ (∀ j, Y j) × (J × U → tensorLiouvilleDef_140) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [prod_prop_of_sum_lem_36]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans core_arithmetic_exists_lem_718
    show _ = G (absDef_506 fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [sum_prod_eq_lem_182, prod_mul_distrib, Fintype.prod_prod_type]

lemma sum_eq_lem_44 {w : B → ConvexMeasureNs1494} {w' : B → A → ConvexMeasureNs1494} {n : B → A → Bool → ℕ} (h : ∀ b, CoreArithmeticNs2704 D i p U m (w b) (w' b) (n b))
    (M : B → ConvexMeasureNs1494) (he : ∀ b, WittSubspaceNs1200 0 i (M b)) (hM : ∑ b, norm_integral_eq_of_measurable_lem D (M b) ≤ 2 ^ m') :
    CoreArithmeticNs2704 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), norm_integral_eq_of_measurable_lem D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), norm_integral_eq_of_measurable_lem D (M x.1) * norm_integral_eq_of_measurable_lem D (L x.1 x.2) :=
          sum_le_sum fun x _ => card_le_of_matrix_lem_6
      _ = ∑ b, norm_integral_eq_of_measurable_lem D (M b) * ∑ y, norm_integral_eq_of_measurable_lem D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, norm_integral_eq_of_measurable_lem D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (convex_measure_eq_zero_lem_728 _ _)
      _ = (∑ b, norm_integral_eq_of_measurable_lem D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → tensorLiouvilleDef_140, G (absDef_506 st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → tensorLiouvilleDef_140, G (absDef_506 st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end CoreArithmeticNs2704

end
end PlacedTensorLiouville.PlaquetteModels
