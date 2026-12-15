module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614

open Classical in
def propIndicator (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem core_arithmetic_eq_zero_lem_194 (h : p) : propIndicator p = 1 := if_pos h
theorem core_arithmetic_eq_zero_lem_742 (h : ¬p) : propIndicator p = 0 := if_neg h
@[simp] theorem core_arithmetic_eq_zero_lem_910 : propIndicator True = 1 := core_arithmetic_eq_zero_lem_194 trivial
@[simp] theorem core_arithmetic_iff_lem_920 : propIndicator False = 0 := core_arithmetic_eq_zero_lem_742 not_false
theorem core_arithmetic_eq_lem_7614 (h : p ↔ q) : propIndicator p = propIndicator q := congrArg propIndicator (propext h)
theorem core_arithmetic_ne_zero_lem_600 [Decidable p] : propIndicator p = if p then 1 else 0 := by
  by_cases h : p <;> simp [propIndicator, h]
theorem core_arithmetic_eq_lem_4918 (h : propIndicator p ≠ 0) : p := Classical.byContradiction fun hp => h (core_arithmetic_eq_zero_lem_742 hp)

theorem prod_eq_lem_524 : propIndicator (p ∧ q) = propIndicator p * propIndicator q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [propIndicator, hp, hq]

theorem prod_eq_lem_438 {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, propIndicator (r i) = propIndicator (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [propIndicator, prod_ite_zero, h]

theorem sum_eq_lem_1458 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, propIndicator (i = a) * g i = g a := by
  classical
  simp [propIndicator]

theorem sum_eq_lem_1806 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, propIndicator (a = i) * g i = g a := by
  classical
  simp [propIndicator]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def mvpoly_poly_lin_indep_le_lem (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.core_arithmetic_prop_lem_8 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, propIndicator (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sum_eq_lem_1458]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.core_arithmetic_prop_lem_8 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.core_arithmetic_eq_lem_20506 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.core_arithmetic_eq_lem_13762 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = propIndicator (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.core_arithmetic_prop_lem_8 G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sum_eq_lem_1458 (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.core_arithmetic_prop_lem_1552 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = propIndicator (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * propIndicator (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← prod_eq_lem_524, fun y => core_arithmetic_eq_lem_7614 (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sum_eq_lem_1458 _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem core_arithmetic_prop_lem_2024 [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    TensorRestricts (mvpoly_poly_lin_indep_le_lem c' f') (mvpoly_poly_lin_indep_le_lem c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [tensorLiouvilleDef_120, mvpoly_poly_lin_indep_le_lem, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem core_arithmetic_eq_lem_5604 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorKronecker (mvpoly_poly_lin_indep_le_lem c f) (mvpoly_poly_lin_indep_le_lem c' f') =
      mvpoly_poly_lin_indep_le_lem (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [tensorKronecker, mvpoly_poly_lin_indep_le_lem, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem prod_eq_lem_188 {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    sum_eq_lem_390 (fun i => mvpoly_poly_lin_indep_le_lem (fun _ => 1) (f i)) =
      mvpoly_poly_lin_indep_le_lem (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [sum_eq_lem_390, mvpoly_poly_lin_indep_le_lem, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem abs_eq_zero_lem_252 (F : Flat) (y : P → EuclideanPlaneR2) (S : Finset P) :
    F.g (fun v : S => y v) = integralDef_36 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (abs_le_lem_2134 Bornology.isBounded_empty)
        ((abs_le_lem_514 (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (convex_measure_eq_zero_lem_936 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.convex_measure_eq_lem_3028, convex_measure_eq_lem_5086]
    congr 1; ext; simp

def IsLogNeZeroPred (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun _ : A => 1) fun p l x => propIndicator (p ∈ S → x = l)

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_216 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ IsLogNeZeroPred A S = c • core_arithmetic_prop_lem_1934 S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [IsLogNeZeroPred, mvpoly_poly_lin_indep_le_lem, core_arithmetic_prop_lem_1934]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [IsLogNeZeroPred, mvpoly_poly_lin_indep_le_lem, one_mul, prod_eq_lem_438, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => core_arithmetic_eq_zero_lem_742 fun h => hl (h u hu).symm]
    exact (core_arithmetic_eq_lem_7614 ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans core_arithmetic_ne_zero_lem_600

theorem core_arithmetic_ne_zero_lem_768 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : IsLogNeZeroPred A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := core_arithmetic_ne_zero_lem_216 (A := A) S
  rw [h]; exact smul_ne_zero hc (core_arithmetic_ne_zero_lem_664 _)

theorem log_card_eq_lem_48 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (IsLogNeZeroPred A S) y) = integralDef_36 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := core_arithmetic_ne_zero_lem_216 (A := A) S
  rw [h, F.smul hc, F.tensor_liouville_prop_lem_124, abs_eq_zero_lem_252]

omit [Fintype P] [DecidableEq P] in
def ConvexMeasureNs1208 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem core_arithmetic_prop_lem_2674 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (ConvexMeasureNs1208 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem core_arithmetic_eq_lem_6966 {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section core_arithmetic_eq_lem_23790
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def core_arithmetic_eq_lem_23790 : (P → ∀ n, L n) → ℚ := mvpoly_poly_lin_indep_le_lem (fun _ : ∀ n, L n => 1) fun p l x => propIndicator (ConvexMeasureNs1208 S p x l)

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_484 : core_arithmetic_eq_lem_23790 L S = sum_eq_lem_390 (X := fun n (_ : P) => L n) fun n => IsLogNeZeroPred (L n) (S n) := by
  refine Eq.trans ?_ (prod_eq_lem_188 fun n p (l x : L n) => propIndicator (p ∈ S n → x = l)).symm
  simp only [core_arithmetic_eq_lem_23790, ConvexMeasureNs1208, prod_eq_lem_438]

variable [∀ n, Nonempty (L n)]

theorem log_card_sum_ne_zero_lem_4 : core_arithmetic_eq_lem_23790 L S ≠ 0 := by
  rw [core_arithmetic_ne_zero_lem_484]; exact core_arithmetic_ne_zero_lem_310 fun n => core_arithmetic_ne_zero_lem_768 (S n)

theorem log_card_sum_eq_lem_20 (F : Flat) (y : P → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_eq_lem_23790 L S) y) = ∑ n, integralDef_36 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [core_arithmetic_ne_zero_lem_484, F.sum_eq_lem_390]
  · exact sum_congr rfl fun n _ => log_card_eq_lem_48 F (S n) y
  · exact fun n => core_arithmetic_ne_zero_lem_768 (S n)

end core_arithmetic_eq_lem_23790

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
