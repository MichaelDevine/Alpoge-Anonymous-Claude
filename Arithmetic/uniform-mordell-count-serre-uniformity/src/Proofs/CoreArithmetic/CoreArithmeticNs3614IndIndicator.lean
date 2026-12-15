module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614

open Classical in
def propIndicator (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem core_arithmetic_eq_zero_lem_194 (h : p) : propIndicator p = 1 := ite_eq_left h
theorem core_arithmetic_eq_zero_lem_742 (h : ¬p) : propIndicator p = 0 := ite_eq_right h
@[simp] theorem core_arithmetic_eq_zero_lem_910 : propIndicator True = 1 := core_arithmetic_eq_zero_lem_194 trivial
@[simp] theorem core_arithmetic_iff_lem_920 : propIndicator False = 0 := core_arithmetic_eq_zero_lem_742 id
theorem core_arithmetic_eq_lem_7614 (h : p ↔ q) : propIndicator p = propIndicator q := by rw [propext h]
theorem core_arithmetic_ne_zero_lem_600 [Decidable p] : propIndicator p = if p then 1 else 0 := by
  split_ifs with h
  exacts [core_arithmetic_eq_zero_lem_194 h, core_arithmetic_eq_zero_lem_742 h]
theorem core_arithmetic_eq_lem_4918 (h : propIndicator p ≠ 0) : p := by_contra fun hp => h (core_arithmetic_eq_zero_lem_742 hp)

theorem prod_eq_lem_524 : propIndicator (p ∧ q) = propIndicator p * propIndicator q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_eq_lem_438 {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, propIndicator (r i) = propIndicator (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [core_arithmetic_eq_zero_lem_194 h, prod_eq_one fun i _ => core_arithmetic_eq_zero_lem_194 (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [core_arithmetic_eq_zero_lem_742 h, prod_eq_zero (mem_univ i) (core_arithmetic_eq_zero_lem_742 hi)]

theorem sum_eq_lem_1458 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, propIndicator (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [core_arithmetic_eq_zero_lem_742 hi, zero_mul], core_arithmetic_eq_zero_lem_194 rfl, one_mul]

theorem sum_eq_lem_1806 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, propIndicator (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_eq_lem_1458]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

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
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_eq_lem_1458 (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.core_arithmetic_prop_lem_8 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.core_arithmetic_eq_lem_20506 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.core_arithmetic_eq_lem_13762 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = propIndicator (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.core_arithmetic_prop_lem_8 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_eq_lem_1458]

theorem Loc.core_arithmetic_prop_lem_1552 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = propIndicator (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have h_integral_hyp_50 : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * propIndicator (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_eq_lem_1458 (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← prod_eq_lem_524, mul_comm]
  congr 1
  refine core_arithmetic_eq_lem_7614 ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (h_integral_hyp_50 _ _ r)⟩
  rw [e]
  exact ⟨(h_integral_hyp_50 _ _ (hrep _)).symm, hrep _⟩

end loc

theorem core_arithmetic_prop_lem_2024 [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    TensorRestricts (mvpoly_poly_lin_indep_le_lem c' f') (mvpoly_poly_lin_indep_le_lem c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [tensorLiouvilleDef_120, mvpoly_poly_lin_indep_le_lem, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem core_arithmetic_eq_lem_5604 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorKronecker (mvpoly_poly_lin_indep_le_lem c f) (mvpoly_poly_lin_indep_le_lem c' f') =
      mvpoly_poly_lin_indep_le_lem (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [tensorKronecker, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem prod_eq_lem_188 {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    sum_eq_lem_390 (fun i => mvpoly_poly_lin_indep_le_lem (fun _ => 1) (f i)) =
      mvpoly_poly_lin_indep_le_lem (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [sum_eq_lem_390, mvpoly_poly_lin_indep_le_lem, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem abs_eq_zero_lem_252 (F : Flat) (y : P → EuclideanPlaneR2) (S : Finset P) : F.g (fun v : S => y v) = integralDef_36 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : integralDef_36 ∅ = 0 := le_antisymm (convex_measure_eq_zero_lem_936 0 ▸ abs_le_lem_514 (Set.empty_subset _) Bornology.isBounded_singleton)
      (abs_le_lem_2134 Bornology.isBounded_empty)
    rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.convex_measure_eq_lem_3028, convex_measure_eq_lem_5086, Set.image_eq_range]
    rfl

def IsLogNeZeroPred (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun _ : A => 1) fun p l x => propIndicator (p ∈ S → x = l)

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_216 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ IsLogNeZeroPred A S = c • core_arithmetic_prop_lem_1934 S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [IsLogNeZeroPred, mvpoly_poly_lin_indep_le_lem, core_arithmetic_prop_lem_1934]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [IsLogNeZeroPred, mvpoly_poly_lin_indep_le_lem, one_mul, prod_eq_lem_438, one_smul, core_arithmetic_prop_lem_1934, ← core_arithmetic_ne_zero_lem_600]
  rw [Fintype.sum_eq_single (x u) fun l hl => core_arithmetic_eq_zero_lem_742 fun h => hl (h u hu).symm]
  exact core_arithmetic_eq_lem_7614 ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem core_arithmetic_ne_zero_lem_768 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : IsLogNeZeroPred A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := core_arithmetic_ne_zero_lem_216 (A := A) S
  rw [h]
  exact smul_ne_zero hc (core_arithmetic_ne_zero_lem_664 S)

theorem log_card_eq_lem_48 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (IsLogNeZeroPred A S) y) = integralDef_36 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := core_arithmetic_ne_zero_lem_216 (A := A) S
  rw [h, F.smul hc, F.tensor_liouville_prop_lem_124, abs_eq_zero_lem_252]

omit [Fintype P] [DecidableEq P] in
def ConvexMeasureNs1208 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem core_arithmetic_prop_lem_2674 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (ConvexMeasureNs1208 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem core_arithmetic_eq_lem_6966 {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section core_arithmetic_eq_lem_23790
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def core_arithmetic_eq_lem_23790 : (P → ∀ n, L n) → ℚ := mvpoly_poly_lin_indep_le_lem (fun _ : ∀ n, L n => 1) fun p l x => propIndicator (ConvexMeasureNs1208 S p x l)

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_484 : core_arithmetic_eq_lem_23790 L S = sum_eq_lem_390 (X := fun n (_ : P) => L n) fun n => IsLogNeZeroPred (L n) (S n) := by
  simp only [IsLogNeZeroPred, prod_eq_lem_188, prod_eq_lem_438, core_arithmetic_eq_lem_23790, ConvexMeasureNs1208]

variable [∀ n, Nonempty (L n)]

theorem log_card_sum_ne_zero_lem_4 : core_arithmetic_eq_lem_23790 L S ≠ 0 := core_arithmetic_ne_zero_lem_484 L S ▸ core_arithmetic_ne_zero_lem_310 fun n => core_arithmetic_ne_zero_lem_768 (S n)

theorem log_card_sum_eq_lem_20 (F : Flat) (y : P → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_eq_lem_23790 L S) y) = ∑ n, integralDef_36 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [core_arithmetic_ne_zero_lem_484, F.sum_eq_lem_390 _ fun n => core_arithmetic_ne_zero_lem_768 (S n)]
  simp only [log_card_eq_lem_48]

end core_arithmetic_eq_lem_23790

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
