module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLe
import Proofs.CoreArithmetic.MatrixLinearNs584CoreArithmeticEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical MatrixLinearNs584
open Fintype (card)
noncomputable section

structure WittSubspaceNs122 (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev ComplexAnalyticNs18 (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X IsCoreArithmeticEqPred2670 : Type} {J z : ℕ}
def WittSubspaceNs122.IsCombinatoricsGraphIffPred (B : WittSubspaceNs122 X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def WittSubspaceNs122.term (B : WittSubspaceNs122 X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : ComplexAnalyticNs18 J z → ConvexMeasureNs1494 :=
  Sum.elim (fun j => (B.t j x : ConvexMeasureNs1494) * mono i (1, -B.h j)) fun o =>
    o.elim (propIndicator (I x)) fun d => mono i (B.IsCombinatoricsGraphIffPred lo hi d.1 d.2 x)
def WittSubspaceNs122.Spec (B : WittSubspaceNs122 X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (propIndicator (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_le_lem_948 {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem tensor_liouville_prop_lem_80 {I : X → Prop} {_ : DecidablePred I} {CoreArithmeticNs3170 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : DyadicSignedPlaquetteExpansion (fun x => if I x then 1 else 0) CoreArithmeticNs3170 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : WittSubspaceNs122 X J z, (∀ j, CoreArithmeticNs3170 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose IsConvexMeasureEqPred148 hE using fun x => convex_measure_eq_lem_3700 (abs_le_lem_948 (hx x).2.1 hz)
  choose derivDef_74 IsConvexMeasureExistsPred82 using fun x => convex_measure_eq_lem_3700 (hx x).2.2
  have h_exp_le_hyp_114 : ∀ x, ∑ k, ((IsConvexMeasureEqPred148 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((derivDef_74 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [IsConvexMeasureExistsPred82 x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (derivDef_74 x k) (IsConvexMeasureEqPred148 x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, h_exp_le_hyp_114, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, tensor_liouville_eq_lem_104]
  split_ifs with hI <;> simp [hI]

def polynomial_rings_dvd_of_mvpoly_poly_lem [Fintype IsCoreArithmeticEqPred2670] (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def MatrixLinearNs2364 [Fintype IsCoreArithmeticEqPred2670] (κ : ℕ) (s : tensorLiouvilleDef_140) (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 2 = 0 ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 ≤ κ ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 2 = 0 ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 ≤ κ ∧ κ < polynomial_rings_dvd_of_mvpoly_poly_lem st 1)
      ((∀ b j, st b ≠ .inl j) ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 1 = 0 ∧ κ < polynomial_rings_dvd_of_mvpoly_poly_lem st 0)
def WittSubspaceNs122.abs_sum_exists_of_deg_lem [Fintype IsCoreArithmeticEqPred2670] (B : WittSubspaceNs122 X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : IsCoreArithmeticEqPred2670 → X) (s : tensorLiouvilleDef_140) : ConvexMeasureNs1494 :=
  ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator (MatrixLinearNs2364 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def IsTensorLiouvilleExistsPred56 (c : Fin 3) (s : ComplexAnalyticNs18 J z) : Prop := ∃ k, s = .inr (some (c, k))
private def IsTensorLiouvilleNePred (s : ComplexAnalyticNs18 J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ IsTensorLiouvilleExistsPred56 1 s
private def IsTensorLiouvilleNePred2 (s : ComplexAnalyticNs18 J z) : Prop := s ≠ .inr none ∧ ¬ IsTensorLiouvilleExistsPred56 2 s

section values
variable {B : WittSubspaceNs122 X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def WittSubspaceNs122.tendstoDef (B : WittSubspaceNs122 X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma tensor_liouville_eq_lem_304 (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [WittSubspaceNs122.term, matrix_linear_prop_lem_644, coeff_eq_lem_284, tensor_liouville_iff_lem_74, mul_comm]
private lemma tensor_liouville_eq_lem_84 (x : X) : ev (B.term lo hi i I x (.inr none)) = propIndicator (I x) := prod_mem_lem_46 _
private lemma tensor_liouville_eq_lem_42 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [WittSubspaceNs122.term, WittSubspaceNs122.IsCombinatoricsGraphIffPred, coeff_eq_lem_284]
private lemma tensor_liouville_eq_lem_368 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact coeff_eq_lem_284 _
private lemma tensor_liouville_eq_lem_542 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [WittSubspaceNs122.term, WittSubspaceNs122.IsCombinatoricsGraphIffPred, coeff_eq_lem_284]

private lemma sum_eq_lem_286 (f : ComplexAnalyticNs18 J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_eq_lem_2136 (x : X) (v : Bool) :
    ∑ s, propIndicator (v = decide (IsTensorLiouvilleExistsPred56 0 s)) * (propIndicator (IsTensorLiouvilleNePred s) * ev (B.term lo hi i I x s)) =
      cond v (B.tendstoDef lo x) (propIndicator (I x) - B.tendstoDef lo x) := by
  rw [sum_eq_lem_286]
  simp only [tensor_liouville_eq_lem_304, tensor_liouville_eq_lem_84, tensor_liouville_eq_lem_42, tensor_liouville_eq_lem_368, tensor_liouville_eq_lem_542]
  cases v <;> simp [IsTensorLiouvilleExistsPred56, IsTensorLiouvilleNePred, WittSubspaceNs122.tendstoDef, sub_eq_add_neg]

private lemma sum_eq_lem_2348 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, propIndicator (v = decide (IsTensorLiouvilleExistsPred56 0 s)) * (propIndicator (IsTensorLiouvilleNePred2 s) * ev (B.term lo hi i I x s)) =
      cond v (B.tendstoDef lo x) (propIndicator (I x) - B.tendstoDef lo x) := by
  rw [sum_eq_lem_286, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [tensor_liouville_eq_lem_304, tensor_liouville_eq_lem_84, tensor_liouville_eq_lem_42, tensor_liouville_eq_lem_368, tensor_liouville_eq_lem_542]
  cases v <;> simp [IsTensorLiouvilleExistsPred56, IsTensorLiouvilleNePred2, WittSubspaceNs122.tendstoDef]

private lemma tensor_liouville_eq_lem_590 (x : X) {s : ComplexAnalyticNs18 J z} (hs : IsTensorLiouvilleExistsPred56 1 s) : IsTensorLiouvilleExistsPred12 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [tensor_liouville_eq_lem_368, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma tensor_liouville_prop_lem_50 (h : B.Spec lo hi acc I) (x : X) (s : ComplexAnalyticNs18 J z) :
    IsTensorLiouvilleExistsPred12 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), IsTensorLiouvilleExistsPred12 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    core_arithmetic_eq_lem_19468 ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact core_arithmetic_eq_lem_19468 ⟨_, tensor_liouville_eq_lem_304 x j⟩ (h.1 j).1
  · exact tensor_liouville_eq_lem_84 (B := B) x ▸ core_arithmetic_eq_lem_19468 (sum_mem_lem_384 _) (by omega)
  · fin_cases c
    · exact tensor_liouville_eq_lem_42 (B := B) x k ▸ hE k
    · exact core_arithmetic_eq_lem_19468 (tensor_liouville_eq_lem_590 x ⟨k, rfl⟩) (by omega)
    · simpa [tensor_liouville_eq_lem_542] using core_arithmetic_eq_lem_18522 core_arithmetic_eq_lem_19810 (hE k)

private lemma abs_sum_prod_eq_lem (x : X) (s : ComplexAnalyticNs18 J z) : WittSubspaceNs1200 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (WittSubspaceNs1200.combinatorics_graph_eq_lem_22 _).mul (supp_le_lem_18 _ le_rfl i.lt_succ_self)
  · exact (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  · exact supp_le_lem_18 _ le_rfl i.lt_succ_self

variable [Fintype IsCoreArithmeticEqPred2670] {κ : ℕ}

private lemma prod_prop_of_sum_lem_10 (x : IsCoreArithmeticEqPred2670 → X) (s : tensorLiouvilleDef_140) : ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) =
    ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator (MatrixLinearNs2364 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (sum_mem_lem_56 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, matrix_linear_prop_lem_644, prod_mem_lem_46, prod_eq_lem_182])

private lemma abs_sum_prod_eq_lem_4 (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) (c : Fin 3) : polynomial_rings_dvd_of_mvpoly_poly_lem st c = #{b | IsTensorLiouvilleExistsPred56 c (st b)} := by
  unfold polynomial_rings_dvd_of_mvpoly_poly_lem IsTensorLiouvilleExistsPred56
  congr

private lemma abs_sum_prod_eq_lem_6 (w : ℕ → Prop) (L : ComplexAnalyticNs18 J z → Prop) (g : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z → ℚ) :
    ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator ((∀ b, L (st b)) ∧ w (polynomial_rings_dvd_of_mvpoly_poly_lem st 0)) * ∏ b, g b (st b) =
      ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (w #{b | S b = true}) *
        ∏ b, ∑ s, propIndicator (S b = decide (IsTensorLiouvilleExistsPred56 0 s)) * (propIndicator (L s) * g b s) := by
  simp only [← sum_prod_eq_lem_138, prod_mul_distrib, prod_eq_lem_438, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (propIndicator (w _) : ℚ), sum_exists_lem_338, decide_eq_true_eq]
  rw [← tensor_liouville_eq_zero_lem_10, mul_assoc, abs_sum_prod_eq_lem_4]

private lemma abs_sum_prod_iff_lem {st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z} {c : Fin 3} : polynomial_rings_dvd_of_mvpoly_poly_lem st c = 0 ↔ ∀ b, ¬ IsTensorLiouvilleExistsPred56 c (st b) := by
  simp [polynomial_rings_dvd_of_mvpoly_poly_lem, IsTensorLiouvilleExistsPred56]

private lemma abs_prod_lt_of_sum_lem (x : IsCoreArithmeticEqPred2670 → X) : ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some false)) =
    ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)) := by
  simp only [← sum_eq_lem_2136 (hi := hi) (i := i)]
  rw [prod_prop_of_sum_lem_10, ← abs_sum_prod_eq_lem_6 (κ < ·) IsTensorLiouvilleNePred fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 ?_)
  simp only [MatrixLinearNs2364, Option.elim, Bool.cond_false, abs_sum_prod_iff_lem, IsTensorLiouvilleNePred, forall_and, and_assoc]

private lemma abs_prod_le_of_sum_lem_6 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x none) + ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some true)) =
    ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)) := by
  simp only [← sum_eq_lem_2348 (i := i) h]
  rw [prod_prop_of_sum_lem_10, prod_prop_of_sum_lem_10, ← abs_sum_prod_eq_lem_6 (· ≤ κ) IsTensorLiouvilleNePred2 fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [MatrixLinearNs2364, Option.elim, Bool.cond_true, abs_sum_prod_iff_lem, IsTensorLiouvilleNePred2, forall_and, and_assoc, ← not_le]
  by_cases h1 : polynomial_rings_dvd_of_mvpoly_poly_lem st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_eq_lem_1282 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    ∑ s, ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) = propIndicator (∀ b, I (x b)) := by
  rw [sum_eq_lem_84, ← add_assoc, abs_prod_le_of_sum_lem_6 h, abs_prod_lt_of_sum_lem, ← sum_add_distrib]
  have matrix_linear_le_lem_796 : ∀ n : ℕ, (propIndicator (n ≤ κ) + propIndicator (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, matrix_linear_le_lem_796, one_mul]
  rw [sum_prod_eq_lem_138 fun b v => cond v (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)), ← prod_eq_lem_438]
  simp

private lemma abs_le_lem_1326 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    |ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some false))| ≤ 2 ^ (2 * card IsCoreArithmeticEqPred2670) / 2 ^ (acc * κ) := by
  let g : IsCoreArithmeticEqPred2670 → tensorLiouvilleDef_140 → ℚ := fun b s => s.elim (propIndicator (I (x b)) - B.tendstoDef lo (x b)) fun c => cond c 0 (B.tendstoDef lo (x b))
  have hg : ∀ b, ∑ t, g b t = propIndicator (I (x b)) := fun b => by simp [g]
  have hS := sum_prod_prop_lem (fun S => propIndicator (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [abs_prod_lt_of_sum_lem]
  refine (hS.symm ▸ abs_prod_le_of_sum_lem_4 g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma tensor_liouville_prop_lem_62 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) (s : tensorLiouvilleDef_140) {n : ℕ}
    (hn : ∀ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, MatrixLinearNs2364 κ s st → n ≤ polynomial_rings_dvd_of_mvpoly_poly_lem st 1) :
    IsTensorLiouvilleExistsPred12 (hi * n - lo * card IsCoreArithmeticEqPred2670) (ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s)) := by
  rw [prod_prop_of_sum_lem_10]
  refine sum_prod_mem_lem_40 fun st _ => ?_
  by_cases hst : MatrixLinearNs2364 κ s st
  swap
  · rw [core_arithmetic_eq_zero_lem_742 hst, zero_mul]
    exact core_arithmetic_eq_lem_19810
  have hfac : ∀ b, IsTensorLiouvilleExistsPred12 ((if IsTensorLiouvilleExistsPred56 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact core_arithmetic_eq_lem_19468 (tensor_liouville_eq_lem_590 _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ tensor_liouville_prop_lem_50 h _ _
  rw [core_arithmetic_eq_zero_lem_194 hst, one_mul]
  refine core_arithmetic_eq_lem_19468 (sum_prod_mem_lem_64 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact abs_sum_prod_eq_lem_4 st 1 ▸ hn st hst
end values

theorem tensor_liouville_prop_lem_98 [Fintype IsCoreArithmeticEqPred2670] {B : WittSubspaceNs122 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : TensorLiouvilleNs32} (h1 : p.e + 2 * card IsCoreArithmeticEqPred2670 ≤ acc * κ) (h2 : lo * card IsCoreArithmeticEqPred2670 ≤ p.b) (h3 : p.ζ + lo * card IsCoreArithmeticEqPred2670 ≤ hi * κ)
    (x : IsCoreArithmeticEqPred2670 → X) (h4 : ∀ s, norm_integral_eq_of_measurable_lem D (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) ≤ 2 ^ p.m) :
    CoreArithmeticNs1322 D i p (∀ b, I (x b)) (B.abs_sum_exists_of_deg_lem lo hi i κ I x) where
  tensor_liouville_eq_lem _ := WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => abs_sum_prod_eq_lem _ _)
  sum := sum_eq_lem_1282 h x
  small := (abs_le_lem_1326 h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card IsCoreArithmeticEqPred2670 ≤ p.b := by exact_mod_cast h2
    exact core_arithmetic_eq_lem_19468 (tensor_liouville_prop_lem_62 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card IsCoreArithmeticEqPred2670 ≤ hi * κ := by exact_mod_cast h3
    exact core_arithmetic_eq_lem_19468 (tensor_liouville_prop_lem_62 h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end PlacedTensorLiouville.PlaquetteModels
