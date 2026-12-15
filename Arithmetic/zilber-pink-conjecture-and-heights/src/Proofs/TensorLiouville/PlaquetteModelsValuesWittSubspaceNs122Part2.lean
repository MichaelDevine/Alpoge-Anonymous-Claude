module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLePart2
import Proofs.CoreArithmetic.MatrixLinearNs584CoreArithmeticEqPart2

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
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem tensor_liouville_prop_lem_80 {I : X → Prop} {_ : DecidablePred I} {CoreArithmeticNs3170 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : DyadicSignedPlaquetteExpansion (fun x => if I x then 1 else 0) CoreArithmeticNs3170 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : WittSubspaceNs122 X J z, (∀ j, CoreArithmeticNs3170 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose IsConvexMeasureEqPred148 h_finrank_lt_hyp_2 using fun x => convex_measure_eq_lem_3700 (abs_le_lem_948 (h2 x).2.1 hz)
  choose derivDef_74 h_step_hyp_33460 using fun x => convex_measure_eq_lem_3700 (h2 x).2.2
  have artinGaloisDef_678 : ∀ x, ∑ k : Fin (z + 1), ((IsConvexMeasureEqPred148 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [h_finrank_lt_hyp_2 x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((derivDef_74 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [h_step_hyp_33460 x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (derivDef_74 x k) (IsConvexMeasureEqPred148 x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, artinGaloisDef_678, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [propIndicator, hx]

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
private lemma tensor_liouville_eq_lem_84 (x : X) : ev (B.term lo hi i I x (.inr none)) = propIndicator (I x) := by
  simp [WittSubspaceNs122.term, prod_mem_lem_46]
private lemma tensor_liouville_eq_lem_42 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [WittSubspaceNs122.term, WittSubspaceNs122.IsCombinatoricsGraphIffPred, coeff_eq_lem_284]
private lemma tensor_liouville_eq_lem_368 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [WittSubspaceNs122.term, WittSubspaceNs122.IsCombinatoricsGraphIffPred, coeff_eq_lem_284, ← zpow_natCast]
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
  cases v <;> simp [IsTensorLiouvilleExistsPred56, IsTensorLiouvilleNePred, WittSubspaceNs122.tendstoDef, propIndicator]
  ring

private lemma sum_eq_lem_2348 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, propIndicator (v = decide (IsTensorLiouvilleExistsPred56 0 s)) * (propIndicator (IsTensorLiouvilleNePred2 s) * ev (B.term lo hi i I x s)) =
      cond v (B.tendstoDef lo x) (propIndicator (I x) - B.tendstoDef lo x) := by
  rw [sum_eq_lem_286]
  simp only [tensor_liouville_eq_lem_304, tensor_liouville_eq_lem_84, tensor_liouville_eq_lem_42, tensor_liouville_eq_lem_368, tensor_liouville_eq_lem_542]
  cases v
  · have e := (h.2 x).1
    simp only [propIndicator] at e
    simp at e
    simp [IsTensorLiouvilleExistsPred56, IsTensorLiouvilleNePred2, WittSubspaceNs122.tendstoDef, propIndicator]
    linarith
  · simp [IsTensorLiouvilleExistsPred56, IsTensorLiouvilleNePred2, WittSubspaceNs122.tendstoDef, propIndicator]

private lemma tensor_liouville_eq_lem_590 (x : X) {s : ComplexAnalyticNs18 J z} (hs : IsTensorLiouvilleExistsPred56 1 s) : IsTensorLiouvilleExistsPred12 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [tensor_liouville_eq_lem_368]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma tensor_liouville_prop_lem_50 (h : B.Spec lo hi acc I) (x : X) (s : ComplexAnalyticNs18 J z) :
    IsTensorLiouvilleExistsPred12 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), IsTensorLiouvilleExistsPred12 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [tensor_liouville_eq_lem_304]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [tensor_liouville_eq_lem_84]; exact core_arithmetic_eq_lem_19468 (sum_mem_lem_384 _) (by simp)
  · fin_cases c
    · show IsTensorLiouvilleExistsPred12 _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (tensor_liouville_eq_lem_42 x k).symm ▸ hE k
    · show IsTensorLiouvilleExistsPred12 _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact core_arithmetic_eq_lem_19468 (tensor_liouville_eq_lem_590 x ⟨k, rfl⟩) (by omega)
    · show IsTensorLiouvilleExistsPred12 _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [tensor_liouville_eq_lem_542]
      have := core_arithmetic_eq_lem_18522 core_arithmetic_eq_lem_19810 (hE k)
      rwa [zero_sub] at this

private lemma abs_sum_prod_eq_lem (x : X) (s : ComplexAnalyticNs18 J z) : WittSubspaceNs1200 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (WittSubspaceNs1200.combinatorics_graph_eq_lem_22 _).mul (supp_le_lem_18 _ le_rfl (Nat.lt_succ_self i))
  · exact (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  · exact supp_le_lem_18 _ le_rfl (Nat.lt_succ_self i)

variable [Fintype IsCoreArithmeticEqPred2670] {κ : ℕ}

private lemma prod_prop_of_sum_lem_10 (x : IsCoreArithmeticEqPred2670 → X) (s : tensorLiouvilleDef_140) : ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) =
    ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator (MatrixLinearNs2364 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [WittSubspaceNs122.abs_sum_exists_of_deg_lem, ev, sum_mem_lem_56]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [matrix_linear_prop_lem_644, prod_mem_lem_46, prod_eq_lem_182]

private lemma abs_sum_prod_eq_lem_4 (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) (c : Fin 3) : polynomial_rings_dvd_of_mvpoly_poly_lem st c = #{b | IsTensorLiouvilleExistsPred56 c (st b)} := by
  unfold polynomial_rings_dvd_of_mvpoly_poly_lem IsTensorLiouvilleExistsPred56; convert rfl

private lemma abs_sum_prod_eq_lem_6 (w : ℕ → Prop) (L : ComplexAnalyticNs18 J z → Prop) (g : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z → ℚ) :
    ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator ((∀ b, L (st b)) ∧ w (polynomial_rings_dvd_of_mvpoly_poly_lem st 0)) * ∏ b, g b (st b) =
      ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (w #{b | S b = true}) *
        ∏ b, ∑ s, propIndicator (S b = decide (IsTensorLiouvilleExistsPred56 0 s)) * (propIndicator (L s) * g b s) := by
  simp_rw [← sum_prod_eq_lem_138, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prod_eq_lem_438]
  have e : ∀ S : IsCoreArithmeticEqPred2670 → Bool, (∀ b, S b = decide (IsTensorLiouvilleExistsPred56 0 (st b))) ↔ S = fun b => decide (IsTensorLiouvilleExistsPred56 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [core_arithmetic_eq_lem_7614 (e _), mul_left_comm _ (propIndicator (_ = _)), sum_exists_lem_338, ← mul_assoc, tensor_liouville_eq_zero_lem_10, abs_sum_prod_eq_lem_4]
  simp [and_comm]

private lemma abs_sum_prod_iff_lem {st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z} {c : Fin 3} : polynomial_rings_dvd_of_mvpoly_poly_lem st c = 0 ↔ ∀ b, ¬ IsTensorLiouvilleExistsPred56 c (st b) := by
  rw [abs_sum_prod_eq_lem_4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma abs_prod_lt_of_sum_lem (x : IsCoreArithmeticEqPred2670 → X) : ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some false)) =
    ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)) := by
  rw [prod_prop_of_sum_lem_10]
  have e : ∀ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, MatrixLinearNs2364 κ (some false) st ↔ (∀ b, IsTensorLiouvilleNePred (st b)) ∧ κ < polynomial_rings_dvd_of_mvpoly_poly_lem st 0 := by
    intro st
    simp only [MatrixLinearNs2364, Option.elim_some, Bool.cond_false, IsTensorLiouvilleNePred, abs_sum_prod_iff_lem, forall_and, and_assoc]
  simp_rw [core_arithmetic_eq_lem_7614 (e _)]
  rw [abs_sum_prod_eq_lem_6 (κ < ·) IsTensorLiouvilleNePred fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_eq_lem_2136]

private lemma abs_prod_le_of_sum_lem_6 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x none) + ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some true)) =
    ∑ S : IsCoreArithmeticEqPred2670 → Bool, propIndicator (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)) := by
  rw [prod_prop_of_sum_lem_10, prod_prop_of_sum_lem_10, ← Finset.sum_add_distrib]
  have e : ∀ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, (propIndicator (MatrixLinearNs2364 κ none st) : ℚ) + propIndicator (MatrixLinearNs2364 κ (some true) st) =
      propIndicator ((∀ b, IsTensorLiouvilleNePred2 (st b)) ∧ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 ≤ κ) := by
    intro st
    by_cases hc : polynomial_rings_dvd_of_mvpoly_poly_lem st 1 ≤ κ
    · rw [core_arithmetic_eq_zero_lem_742 (p := MatrixLinearNs2364 κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact core_arithmetic_eq_lem_7614 (by simp [MatrixLinearNs2364, IsTensorLiouvilleNePred2, hc, abs_sum_prod_iff_lem, forall_and, and_assoc])
    · rw [core_arithmetic_eq_zero_lem_742 (p := MatrixLinearNs2364 κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact core_arithmetic_eq_lem_7614 (by simp [MatrixLinearNs2364, IsTensorLiouvilleNePred2, not_le.mp hc, abs_sum_prod_iff_lem, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [abs_sum_prod_eq_lem_6 (· ≤ κ) IsTensorLiouvilleNePred2 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_eq_lem_2348 h]

private lemma sum_eq_lem_1282 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    ∑ s, ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) = propIndicator (∀ b, I (x b)) := by
  rw [sum_eq_lem_84, ← add_assoc, abs_prod_le_of_sum_lem_6 h, abs_prod_lt_of_sum_lem, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (propIndicator (n ≤ κ) : ℚ) + propIndicator (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [propIndicator, hn, hn.not_gt]
    · simp [propIndicator, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_prod_eq_lem_138 (fun b v => cond v (B.tendstoDef lo (x b)) (propIndicator (I (x b)) - B.tendstoDef lo (x b)))]
  simp [prod_eq_lem_438]

private lemma abs_le_lem_1326 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) :
    |ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x (some false))| ≤ 2 ^ (2 * card IsCoreArithmeticEqPred2670) / 2 ^ (acc * κ) := by
  set g : IsCoreArithmeticEqPred2670 → tensorLiouvilleDef_140 → ℚ := fun b t => t.elim (propIndicator (I (x b)) - B.tendstoDef lo (x b)) fun c => cond c 0 (B.tendstoDef lo (x b))
  have hs : ∀ b, ∑ t, g b t = propIndicator (I (x b)) := fun b => by simp [g]
  have e := sum_prod_prop_lem (fun S : IsCoreArithmeticEqPred2670 → Bool => (propIndicator (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [abs_prod_lt_of_sum_lem]
  refine (congrArg abs e).symm.le.trans (abs_prod_le_of_sum_lem_4 g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold propIndicator; split_ifs <;> simp

private lemma tensor_liouville_prop_lem_62 (h : B.Spec lo hi acc I) (x : IsCoreArithmeticEqPred2670 → X) (s : tensorLiouvilleDef_140) {n : ℕ}
    (hn : ∀ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, MatrixLinearNs2364 κ s st → n ≤ polynomial_rings_dvd_of_mvpoly_poly_lem st 1) :
    IsTensorLiouvilleExistsPred12 (hi * n - lo * card IsCoreArithmeticEqPred2670) (ev (B.abs_sum_exists_of_deg_lem lo hi i κ I x s)) := by
  rw [prod_prop_of_sum_lem_10]
  refine sum_prod_mem_lem_40 fun st _ => ?_
  by_cases ha : MatrixLinearNs2364 κ s st
  · rw [core_arithmetic_eq_zero_lem_194 ha, one_mul]
    have hk : ∀ b, IsTensorLiouvilleExistsPred12 ((if IsTensorLiouvilleExistsPred56 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact core_arithmetic_eq_lem_19468 (tensor_liouville_eq_lem_590 _ hb) (by omega)
      · rw [zero_sub]; exact tensor_liouville_prop_lem_50 h _ _
    refine core_arithmetic_eq_lem_19468 (sum_prod_mem_lem_64 _ hk) ?_
    have hn' := hn st ha
    rw [abs_sum_prod_eq_lem_4] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | IsTensorLiouvilleExistsPred56 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [core_arithmetic_eq_zero_lem_742 ha, zero_mul]; exact core_arithmetic_eq_lem_19810
end values

theorem tensor_liouville_prop_lem_98 [Fintype IsCoreArithmeticEqPred2670] {B : WittSubspaceNs122 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : TensorLiouvilleNs32} (h1 : p.e + 2 * card IsCoreArithmeticEqPred2670 ≤ acc * κ) (h2 : lo * card IsCoreArithmeticEqPred2670 ≤ p.b) (h3 : p.ζ + lo * card IsCoreArithmeticEqPred2670 ≤ hi * κ)
    (x : IsCoreArithmeticEqPred2670 → X) (h4 : ∀ s, norm_integral_eq_of_measurable_lem D (B.abs_sum_exists_of_deg_lem lo hi i κ I x s) ≤ 2 ^ p.m) :
    CoreArithmeticNs1322 D i p (∀ b, I (x b)) (B.abs_sum_exists_of_deg_lem lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card IsCoreArithmeticEqPred2670 ≤ p.b := by exact_mod_cast h2
  have h_eq_hyp_9622 : (p.ζ : ℤ) + lo * card IsCoreArithmeticEqPred2670 ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun st _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun b _ => abs_sum_prod_eq_lem _ _),
    by rw [sum_eq_lem_1282 h x]; rfl, (abs_le_lem_1326 h x).trans ?_,
    core_arithmetic_eq_lem_19468 (tensor_liouville_prop_lem_62 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    core_arithmetic_eq_lem_19468 (tensor_liouville_prop_lem_62 h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end PlacedTensorLiouville.PlaquetteModels
