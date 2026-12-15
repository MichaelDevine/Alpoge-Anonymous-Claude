module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J WittSubspaceNs754 T T' : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T] [Fintype T']
  {A : CoreArithmeticNs2606 x w} (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

def IsCoreArithmeticNeZeroPred32 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ WittSubspaceNs754) → F), convexMeasureDef_100 (fun j k => c (j, k)) →
  ∀ z y, PolynomialRingsNs2010 κ (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * absDef_510 y b

lemma core_arithmetic_le_lem_3698 {c : J → Bool ⊕ WittSubspaceNs754 → F} {π : J → J} (h : MatrixLinearNs92 c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => core_arithmetic_iff_lem_12.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {PolynomialRingsNs2010} {c : J → Bool ⊕ WittSubspaceNs754 → F} {m : J → MatrixLinearNs2044 x → F} {Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F} {f₁ f₂ : Bool × CoreArithmeticNs2402 J x → F}
lemma CoreArithmeticNs1740.sum_le_lem_956 (h : CoreArithmeticNs1740 PolynomialRingsNs2010 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, core_arithmetic_eq_lem_15176 (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [core_arithmetic_eq_lem_15176, h.one, core_arithmetic_eq_lem_10922, mul_sum]
    rw [sum_eq_zero_lem_268 fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => core_arithmetic_le_lem_3698 (core_arithmetic_iff_lem_406 c h.matrix_det_le_of_prod_lem_2) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← sum_eq_zero_lem_268 fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma CoreArithmeticNs1740.sum_le_lem_932 (h5 : IsCoreArithmeticNeZeroPred32 PolynomialRingsNs2010) (h : CoreArithmeticNs1740 PolynomialRingsNs2010 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, sum_iff_lem_62, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (core_arithmetic_iff_lem_268 (L := Unit) (core_arithmetic_iff_lem_406 c h.matrix_det_le_of_prod_lem_2) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [sum_eq_lem_726, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma sum_eq_lem_914 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : wt (fun j => core_arithmetic_le_lem_14 measurableDef_2 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [sum_eq_lem_1000, sum_eq_lem_694, sum_eq_lem_694, Fintype.sum_option]
  rfl

lemma sum_le_lem_1294 (h1 : CombinatoricsGraphNs422 A) (h5 : IsCoreArithmeticNeZeroPred32 PolynomialRingsNs2010) {N : ℕ} (hN : card J ≤ N) {z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F}
    (h : matrixDef_200 A PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, wittSubspaceDef_534 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => core_arithmetic_le_lem_14 measurableDef_2 em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := core_arithmetic_eq_lem_23630 PolynomialRingsNs2010 measurableDef_2 em e h1 h
  have mvpoly_poly_eq_lem_1986 := L.sum_le_lem_956
  have polynomial_rings_eq_lem_4406 := L.sum_le_lem_932 h5
  have polynomial_rings_eq_lem_3516 := core_arithmetic_le_lem_4040 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have polynomial_rings_exists_lem_690 : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [sum_eq_lem_914, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    wittSubspaceDef_534 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), polynomial_rings_exists_lem_690, sum_add_distrib (M := ℕ)]
  simp only [wittSubspaceDef_534, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 hN
  push_cast
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 polynomial_rings_lt_lem_158, mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_3516 polynomial_rings_lt_lem_158, mul_le_mul_of_nonneg_right hN polynomial_rings_lt_lem_158,
    mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
