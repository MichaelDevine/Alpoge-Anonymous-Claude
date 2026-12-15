module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticExistsPart2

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
  {A : CoreArithmeticNs2606 x w} (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w)
  (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

def IsCoreArithmeticNeZeroPred32 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ WittSubspaceNs754) → F), convexMeasureDef_100 (fun j k => c (j, k)) →
  ∀ z y, PolynomialRingsNs2010 κ (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * absDef_510 y b

lemma core_arithmetic_le_lem_3698 {c : J → Bool ⊕ WittSubspaceNs754 → F} {π : J → J} (h : MatrixLinearNs92 c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {PolynomialRingsNs2010} {c : J → Bool ⊕ WittSubspaceNs754 → F} {m : J → MatrixLinearNs2044 x → F} {Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F}
  {f₁ f₂ : Bool × CoreArithmeticNs2402 J x → F}
lemma CoreArithmeticNs1740.sum_le_lem_956 (h : CoreArithmeticNs1740 PolynomialRingsNs2010 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [sum_eq_zero_lem_268]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, core_arithmetic_eq_lem_15176, sum_eq_zero_lem_268 (I := J), h.one, core_arithmetic_eq_lem_10922]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => core_arithmetic_le_lem_3698 (core_arithmetic_iff_lem_406 c h.matrix_det_le_of_prod_lem_2) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma CoreArithmeticNs1740.sum_le_lem_932 (h5 : IsCoreArithmeticNeZeroPred32 PolynomialRingsNs2010) (h : CoreArithmeticNs1740 PolynomialRingsNs2010 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, sum_iff_lem_62]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (core_arithmetic_iff_lem_512 (L := Unit) (core_arithmetic_iff_lem_406 c h.matrix_det_le_of_prod_lem_2) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [sum_eq_lem_694]; exact (sum_congr rfl fun j _ => sum_eq_zero_lem_268 _).trans sum_comm

lemma sum_eq_lem_914 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : wt (fun j => core_arithmetic_le_lem_14 measurableDef_2 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [sum_eq_lem_1000, sum_eq_lem_694, sum_eq_lem_694, Fintype.sum_option]; rfl

lemma sum_le_lem_1294 (h1 : CombinatoricsGraphNs422 A) (h5 : IsCoreArithmeticNeZeroPred32 PolynomialRingsNs2010) {N : ℕ} (hN : card J ≤ N) {z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F}
    (h : matrixDef_200 A PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, wittSubspaceDef_534 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => core_arithmetic_le_lem_14 measurableDef_2 em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := core_arithmetic_eq_lem_23630 _ measurableDef_2 em e h1 h
  have mvpolyPolyDef_950 := L.sum_le_lem_956
  have core_arithmetic_eq_lem_9840 := L.sum_le_lem_932 h5
  have ha := core_arithmetic_le_lem_4040 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ha hN
  rw [sum_eq_lem_914]; push_cast
  simp only [wittSubspaceDef_534, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 p ⊢
  nlinarith [mul_le_mul_of_nonneg_right mvpolyPolyDef_950 polynomial_rings_lt_lem_158,
    mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_9840 (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha polynomial_rings_lt_lem_158, mul_le_mul_of_nonneg_right hN polynomial_rings_lt_lem_158,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) polynomial_rings_lt_lem_158,
    mul_nonneg polynomial_rings_lt_lem_158 p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) polynomial_rings_lt_lem_158) p]
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
