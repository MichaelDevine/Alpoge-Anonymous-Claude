module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem log_card_sum_le_lem_26 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun ω hω => h ω hω

theorem abs_le_lem_1824 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem convex_measure_eq_lem_6558 {A B : towerBound → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    card_abs_prod_le_lem (fun ω => A ω ∨ B ω) = card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_abs_eq_lem_6 hB)

theorem card_zmod_eq_lem_12 {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v core_arithmetic_eq_lem_15176
    simp only [Finset.mem_filter, Finset.mem_range] at core_arithmetic_eq_lem_15176
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2], ZMod.val_cast_of_lt core_arithmetic_eq_lem_15176.1⟩

theorem core_arithmetic_mem_of_zmod_lem_6 {r : ℕ} [NeZero r] {X : towerBound → ZMod r} (hX : MatrixLinearNs1134 X) (P : ℕ → Prop) [DecidablePred P] :
    card_abs_prod_le_lem (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [convex_measure_eq_lem_1192 hX (fun x => P x.val), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
  congr 2
  convert card_zmod_eq_lem_12 (r := r) P using 2
  ext x
  simp

theorem convex_measure_lt_of_zmod_lem_6 {r t : ℕ} [NeZero r] {X : towerBound → ZMod r} (hX : MatrixLinearNs1134 X) (ht : t ≤ r) :
    card_abs_prod_le_lem (fun ω => (X ω).val < t) = t / r := by
  rw [core_arithmetic_mem_of_zmod_lem_6 hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem convex_measure_le_of_zmod_lem_120 {r t : ℕ} [NeZero r] {X : towerBound → ZMod r} (hX : MatrixLinearNs1134 X) (ht : t ≤ r) :
    card_abs_prod_le_lem (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [core_arithmetic_mem_of_zmod_lem_6 hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem card_eq_lem_650 {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v core_arithmetic_eq_lem_15176
      simp only [Finset.mem_filter, Finset.mem_range] at core_arithmetic_eq_lem_15176
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul core_arithmetic_eq_lem_15176.1), ?_⟩
      rw [← core_arithmetic_eq_lem_15176.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem convex_measure_le_lem_2868 {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end AnalyticZeroFree.ConvexMeasureNs1740
