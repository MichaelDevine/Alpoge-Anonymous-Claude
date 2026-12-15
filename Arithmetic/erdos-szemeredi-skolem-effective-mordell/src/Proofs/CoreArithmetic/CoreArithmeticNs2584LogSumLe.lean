module
public import Proofs.CoreArithmetic.CoreArithmeticNs2244CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs730LogLe1246

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2584
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem log_sum_le_lem_98 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.abelianHeightsDef_846 B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.normDef_24 fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [CoreArithmeticNs2244.sum_mem_lem_1706]
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := CoreArithmeticNs2244.core_arithmetic_eq_lem_12860 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.normDef_24 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact CoreArithmeticNs730.log_le_lem_1246 ha hb (hq y).1 (hq y).2

theorem sum_mem_lem_1124 (μ : CoreArithmeticNs1810 Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.normDef_24 fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold CoreArithmeticNs1810.normDef_24
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem log_le_lem_256 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.abelianHeightsDef_846 B Y ≤ μ.sumDef_6 fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (log_sum_le_lem_98 μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_mem_lem_1124 μ B Y (fun y => -Real.log (q y)),
    sum_mem_lem_1124 μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold CoreArithmeticNs1810.sumDef_6
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end Corollaries.SumProduct.CoreArithmeticNs2584
