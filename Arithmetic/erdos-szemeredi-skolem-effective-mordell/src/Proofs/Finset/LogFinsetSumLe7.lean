module
public import Proofs.Convex.ConvexLogFinsetEq
public import Proofs.General.ExpLogSqrtLe

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs9
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem log_sum_le_lem_38 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.auxDef_13926 B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold aux_sym_4778.auxDef_13926
  rw [ConvexLogNs.sum_eq_lem_729]
  unfold aux_sym_4778.aux_sym_6188
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := ConvexLogNs.aux_eq_lem_8289 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact ExpLogNs8.log_le_lem_671 ha hb (hq y).1 (hq y).2

theorem sum_eq_lem_503 (μ : aux_sym_4778 Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.aux_sym_10912 fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold aux_sym_4778.aux_sym_10912
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem log_le_lem_131 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.auxDef_13926 B Y ≤ μ.sumDef_7 fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (log_sum_le_lem_38 μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_eq_lem_503 μ B Y (fun y => -Real.log (q y)),
    sum_eq_lem_503 μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold aux_sym_4778.sumDef_7
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end AuxNs3019.AuxNs6261.LogFinsetNs9
