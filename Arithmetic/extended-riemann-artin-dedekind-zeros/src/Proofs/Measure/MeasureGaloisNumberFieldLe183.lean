module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15
public import Proofs.Metric.DistSqrtNnreal2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs6642
variable {E : AuxNs3964 L} (F : E.AuxNs6642)

theorem dist_le_lem_161 (u v : E.w.W.M.F) :
    dist (E.auxDef_4623 u) (E.auxDef_4623 v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).aux_sym_2728 (E.A • v).aux_sym_2728 ≤ dist (E.A • u) (E.A • v) :=
    aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _
  calc dist (E.auxDef_4623 u) (E.auxDef_4623 v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := dist_eq_of_nnreal_lem _ _ _

theorem dist_le_lem_215 : dist F.x' (E.auxDef_4623 F.p) ≤ (E.A : ℝ) * aux_sym_2804 F.aux_sym_1951 := by
  refine (dist_le_lem_161 _ _).trans (le_of_eq ?_)
  rw [dist_comm, dist_eq_lem_127]

theorem dist_le_lem_172 (j : Fin F.M) : dist F.x' (F.aux_sym_9900 j) ≤ (E.A : ℝ) * dist (F.aux_sym_3549 j) F.aux_sym_1951 := by
  refine (dist_le_lem_161 _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := dist_lem_19 F.p F.aux_sym_1951 F.p (F.aux_sym_3549 j)
  rw [dist_self, zero_add, dist_comm F.aux_sym_1951] at h
  exact h

theorem dist_le_lem_95 {n n' : E.S.X} (hn : E.S.aux_sym_10069 n = 0) (hn' : E.S.aux_sym_10069 n' = 0) :
    |(E.S.b F.Y n - E.S.b F.aux_sym_7479 n) - (E.S.b F.Y n' - E.S.b F.aux_sym_7479 n')| ≤ aux_sym_2804 F.aux_sym_4298 * dist n n' := by
  have h := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.Y F.aux_sym_7479).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.aux_sym_2728 F.aux_sym_7479.aux_sym_2728 ≤ aux_sym_2804 F.aux_sym_4298 := by
    refine (aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _).trans (le_of_eq ?_)
    rw [AuxNs6642.Y, aux_sym_7494, dist_comm, dist_eq_lem_127]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem aux_eq_zero_lem_954 (u : E.w.W.M.F) : E.S.aux_sym_10069 (E.auxDef_4623 u) = 0 :=
  (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.A • u) (E.A • u)).2.1

theorem aux_le_lem_5187 : 0 ≤ F.auxDef_2214 := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem dist_le_of_sqrt_sum_lem {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.aux_sym_3549 j) F.aux_sym_1951 ≤ Real.sqrt (F.auxDef_2214 + δ))
    (h_step_47938 : ∑ j, (E.S.b (F.aux_sym_3549 j) F.aux_sym_2528 - E.S.b F.aux_sym_1951 F.aux_sym_2528) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.auxDef_2214 - ε ≤ E.S.b (F.aux_sym_3549 j) (F.aux_sym_9900 j) - E.S.b F.aux_sym_1951 (F.aux_sym_9900 j)) :
    dist F.aux_sym_2528 F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.aux_sym_195.T.toAuxStruct262.X := ⟨E.S.aux_sym_344 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.aux_sym_4649⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine aux_sym_141.AuxNs3382.dist_le_of_sqrt_finset_lem E.S.aux_sym_195 hs F.aux_sym_3549 F.aux_sym_1951 F.aux_sym_9900
    (fun j _ => ⟨E.S.aux_sym_195.aux_sym_9694 _, aux_eq_zero_lem_954 _⟩) F.aux_le_lem_5187 hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact h_step_47938) (fun j _ => hβ j) ⟨E.S.aux_sym_195.aux_sym_9694 _, aux_eq_zero_lem_954 _⟩ (fun j _ => ?_)
  exact (F.dist_le_lem_172 j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem aux_eq_lem_11830 (n : E.S.X) : E.S.b F.aux_sym_1951 n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.aux_sym_195.aux_sym_1544 ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [aux_sym_6440.aux_eq_lem_6083] at h
  simpa [AuxNs6642.aux_sym_1951] using h


end AuxNs6642

end aux_sym_10207.AuxNs3964

end
