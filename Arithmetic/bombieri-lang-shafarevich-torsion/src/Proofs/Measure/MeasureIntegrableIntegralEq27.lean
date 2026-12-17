module

public import Proofs.Measure.MeasureIntegralFilterLe
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegrableIntegral4

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5888
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {n n' x y : aux_sym_6440 L}

theorem aux_eq_lem_887 (x y : aux_sym_6440 L) : (x ⊓ y).aux_decl_3 = (aux_decl_825 x y).map fun p => min p.1 p.2 :=
  aux_eq_lem_9475 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, aux_eq_lem_5913, ← aux_eq_lem_1601]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_eq_lem_3 (x y : aux_sym_6440 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂aux_decl_825 x y = y.aux_sym_181 - (x.aux_sym_366 r ⊓ y).aux_sym_181 := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (aux_decl_825 x y) :=
    ((integrable_lem_87 x y).add (integrable_const r)).inf (integrable_lem_50 x y)
  rw [integral_eq_lem_87 x y, aux_sym_181, aux_eq_lem_887, integral_map (by fun_prop) (by fun_prop), aux_eq_lem_12989,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_lem_50 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem aux_eq_lem_5854 (h : aux_sym_9799 n n') (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).aux_sym_181 = (x ⊓ y).aux_sym_181 + n.aux_sym_181 := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((aux_lem_19508 inf_le_left le_rfl).trans_eq (h.aux_eq_lem_8972 hx))
        ((aux_lem_19508 inf_le_right le_rfl).trans_eq (h.aux_eq_lem_8972 hy))
    have := aux_le_lem_1525 le
    rw [aux_eq_lem_2289, h.aux_sym_181] at this
    linarith
  · rw [← aux_eq_lem_2289]
    exact aux_le_lem_1525 (le_inf (aux_lem_19508 inf_le_left le_rfl) (aux_lem_19508 inf_le_right le_rfl))

theorem aux_lem_13427 (hx : AuxNs5301 n n' x) (r : ℝ) : AuxNs5301 n n' (x.aux_sym_366 r) := fun a => hx (a - r)

theorem aux_eq_lem_9501 (h : aux_sym_9799 n n') (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) :
    ((aux_decl_825 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (aux_decl_825 x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : aux_sym_6440 L, Integrable (fun t => t) ((aux_decl_825 u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_lem_87 u v).sub (integrable_lem_50 u v))
  have cut : ∀ (u v : aux_sym_6440 L) (r : ℝ), ∫ t, max (t - r) 0 ∂((aux_decl_825 u v).map fun q => q.1 - q.2) =
      u.aux_sym_181 - (v.aux_sym_366 r ⊓ u).aux_sym_181 := fun u v r => by
    rw [← integral_eq_lem_3, aux_eq_lem_4314 v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine AuxNs3710.eq_of_measure_integrable_lem (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← aux_eq_lem_14433, aux_eq_lem_5854 h (aux_lem_13427 hy r) hx, aux_eq_lem_2289]
  ring

end aux_sym_4249.aux_sym_1256.AuxNs5888
