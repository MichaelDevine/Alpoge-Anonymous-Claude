module

public import Proofs.Measure.MeasureIntegralFilterLe4

import Proofs.Measure.MeasurableMeasureIntegrableEq41

import Proofs.Measure.MeasureIntegrableIntegral59

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5888

open aux_sym_10020 aux_sym_6440

variable {L : Type*} [aux_sym_7861 L] {n n' x y : aux_sym_6440 L}

theorem aux_eq_lem_887 (x y : aux_sym_6440 L) : (x ⊓ y).aux_decl_3 = (aux_decl_825 x y).map fun p => min p.1 p.2 := by
  refine aux_eq_lem_9475 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], aux_eq_lem_1601]; rfl
theorem integral_eq_lem_3 (x y : aux_sym_6440 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂aux_decl_825 x y = y.aux_sym_181 - (x.aux_sym_366 r ⊓ y).aux_sym_181 := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (aux_decl_825 x y) :=
    (aux_lem_1879 x y).integrable one_le_two
  rw [aux_sym_6440.aux_sym_181, aux_sym_6440.aux_sym_181, aux_eq_lem_887, aux_eq_lem_12989, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← aux_eq_lem_6242 x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((aux_lem_11108 x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem aux_eq_lem_5854 (h : aux_sym_9799 n n') (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).aux_sym_181 = (x ⊓ y).aux_sym_181 + n.aux_sym_181 := by
  have e1 := aux_le_lem_1525 (le_inf (aux_lem_19508 inf_le_left le_rfl) (aux_lem_19508 inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := aux_le_lem_1525 (le_inf
    (by simpa [h.aux_eq_lem_8972 hx] using aux_lem_19508 (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.aux_eq_lem_8972 hy] using aux_lem_19508 (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [aux_eq_lem_2289] at e1 e2; linarith [h.aux_sym_181]
theorem aux_lem_13427 (hx : AuxNs5301 n n' x) (r : ℝ) : AuxNs5301 n n' (x.aux_sym_366 r) :=
  fun a => hx (a - r)
theorem aux_eq_lem_9501 (h : aux_sym_9799 n n') (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) :
    ((aux_decl_825 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (aux_decl_825 x y).map fun q => q.1 - q.2 := by
  rw [aux_eq_lem_4314 (y ⊞₂ n), aux_eq_lem_4314 y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : aux_sym_6440 L) : Integrable id ((aux_decl_825 u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((aux_lem_1879 u v).integrable one_le_two).sub ((aux_lem_11108 u v).integrable one_le_two))
  refine AuxNs3710.eq_of_measure_integrable_lem (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_eq_lem_3, integral_eq_lem_3, ← aux_eq_lem_14433, aux_eq_lem_5854 h (aux_lem_13427 hy r) hx,
    aux_eq_lem_2289]; ring

end aux_sym_4249.aux_sym_1256.AuxNs5888
