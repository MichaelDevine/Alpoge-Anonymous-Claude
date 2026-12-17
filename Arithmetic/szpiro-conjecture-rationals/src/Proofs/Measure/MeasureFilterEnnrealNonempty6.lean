module

public import Proofs.Measure.MeasureMatrixFilter4
import Proofs.Matrix.MatrixLogEnnreal6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_279 AuxNs5466

theorem aux_nonempty_lem_42 (A : aux_sym_279) : Nonempty (AuxNs273 A) := by
  classical
  obtain ⟨f, hG, φ, hφ, aux_sym_10077⟩ := aux_lem_3257 A
  refine ⟨{
    deg := fun S => if h : A.AuxNs457 S then f (aux_sym_205 S h) else 0
    summable := fun t S h => ne_of_matrix_lem_4 t h
    nonpos := fun S h => ?_
    aux_sym_6126 := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    aux_sym_4418 := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := aux_sym_10077 _ _ (.neg (aux_sym_205 S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := aux_sym_10077 _ _ (.add (aux_sym_205 S h) (aux_sym_205 S' h'))
    have h₂ := aux_sym_10077 _ _ (.sub (aux_sym_205 S h) (aux_sym_205 S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (aux_lem_33532 h h'), aux_eq_lem_9884 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (of_matrix_lem_316 _ h), aux_eq_lem_13206 e h]
  · rw [dite_eq_left h, dite_eq_left (aux_lem_15512 g h), ← aux_eq_lem_12340 g h, hG]
  · rw [dite_eq_left (aux_lem_27599 hU), ← hφ]
    exact aux_sym_10077 _ _ (.step hU)
  · have := aux_sym_10077 _ _ (.aux_sym_4418 hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (of_matrix_lem_316 _ h)]
    linarith
  · have := aux_sym_10077 _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (of_matrix_lem_316 _ h), dite_eq_left (of_matrix_lem_107 _ h)]
    linarith

end aux_sym_4249
