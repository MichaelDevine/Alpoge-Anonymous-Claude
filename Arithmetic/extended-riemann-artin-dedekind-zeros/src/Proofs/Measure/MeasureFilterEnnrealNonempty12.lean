module

public import Proofs.Measure.MeasureMatrixFilter4
import Proofs.Matrix.MatrixLogEnnreal12

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_279 AuxNs5466

theorem aux_nonempty_lem_42 (A : aux_sym_279) : Nonempty (AuxNs273 A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := aux_lem_3257 A
  refine ⟨{
    deg := fun S => if h : A.AuxNs457 S then f (aux_sym_205 S h) else 0
    summable := fun t _ => ne_of_matrix_lem_4 t
    nonpos := fun S h => by
      have := hr _ _ (.neg (aux_sym_205 S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    aux_sym_6126 := fun S S' h h' => by
      have := hr _ _ (.add (aux_sym_205 S h) (aux_sym_205 S' h'))
      have := hr _ _ (.sub (aux_sym_205 S h) (aux_sym_205 S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (aux_lem_33532 h h'), aux_eq_lem_9884 h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (of_matrix_lem_316 _ h), aux_eq_lem_13206 e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (aux_lem_15512 g h), ← aux_eq_lem_12340 g h, hf]
    step := fun U hU => by simpa only [dif_pos (aux_lem_27599 hU), hφ] using hr _ _ (.step hU)
    aux_sym_4418 := fun g S h hg => by
      have := hr _ _ (.aux_sym_4418 hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (of_matrix_lem_316 _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (of_matrix_lem_107 _ h), dif_pos (of_matrix_lem_316 _ h)]; linarith }⟩

end aux_sym_4249
