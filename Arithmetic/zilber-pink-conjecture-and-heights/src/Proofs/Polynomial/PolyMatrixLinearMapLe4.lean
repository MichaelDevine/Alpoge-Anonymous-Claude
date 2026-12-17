import Proofs.Matrix.MatrixFinrankPrime
import Proofs.Matrix.MatrixSubmoduleLinearMapLe8
import Proofs.Matrix.MatrixComplexEventually6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415
open aux_sym_6671 AuxNs4961 K Matrix
variable {D : AuxStruct54} {R b : ℕ}

theorem aux_decl_57 (c : aux_sym_298.AuxStruct68 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem norm_le_lem_105 (s : aux_sym_2788 D R) : ‖aux_sym_135 D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (AuxNs366.aux_sym_1298 R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem aux_lem_32772 (s : aux_sym_2788 D R) (c : aux_sym_298.AuxStruct68 D) (h : auxDef_6426 ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, aux_sym_5369, -⟩ := aux_sym_298.aux_sym_3719.left c
  have : aux_sym_2733 (aux_sym_10768 s.1) D.n 0 := ⟨s.2.1.1⟩
  have : aux_sym_2733 (aux_sym_10768 s.1) c.N 0 := ⟨(aux_decl_57 c).trans s.2.1.1⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, aux_sym_10825, G2⟩ := (aux_sym_3388.complex_le_lem_20 (aux_sym_7269 (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (aux_sym_5 (aux_sym_10768 s.1) _ 30)
    (aux_sym_10488 (aux_sym_10768 s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, aux_sym_5369, one_mulVec])).1
  rw [aux_eq_lem_6854] at G2
  exact ⟨G, aux_sym_10825, fun i j => (AuxNs366.aux_sym_1298 _ _ (G2 (i, j, ()))).1⟩

theorem of_complex_lem_213 (s : aux_sym_2788 D R) (c : aux_sym_298.AuxStruct68 D) (h : auxDef_6426 ℂ R c.B) (l : A 50 R ≤ b) : auxDef_2418 D b c := by
  have aux_sym_8675 := s.1
  have n := s.2.1.1
  obtain ⟨G, aux_sym_10825, G2⟩ := aux_lem_32772 s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact linear_map_complex_le_of_matrix_lem c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (norm_le_lem_105 s) aux_sym_10825 G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675) l)

variable {F : ℕ → ℕ} (g : AuxStruct114 F)
include g
theorem aux_lem_32602 (h : aux_sym_3388.auxDef_3535 F) : auxDef_4697 F := fun D R b s l =>
  have := (J.aux_le_lem_12 g R).trans l
  aux_sym_3923 (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem aux_lem_25481 : auxDef_13595 (aux_sym_8270 F) := fun _ R _ s l c h => of_complex_lem_213 s c h.1 ((aux_sym_3388.aux_le_lem_3118 g R (i := 0) (k := 9)).trans (aux_sym_3388.aux_le_lem_3286 g l))
end aux_sym_4729.AuxNs5415
