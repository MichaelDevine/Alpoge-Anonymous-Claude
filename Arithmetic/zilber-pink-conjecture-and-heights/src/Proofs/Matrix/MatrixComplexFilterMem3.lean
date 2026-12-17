import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.aux_sym_10665.Y
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150)
variable {D : AuxStruct54}

theorem aux_sym_8326 (a : D.AuxNs3719) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) {g g' : aux_sym_5046 D.n ℝ} (aux_sym_5026 : aux_sym_4497 D g)
    (ra' : aux_sym_4497 D g') (e : g' * g = 1) (ht : D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, complexDef_122 D (D.e2 (ζ • aux_sym_135 (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have aux_sym_1524 := aux_lem_11768
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : complexDef_122 D (D.e2 (a.aux_sym_4347 (Pi.single j ζ)) * D.e2 (a.aux_sym_4347 fun j => I * t j)) x p := by
    rw [← (aux_sym_1524 D).2.1]; exact hp
  have hp2 := (aux_lem_12298 aux_sym_1524 hx (of_complex_lem_42 aux_sym_1524 a _) ht (of_complex_lem_42 aux_sym_1524 a _)).2 hp1
  have hp3 := (aux_lem_12298 aux_sym_1524 aux_sym_4150 (aux_lem_24750 aux_sym_5026.1) (aux_lem_4067 aux_sym_5026 aux_sym_4150) (of_complex_lem_42 aux_sym_1524 a _)).1 hp2
  have h_step_24319 := (aux_lem_12298 aux_sym_1524 aux_sym_4150 (N.MatrixDetNs5.aux_sym_2164 (of_complex_lem_42 aux_sym_1524 a _) (aux_lem_24750 aux_sym_5026.1)) hp3 (aux_lem_24750 ra'.1)).1 (aux_lem_4067 ra' hp3.1)
  have aux_sym_7014 : a.aux_sym_4347 (Pi.single j ζ) = ζ • aux_sym_135 fun i => (a.N j i : ℝ) := by
    rw [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [eq_of_matrix_lem_759, ← mulVec_smul, ← aux_sym_7014, eq_of_complex_lem_560 (aux_lem_24750 ra'.1) (aux_eq_lem_5421 e)]
  exact h_step_24319

end aux_sym_6671.Z.aux_sym_4567
