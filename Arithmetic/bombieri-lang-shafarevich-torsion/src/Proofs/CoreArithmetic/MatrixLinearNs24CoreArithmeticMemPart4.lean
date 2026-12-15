module
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem core_arithmetic_mem_lem_1046 (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ mvpolyPolyIdealDef_158 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem core_arithmetic_eq_lem_10274 (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem core_arithmetic_exists_lem_310 (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ mvpolyPolyIdealDef_158 R x c, IsUnit τ ∧ τ * v ∈ mvpolyPolyIdealDef_158 R x c := by
  have core_arithmetic_eq_lem_15176 : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction core_arithmetic_eq_lem_15176 using Algebra.adjoin_induction with
  | mem v core_arithmetic_eq_lem_15176 =>
    rcases core_arithmetic_eq_lem_15176 with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, core_arithmetic_mem_lem_1046 x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact core_arithmetic_mem_lem_1046 x a c
    · refine ⟨_, core_arithmetic_mem_lem_1046 x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact core_arithmetic_mem_lem_1046 x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ core_arithmetic_eq_lem_15176 hw =>
    obtain ⟨τ, hτ, h_step_hyp_13324, h_step_hyp_32584⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨σ, hσ, h_step_hyp_52930, h_step_hyp_43952⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_step_hyp_13324.mul h_step_hyp_52930, ?_⟩
    convert add_mem (mul_mem hσ h_step_hyp_32584) (mul_mem hτ h_step_hyp_43952) using 1
    ring
  | mul v w _ _ core_arithmetic_eq_lem_15176 hw =>
    obtain ⟨τ, hτ, h_step_hyp_13324, h_step_hyp_32584⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨σ, hσ, h_step_hyp_52930, h_step_hyp_43952⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_step_hyp_13324.mul h_step_hyp_52930, ?_⟩
    convert mul_mem h_step_hyp_32584 h_step_hyp_43952 using 1
    ring

private theorem polynomial_rings_exists_lem_564 (x : C → Kˣ) (c c' : C) (v : K)
    (core_arithmetic_eq_lem_15176 : v ∈ mvpolyPolyIdealDef_158 R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ mvpolyPolyIdealDef_158 R x c' := by
  have hr := core_arithmetic_mem_lem_1046 (R := R) x c c'
  unfold mvpolyPolyIdealDef_158 at core_arithmetic_eq_lem_15176
  induction core_arithmetic_eq_lem_15176 using Algebra.adjoin_induction with
  | mem v core_arithmetic_eq_lem_15176 =>
    obtain ⟨a, rfl⟩ := core_arithmetic_eq_lem_15176
    exact ⟨1, by rw [pow_one, core_arithmetic_eq_lem_10274]; exact core_arithmetic_mem_lem_1046 x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ core_arithmetic_eq_lem_15176 hw =>
    obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ core_arithmetic_eq_lem_15176 hw =>
    obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem core_arithmetic_eq_lem_25744 : IsMatrixLinearExistsPred454 :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => core_arithmetic_exists_lem_310 x o ho htop c v,
      fun c c' v core_arithmetic_eq_lem_15176 => polynomial_rings_exists_lem_564 x c c' v core_arithmetic_eq_lem_15176⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
