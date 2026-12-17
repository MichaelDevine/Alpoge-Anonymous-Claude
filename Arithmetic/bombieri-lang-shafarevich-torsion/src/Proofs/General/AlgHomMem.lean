module
public import Proofs.Derivation.DerivationKaehlerMvpoly5

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem aux_mem_lem_2171 (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ subalgebraDef_21 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem aux_eq_lem_6616 (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem aux_mem_lem_573 (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ subalgebraDef_21 R x c, IsUnit τ ∧ τ * v ∈ subalgebraDef_21 R x c := by
  have aux_sym_6589 : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction aux_sym_6589 using Algebra.adjoin_induction with
  | mem v aux_sym_6589 =>
    rcases aux_sym_6589 with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, aux_mem_lem_2171 x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact aux_mem_lem_2171 x a c
    · refine ⟨_, aux_mem_lem_2171 x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact aux_mem_lem_2171 x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ aux_sym_6589 hw =>
    obtain ⟨τ, hτ, h_step_11749, h_step_28715⟩ := aux_sym_6589
    obtain ⟨σ, hσ, h_step_46868, h_step_38827⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_step_11749.mul h_step_46868, ?_⟩
    convert add_mem (mul_mem hσ h_step_28715) (mul_mem hτ h_step_38827) using 1
    ring
  | mul v w _ _ aux_sym_6589 hw =>
    obtain ⟨τ, hτ, h_step_11749, h_step_28715⟩ := aux_sym_6589
    obtain ⟨σ, hσ, h_step_46868, h_step_38827⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_step_11749.mul h_step_46868, ?_⟩
    convert mul_mem h_step_28715 h_step_38827 using 1
    ring

private theorem aux_sym_7359 (x : C → Kˣ) (c c' : C) (v : K)
    (aux_sym_6589 : v ∈ subalgebraDef_21 R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ subalgebraDef_21 R x c' := by
  have hr := aux_mem_lem_2171 (R := R) x c c'
  unfold subalgebraDef_21 at aux_sym_6589
  induction aux_sym_6589 using Algebra.adjoin_induction with
  | mem v aux_sym_6589 =>
    obtain ⟨a, rfl⟩ := aux_sym_6589
    exact ⟨1, by rw [pow_one, aux_eq_lem_6616]; exact aux_mem_lem_2171 x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ aux_sym_6589 hw =>
    obtain ⟨M, hM⟩ := aux_sym_6589
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ aux_sym_6589 hw =>
    obtain ⟨M, hM⟩ := aux_sym_6589
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem aux_lem_33403 : auxDef_10320 :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => aux_mem_lem_573 x o ho htop c v,
      fun c c' v aux_sym_6589 => aux_sym_7359 x c c' v aux_sym_6589⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
