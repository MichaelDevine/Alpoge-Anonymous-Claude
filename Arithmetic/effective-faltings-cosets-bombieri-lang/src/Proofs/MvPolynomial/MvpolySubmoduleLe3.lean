module
public import Proofs.WittVector.WittMvpolyPrime19

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs6107

theorem aux_le_lem_47 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ))) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end AuxNs6107

theorem aux_lem_4000 : ∀ (_ : AuxNs3669) (_ : AuxNs1871), AuxNs6107 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_step_3007 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := aux_sym_6919.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [aux_iff_lem_956.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, h_step_3346⟩ := hκ p hp K (Fin 2) (auxDef_2553 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_step_3007
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_le_lem_8 hγ (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) h_step_3346)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_step_26455 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact AuxNs6107.aux_le_lem_47 hIc)
  simpa using h_step_26455

end aux_sym_5167.AuxNs477.AuxNs306
