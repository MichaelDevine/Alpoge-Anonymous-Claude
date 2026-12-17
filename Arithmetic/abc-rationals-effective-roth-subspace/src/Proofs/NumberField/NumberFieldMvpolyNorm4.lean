import Proofs.WittVector.WittNumberFieldMvpoly54
import Proofs.MvPolynomial.MvpolySubmodulePrime17
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial _root_.NumberField aux_sym_5167

theorem aux_lem_22372 : auxDef_13341 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M aux_sym_5952 hD hz hρ hu hM h_step_19980
  have aux_sym_5336 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg J₀).trans aux_sym_5952
  have h_step_3248 : k ≤ 5 * k ^ 2 := by nlinarith
  have h_step_16957 : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, h_step_41104, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (aux_sym_5952.trans h_step_16957) (hD.trans h_step_16957)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans h_step_3248, fun a => ((hρ i).2.1 a).trans h_step_16957, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans h_step_3248, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (h_step_19980.trans (mul_le_mul (Nat.cast_le.2 h_step_3248) h_step_16957 aux_sym_9461 (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, h_step_41104, h_step_3248.trans_lt hkp, hσ, fun G hG' =>
    hG G (aux_sym_8528.le_of_prime_lem_61 p _ n h_step_3248 hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end aux_sym_4781.AuxNs4098
