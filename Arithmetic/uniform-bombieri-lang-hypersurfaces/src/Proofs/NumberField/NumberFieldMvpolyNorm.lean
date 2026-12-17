module
public import Proofs.WittVector.WittNumberFieldPlace2
public import Proofs.MvPolynomial.MvpolySubmodulePrime5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

theorem aux_lem_16393 : auxDef_584 := by
  intro h_step_17916 h_step_31614 d ι κ _ _ n s k hn hk
  obtain ⟨c, h_step_12036⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [h_step_12036]; positivity
  have h_step_3248 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := h_step_31614 d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M h_step_54600 hz hr hg hM h_step_19980
  obtain ⟨hD1, h_step_25479⟩ := h_step_17916 F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have h_step_12722 := scale _ h_step_54600
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have aux_sym_6640 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_step_12036]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_16957 : J ≤ c * J := by nlinarith
  have h_step_35197 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, h_step_41104, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * aux_sym_7133 F ≤ ((Q : ℝ) + J₀ + 1) * aux_sym_7133 F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : aux_sym_7133 F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : aux_sym_2211 (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_step_3248, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ aux_sym_2211 ((r i).coeff a) := (h_step_25479 ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * aux_sym_2211 ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans h_step_16957)
    (fun j hj => by
      obtain ⟨hg1, h_step_29846, hγ⟩ := hg j hj
      have hn1 : aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ d * aux_sym_2211 (z (u j)) := by
        have := (h_step_25479 (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have aux_sym_10234 : aux_sym_2211 (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_step_3248, ?_, div_nonneg h_step_29846 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left aux_sym_10234 aux_sym_6653]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_step_35197]
          field_simp
        have e₂ : (g j : ℝ) * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_35197]
      have aux_sym_6142 : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_step_16957 h_step_35628.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_step_41104, lt_of_le_of_lt h_step_3248 hkp, hnorm, fun G hG' =>
    hG G (aux_sym_5167.aux_sym_10678.Core.le_of_prime_lem_60 p _ n h_step_3248 hcpos _ _ γ _ s hG')⟩

end aux_sym_5167.V.aux_sym_309
