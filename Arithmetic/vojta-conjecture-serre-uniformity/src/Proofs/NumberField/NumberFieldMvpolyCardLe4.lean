import Proofs.NumberField.NumberFieldPlaceMvpoly22
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolySubmodulePrime5
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open Fintype (card)

private theorem aux_le_lem_6464 {G : ℕ → ℕ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.aux_le_lem_4309 b)
  have hb2 : b ≤ G^[2] b := h.aux_sym_582 2 b
  have h_step_5414 : 4 * b ≤ G^[3] b := h.aux_sym_351 h4 hb2
  have aux_sym_9068 : k ≤ G^[3] b := hk.trans (h.aux_sym_582 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.aux_sym_351 h_step_5414 aux_sym_9068
  have hG : G (4 * b * k) ≤ G^[5] b := h.aux_le_lem_6 hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.aux_le_lem_4309 b)) (by norm_num)
  exact h.aux_sym_266 hG h1

private theorem aux_eq_zero_lem_1488 (F : Type) [Field F] [NumberField F] : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_4393, aux_sym_5167.aux_sym_17]

theorem aux_lem_20861 : auxDef_3524 := by
  intro hS G G' hL h_step_31614 ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, h_step_12036⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have aux_sym_8713 : k ≤ b := by omega
  have hc : 0 < c := by omega
  have h_step_3248 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have h_step_44602 : b ≤ c * k := by rw [h_step_12036]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [h_step_12036]
    exact hL.le (aux_le_lem_6464 hL.1 aux_sym_8713) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M aux_sym_8119 hz hr hg hM h_step_19980
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, h_step_53332⟩ := hS F
  have h_step_25441 := scale _ aux_sym_8119
  have aux_sym_9303 : 1 ≤ numberFieldFinrankLogDef_10 (G' b) F := (h_step_53332 _).1
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [h_step_12036]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_step_16957 : J ≤ c * J := by nlinarith
  have h_step_29378 : (k : ℝ) ≤ b := Nat.cast_le.2 aux_sym_8713
  have aux_sym_6640 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_step_35197 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have h_step_16030 : auxDef_26 Q F ≤ c * J := by
    obtain ⟨-, h_step_7003, hmono⟩ := h_step_53332 Q
    have h_step_16576 := hmono (G' b) (by omega)
    rw [h_step_7003]
    nlinarith
  obtain ⟨p, hp, σ, h_step_41104, hkp, h_step_30039⟩ := h_step_31614 F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) h_step_16030 z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_step_3248, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ aux_sym_2211 ((r i).coeff a) := aux_sym_5167.aux_sym_349.aux_le_lem_8466 _
      have h2 : (Q : ℝ) * aux_sym_2211 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_step_16957)
    (fun j hj => by
      obtain ⟨hg1, h_step_29846, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_step_3248, fun h0 => ?_, div_nonneg h_step_29846 hcpos.le, ?_⟩
      · rw [h0, aux_eq_zero_lem_1488, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_step_35197]
          field_simp
        have e₂ : (g j : ℝ) * (aux_sym_4393 (z (u j)) / (c * J)) = (g j * (aux_sym_4393 (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_35197]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_step_16957 h_step_35628.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_step_41104, lt_of_le_of_lt h_step_3248 hkp, fun P hP =>
    h_step_30039 P (aux_sym_5167.aux_sym_10678.Core.le_of_prime_lem_60 p _ n h_step_3248 hcpos _ _ γ _ s hP)⟩

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
