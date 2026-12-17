module
public import Proofs.NumberField.NumberFieldFinrankSubmoduleMem2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain aux_sym_4157 Module

theorem aux_le_lem_431 {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have h_step_10441 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem aux_sym_2482.AuxNs63.mono {g d : ℕ} {X : aux_sym_2482 g d} {J J' : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
    (h : X.AuxNs63 J e) (aux_sym_5952 : J ≤ J') : X.AuxNs63 J' e :=
  ⟨⟨h.span_eq, h.fld_1590.mono aux_sym_5952⟩, h.fld_2602⟩

theorem aux_le_lem_5573 (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : aux_sym_2482 g d) (B : ℝ), 0 ≤ B →
    X.AuxNs154 B → ∃ e, X.AuxNs63 (C * (B + X.size)) e := by
  obtain ⟨aux_sym_5538, aux_sym_7773, hgen⟩ := number_field_finrank_le_lem_2 d
  obtain ⟨aux_sym_9258, h_step_20556, hcomp⟩ := number_field_sum_le_lem (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨aux_sym_9258 * (2 * m + 8 + aux_sym_5538 + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', h_step_53604, hf, hf', hloc, hΛ, hN, hmul, aux_sym_6910, h_step_4369⟩
  have h_step_24489 := of_place_submodule_lem hB hf hf' hΛ hN hmul aux_sym_6910 h_step_4369
  obtain ⟨N₀, hN₀, h_step_22475, hidx⟩ := hf.index
  obtain ⟨P, hP, h_step_26873, h_step_48141⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := le_of_finset_lem_147 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := log_le_of_finset_lem_5 _
  have aux_sym_5417 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_step_22475
  set B₁ := (2 * m + 8) * B + aux_sym_5538 * (B + X.size)
  have h_step_35357 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_step_904 : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) aux_sym_7773])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (h_step_24489.mono h_step_35357) h_step_904
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨h_step_48141.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + aux_sym_5538 + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc aux_sym_9258 * (B₁ + 1) ≤ aux_sym_9258 * ((2 * m + 8 + aux_sym_5538 + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 h_step_20556
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, h_step_28353⟩ := hloc l hl
    exact eq_of_submodule_lem_5 h_step_26873 hle (fun c hc h hh => (X.place l hl).aux_mem_lem_152 hc hh) h_step_28353

theorem AuxNs42.aux_lem_1419 (h : AuxNs42) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : aux_sym_2482 g d, X.auxDef_12194 c → (∃ J e, X.AuxNs63 J e) → ∃ e, X.AuxNs63 (C * X.size) e := by
  obtain ⟨C₀, hC₀, h_step_43223⟩ := aux_le_lem_5573 g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := le_of_finset_lem_147 _
  obtain ⟨J', hJ', e', aux_sym_7719⟩ := aux_le_lem_431 (P := fun J => ∃ e, X.AuxNs63 J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ aux_sym_5952 => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans aux_sym_5952
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans aux_sym_5952
      have h_step_35628 : 0 ≤ J := le_trans (by positivity) h2
      have h_step_19081 : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', aux_sym_7719⟩ := h_step_43223 X _ (by positivity) (hc X hX J e he h_step_19081)
      refine ⟨e', aux_sym_7719.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', aux_sym_7719.mono hJ'⟩

end aux_sym_5167.aux_sym_3096
