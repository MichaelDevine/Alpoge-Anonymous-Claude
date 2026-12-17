import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixFinsetSumEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs199
open Matrix
open aux_sym_9078 (aux_sym_7418)
open aux_sym_3620 (aux_sym_6058)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem aux_sym_208 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a ∧ ∀ s ∈ Δ, aux_sym_364 aux_sym_6885 a * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 a := Iff.rfl

theorem comp {L₁ : aux_sym_10109 Γ ι} {L₂ : aux_sym_10109 Γ κ} {L₃ : aux_sym_10109 Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [aux_sym_208] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : AuxNs2553 a δ) : AuxNs2553 (u.1 * (a * v.1)) δ := by
  unfold aux_sym_9716.AuxNs2553 at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem aux_lem_7102 {L₁ L : aux_sym_10109 Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : AuxNs4167 L₁ L := by
  have hi : AuxNs2553 γ.1 1 := by
    unfold aux_sym_9716.AuxNs2553
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold aux_sym_9716.AuxNs4167
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem aux_sym_6537 {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : aux_sym_7418 (1 / (card ι + 1).factorial) Q w) : aux_sym_7418 (1 / (n + 1).factorial) Q w :=
  (aux_sym_9078.aux_lem_22147 ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end aux_sym_9716.P.AuxNs199

open aux_sym_9716 aux_sym_9716.P.AuxNs199 in
theorem aux_sym_9716.P.aux_sym_369 (h1 : aux_sym_9716.aux_sym_8266) (h2 : aux_sym_9716.auxDef_12687) (h3 : aux_sym_9716.auxDef_13383) (h4 : aux_sym_9716.aux_sym_8992) (h5 : aux_sym_9716.AuxNs1720) : aux_sym_9716.auxDef_388 := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold aux_sym_9716.AuxNs199
  rintro ⟨a0, ha0, δ0, aux_sym_8999⟩
  obtain ⟨γ, L₁, E, w, hγ, h_step_10321, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', h_step_17990, h_step_42058, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (aux_lem_7102 γ hγ) (aux_lem_7102 γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : aux_sym_3620.aux_sym_6058 (aux_sym_3620.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ aux_sym_3620.E 1 R := aux_sym_3620.aux_sym_8093 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ aux_sym_3620.E 1 R :=
    aux_sym_3620.aux_sym_10407 hR (aux_sym_3620.Le.aux_lem_357 (aux_sym_3620.Le.add (j := 0) (aux_sym_3620.Le.aux_decl_256 hn) aux_sym_3620.Le.aux_sym_373)).mono
  have aux_sym_4595 := h3 Γ ι κ L₁ L₁' (aux_sym_3620.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE h_step_42058 (aux_sym_6537 (by omega) hw) (aux_sym_6537 (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', aux_sym_6035, hb', -⟩ := h4 ι κ (aux_sym_3620.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' aux_sym_4595
    ⟨_, comp (comp hγ ha0 le_top le_rfl) h_step_17990 le_rfl le_top, δ0, inj _ _ aux_sym_8999⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp h_step_10321 hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold aux_sym_9716.aux_sym_9569; exact Nat.pow_le_pow_left (by omega) _))
  · unfold aux_sym_9716.AuxNs2553
    exact ⟨aux_sym_6035, b', hb'⟩
