import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs62
open Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1494)
open CoreArithmeticNs1418 (ContainsSpecialLinear)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem convex_measure_mem_lem_12 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a ∧ ∀ s ∈ Δ, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a := Iff.rfl

theorem comp {L₁ : WittSubspaceNs1120 Γ ι} {L₂ : WittSubspaceNs1120 Γ κ} {L₃ : WittSubspaceNs1120 Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [convex_measure_mem_lem_12] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [matrix_eq_lem_372, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [matrix_eq_lem_372, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : AbelianHeightsNs216 a δ) : AbelianHeightsNs216 (u.1 * (a * v.1)) δ := by
  unfold TorsionPoints.AbelianHeightsNs216 at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem core_arithmetic_prop_lem_832 {L₁ L : WittSubspaceNs1120 Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : CoreArithmeticNs2436 L₁ L := by
  have hi : AbelianHeightsNs216 γ.1 1 := by
    unfold TorsionPoints.AbelianHeightsNs216
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold TorsionPoints.CoreArithmeticNs2436
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem core_arithmetic_le_lem_4040 {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : ConvexMeasureNs1494 (1 / (card ι + 1).factorial) Q w) : ConvexMeasureNs1494 (1 / (n + 1).factorial) Q w :=
  (MatrixLinearNs2372.core_arithmetic_eq_lem_17102 ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end TorsionPoints.P.MatrixLinearNs62

open TorsionPoints TorsionPoints.P.MatrixLinearNs62 in
theorem TorsionPoints.P.prime_spectrum_ideal_norm_ideal_le_lem_2 (h1 : TorsionPoints.AbelianHeightsNs446) (h2 : TorsionPoints.IsArtinGaloisExistsPred504) (h3 : TorsionPoints.IsCardExistsPred134) (h4 : TorsionPoints.PolynomialRingsNs1888) (h5 : TorsionPoints.CoreArithmeticNs938) : TorsionPoints.CardStruct2 := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold TorsionPoints.MatrixLinearNs62
  rintro ⟨a0, ha0, δ0, matrix_linear_eq_zero_lem_1390⟩
  obtain ⟨γ, L₁, E, w, hγ, h_eq_hyp_1808, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', h_step_hyp_20332, h_exp_le_hyp_114, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (core_arithmetic_prop_lem_832 γ hγ) (core_arithmetic_prop_lem_832 γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : CoreArithmeticNs1418.ContainsSpecialLinear (CoreArithmeticNs1418.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ CoreArithmeticNs1418.E 1 R := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ CoreArithmeticNs1418.E 1 R :=
    CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 (CoreArithmeticNs1418.Le.add (j := 0) (CoreArithmeticNs1418.Le.coreArithmeticDef_56 hn) CoreArithmeticNs1418.Le.abelian_heights_le_lem_14)).mono
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := h3 Γ ι κ L₁ L₁' (CoreArithmeticNs1418.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE h_exp_le_hyp_114 (core_arithmetic_le_lem_4040 (by omega) hw) (core_arithmetic_le_lem_4040 (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', prop_fld_1244, hb', -⟩ := h4 ι κ (CoreArithmeticNs1418.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' polynomial_rings_eq_of_mvpoly_poly_lem_560
    ⟨_, comp (comp hγ ha0 le_top le_rfl) h_step_hyp_20332 le_rfl le_top, δ0, inj _ _ matrix_linear_eq_zero_lem_1390⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp h_eq_hyp_1808 hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold TorsionPoints.tensorPower; exact Nat.pow_le_pow_left (by omega) _))
  · unfold TorsionPoints.AbelianHeightsNs216
    exact ⟨prop_fld_1244, b', hb'⟩
