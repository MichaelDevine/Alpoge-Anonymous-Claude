import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Fintype (card)

private theorem abelian_heights_le_lem_698 (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ polynomialRingsDef_442 0 (wittSubspaceDef_326 a β) := by
  have diff_on_diff_exists_lem_8 : Nat.log 2 (wittSubspaceDef_326 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold wittSubspaceDef_326
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold polynomialRingsDef_442
  rw [diff_on_diff_exists_lem_8]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem lin_indep_prop_of_matrix_lem_6 {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem abelian_heights_eq_lem_3020 : IsMvpolyPolyLogHeightLePred2 := by
  intro hreg hsum schemes_curves_eq_lem_3492 zmodDef_48 F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph matrix_eq_zero_lem_168 hs hγ h_le_hyp_11758 h_le_hyp_4028 hc hτ hU hli f₀
  have val_fld_1558 := abelian_heights_le_lem_698 a β
  set S := polynomialRingsDef_442 0 (wittSubspaceDef_326 a β)
  have h_step_hyp_146 : absDef_278 a β = S ^ 4 := rfl
  set A := absDef_278 a β
  have hSA : S ≤ A := by rw [h_step_hyp_146]; exact Nat.le_self_pow (by norm_num) S
  have h_le_hyp_12822 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [h_step_hyp_146]; ring
  have h_step_hyp_11468 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := h_le_hyp_4028.1
  have hX : 2 ≤ X := h_le_hyp_4028.2.2.1
  have h_mem_hyp_1718 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    h_step_hyp_11468.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have val_fld_5846 : S ≤ size L :=
    hSA.trans (h_le_hyp_11758.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h_step_hyp_47216 : ∀ l, ConvexMeasurePermNs X (size L) (τ l) := by
    intro l
    obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := hτ l
    exact ⟨IsPolyCoeffNatDegLePred6.trans val_fld_5846, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) val_fld_5846))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have h_step_hyp_15146 : ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA h_le_hyp_11758 hX h_mem_hyp_1718 (fun k => (hc k).1) (h_step_hyp_47216 l)
  have h_step_hyp_3286 : ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 A 1 + sumDef_256 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + sumDef_256 A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (h_step_hyp_15146 l)
  obtain ⟨h_step_hyp_30842, hrows⟩ := schemes_curves_eq_lem_3492 hreg ℚ F 𝒢 𝒢' ε A X (L + sumDef_256 A 1) (Fin N) f₀ h_le_hyp_4028 h_step_hyp_15146
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (zmodDef_48 ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have abs_sum_le_lem_246 : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (zmodDef_48 ℚ 𝒢 _ c (τ l) hmem).2.1
  have h_step_hyp_44286 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, h_step_hyp_30842 l, eq_ratCast]
  have h_lin_indep_hyp_24 : 𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f₀).map Rat.cast := by
    have h_eq_hyp_9734 : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [h_eq_hyp_9734, hrows]
    ext i l
    simp [eq_ratCast]
  have coeff_ne_zero_of_val_lem : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [h_step_hyp_44286 l, h, Rat.cast_zero])
  have h_le_hyp_13070 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [h_step_hyp_146]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) matrix_eq_zero_lem_168 h_le_hyp_13070 hnum
  have h_le_hyp_3772 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [abs_sum_le_lem_246 l]
      _ ≤ A * J := hH
  rw [h_lin_indep_hyp_24] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact h_le_hyp_13070.trans h_le_hyp_12822, fun l => ⟨h_step_hyp_3286 l, coeff_ne_zero_of_val_lem l⟩⟩, h_le_hyp_3772⟩,
    lin_indep_prop_of_matrix_lem_6 _ hli, h_step_hyp_44286, h_lin_indep_hyp_24⟩

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
