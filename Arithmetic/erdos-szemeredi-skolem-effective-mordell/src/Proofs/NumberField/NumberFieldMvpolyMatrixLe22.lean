import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial NumberField Module Matrix Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

private theorem aux_le_lem_6430 (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ auxDef_4738 0 (aux_sym_3113 a β) := by
  have aux_sym_5417 : Nat.log 2 (aux_sym_3113 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold aux_sym_3113
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold auxDef_4738
  rw [aux_sym_5417]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem lin_indep_of_matrix_lem_3 {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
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

theorem aux_lem_30981 : numberFieldMvpolyFinrankDef_59 := by
  intro hreg hsum aux_sym_9549 aux_sym_1515 F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph aux_sym_5952 hs hγ h_step_42221 h_step_14730 hc hτ hU hli f₀
  have aux_sym_2784 := aux_le_lem_6430 a β
  set S := auxDef_4738 0 (aux_sym_3113 a β)
  have h_step_109 : auxDef_6511 a β = S ^ 4 := rfl
  set A := auxDef_6511 a β
  have hSA : S ≤ A := by rw [h_step_109]; exact Nat.le_self_pow (by norm_num) S
  have h_step_46067 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [h_step_109]; ring
  have h_step_10068 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := h_step_14730.1
  have hX : 2 ≤ X := h_step_14730.2.2.1
  have h_step_21451 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    h_step_10068.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have aux_sym_9614 : S ≤ size L :=
    hSA.trans (h_step_42221.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h_step_41736 : ∀ l, aux_sym_270 X (size L) (τ l) := by
    intro l
    obtain ⟨aux_sym_8921, hnorm⟩ := hτ l
    exact ⟨aux_sym_8921.trans aux_sym_9614, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) aux_sym_9614))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have h_step_13377 : ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA h_step_42221 hX h_step_21451 (fun k => (hc k).1) (h_step_41736 l)
  have h_step_2846 : ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 A 1 + aux_sym_4185 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + aux_sym_4185 A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (h_step_13377 l)
  obtain ⟨h_step_27226, hrows⟩ := aux_sym_9549 hreg ℚ F 𝒢 𝒢' ε A X (L + aux_sym_4185 A 1) (Fin N) f₀ h_step_14730 h_step_13377
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (aux_sym_1515 ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have aux_sym_10642 : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (aux_sym_1515 ℚ 𝒢 _ c (τ l) hmem).2.1
  have h_step_39130 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, h_step_27226 l, eq_ratCast]
  have h_step_6840 : 𝒢'.aux_sym_6674 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.aux_sym_6674 𝒢.D f₀).map Rat.cast := by
    have h_step_55675 : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [h_step_55675, hrows]
    ext i l
    simp [eq_ratCast]
  have aux_sym_8036 : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [h_step_39130 l, h, Rat.cast_zero])
  have h_step_47116 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [h_step_109]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) aux_sym_5952 h_step_47116 hnum
  have h_step_13691 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [aux_sym_10642 l]
      _ ≤ A * J := hH
  rw [h_step_6840] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact h_step_47116.trans h_step_46067, fun l => ⟨h_step_2846 l, aux_sym_8036 l⟩⟩, h_step_13691⟩,
    lin_indep_of_matrix_lem_3 _ hli, h_step_39130, h_step_6840⟩

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
