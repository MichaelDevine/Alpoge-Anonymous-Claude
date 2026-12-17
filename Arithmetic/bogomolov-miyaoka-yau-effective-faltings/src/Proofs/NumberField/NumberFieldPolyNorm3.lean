import Proofs.WittVector.WittNumberFieldMvpoly36
import Proofs.General.AuxLemmas282
import Proofs.Polynomial.PolyMatrixFinrankEq2
import Proofs.NumberField.NumberFieldMvpolyPolyLe12

noncomputable section
namespace aux_sym_5167.AuxNs403
open NumberField Polynomial D

theorem aux_lem_12067 {c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ} (h1 : AuxNs3742 c1) (h3 : wittNumberFieldMvpolyDef_21 aux_sym_10146)
    (h4 : auxDef_11619 c1 aux_sym_10146 aux_sym_4544) (h5 : numberFieldDef_182 aux_sym_4544) : wittNumberFieldMvpolyDef_11 (D.auxDef_4765 c1 aux_sym_10146 aux_sym_4544) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_step_34892 hJt
  obtain ⟨aux_sym_1538, hX1, hXD, aux_sym_4595⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_step_29876 : ((D.auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (0 + Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam < aux_sym_4157.ht t := by
    rw [zero_add]
    exact h_step_34892
  have h_step_7475 : c1 a N d ≤ D.auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (aux_le_lem_8764 c1 aux_sym_10146 aux_sym_4544 a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * numberFieldLogDef_18 G α β lam ≤
      ((D.auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (0 + Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_7475) (by linarith)
  rcases aux_sym_4595 with h_step_41736 | ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_7610, h_step_40165, hz, hlo, aux_sym_10764, hm0, h_step_18726,
    aux_sym_3145, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * numberFieldLogDef_18 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by linarith
  obtain ⟨E₃, aux_sym_3652, h_step_21444, h_step_29144⟩ := h3 a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 _ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  have h_step_19906 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by
    simpa [wt] using hz 0
  have h_step_21560 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_step_4308, h_step_11519, h_step_3645, h_step_36968⟩ := h5 a N d F hd aux_sym_5294 m0 z E₃ _ _ hΛ hL aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_19906 h_step_21560 hm0 h_step_18726 aux_sym_3145 hxz
    (fun q => (h_step_40165 q).2.2)
  obtain ⟨h_step_15765, -, h_step_12133, aux_sym_9943, h_step_31128, h_step_47702, h_step_14453, h_step_1968, h_step_13788, h_step_33369, h_step_18418⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 aux_sym_1538 (numberFieldLogDef_18 G α β lam) (aux_sym_4157.ht t) (aux_sym_17 (Algebra.norm ℤ (z 0))) (aux_sym_17 E) hX1 h_step_29876 hlo aux_sym_10764
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have h_step_16957 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t = J at *
  generalize (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam) / J = τ at *
  refine ⟨J, aux_sym_5294, m0, z, τ, E, h_step_16957, ?_, h_step_31128, ?_, ?_, h_step_13788, h_step_33369, h_step_4308, h_step_18418, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_step_12133
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_step_47702
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_step_40165 i).1, fun m => ?_, (h_step_40165 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_step_40165 i).2.1 m) (Nat.cast_nonneg Q)) aux_sym_9943
  · intro p _ σ h_step_41104 hkp
    obtain ⟨h_step_22821, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩ := h_step_36968 p σ h_step_41104
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_step_41104 (dvd_trans h h_step_11519)
    exact ⟨_, _, _, h_step_22821, h_step_29144 p σ hp3 hkp, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩

theorem aux_lem_6957 : auxDef_3134 := fun hs hq =>
  aux_lem_12067 (aux_lem_22356 (aux_lem_6818 hs) hq)
    (aux_lem_9876 (aux_lem_30315 aux_lem_29023 aux_lem_6817 hs)
      (aux_lem_19264 aux_lem_19160 aux_lem_29557 aux_lem_29023 aux_lem_23543 aux_lem_7209))
    (aux_lem_18021 _ _ _) (aux_lem_5756 aux_lem_6817 hs)

end aux_sym_5167.AuxNs403
