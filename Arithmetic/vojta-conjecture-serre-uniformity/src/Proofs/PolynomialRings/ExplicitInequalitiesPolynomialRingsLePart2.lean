import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.MatrixLinear.CoreMvpolyPolyCoeff
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Fintype (card)

private theorem polynomial_rings_le_lem_1206 {G : ℕ → ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)
  have hb2 : b ≤ G^[2] b := h.core_arithmetic_le_lem_262 2 b
  have h_eq_hyp_914 : 4 * b ≤ G^[3] b := h.tensor_liouville_le_lem_8 h4 hb2
  have prop_fld_1940 : k ≤ G^[3] b := hk.trans (h.core_arithmetic_le_lem_262 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.tensor_liouville_le_lem_8 h_eq_hyp_914 prop_fld_1940
  have hG : G (4 * b * k) ≤ G^[5] b := h.abelian_heights_le_lem_2 hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)) (by norm_num)
  exact h.log_le_lem_14 hG h1

private theorem polynomial_rings_eq_zero_lem_354 (F : Type) [Field F] [NumberField F] : logNorm (0 : 𝓞 F) = 0 := by
  simp [logNorm, Arithmetic2.artinGaloisDef]

theorem polynomial_rings_eq_lem_4596 : IsWittSubspaceEqPred410 := by
  intro hS G G' hL h_eq_hyp_5490 ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have abs_eq_lem_1206 : k ≤ b := by omega
  have hc : 0 < c := by omega
  have h_le_hyp_916 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have h_step_hyp_50392 : b ≤ c * k := by rw [h_step_hyp_13634]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [h_step_hyp_13634]
    exact hL.le (polynomial_rings_le_lem_1206 hL.1 abs_eq_lem_1206) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M polynomial_rings_eq_lem_5442 hz hr hg hM h_matrix_hyp_10
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, h_eq_hyp_9320⟩ := hS F
  have h_le_hyp_7098 := scale _ polynomial_rings_eq_lem_5442
  have val_fld_5668 : 1 ≤ mvpolyPolyIdealDef_30 (G' b) F := (h_eq_hyp_9320 _).1
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [h_step_hyp_13634]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_hyp_4674 : J ≤ c * J := by nlinarith
  have h_le_hyp_8190 : (k : ℝ) ≤ b := Nat.cast_le.2 abs_eq_lem_1206
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_step_hyp_39864 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have h_finrank_le_hyp_52 : artinGaloisDef_10 Q F ≤ c * J := by
    obtain ⟨-, h_step_hyp_7972, hmono⟩ := h_eq_hyp_9320 Q
    have h_step_hyp_18768 := hmono (G' b) (by omega)
    rw [h_step_hyp_7972]
    nlinarith
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, h_step_hyp_34084⟩ := h_eq_hyp_5490 F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) h_finrank_le_hyp_52 z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_hyp_916, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHeightFinrankDef_2 ((r i).coeff a) := Arithmetic2.WittSubspaceNs70.log_height_ne_zero_lem_4 _
      have h2 : (Q : ℝ) * logHeightFinrankDef_2 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_le_hyp_4674)
    (fun j hj => by
      obtain ⟨hg1, h_le_hyp_8336, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_hyp_916, fun h0 => ?_, div_nonneg h_le_hyp_8336 hcpos.le, ?_⟩
      · rw [h0, polynomial_rings_eq_zero_lem_354, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_step_hyp_39864]
          field_simp
        have e₂ : (g j : ℝ) * (logNorm (z (u j)) / (c * J)) = (g j * (logNorm (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_hyp_39864]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_le_hyp_4674 h_lt_hyp_1466.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_not_hyp_164, lt_of_le_of_lt h_le_hyp_916 hkp, fun P hP =>
    h_step_hyp_34084 P (Arithmetic2.WittSubspaceWeightNs10.Core.matrix_linear_le_of_prime_lem_30 p _ n h_le_hyp_916 hcpos _ _ γ _ s hP)⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
