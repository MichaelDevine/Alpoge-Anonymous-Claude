module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem artin_galois_le_lem_466 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} {S : ConvexMeasureIncNs h c p} {𝒢 : Set (h.W.M.F × h.W.M.F)}
    {A : ℝ≥0} {ρ γ : ℝ} (hI : Indep S 𝒢 A ρ γ) (z : h.W.M.F) (hz : ConvexMeasurePermNs h.toExt ρ z) (r : ℕ)
    (y u w : ℕ → h.W.M.F) (pt : ℕ → S.X) (h_step_hyp_306 : ∀ j < r, (y j, u j) ∈ 𝒢)
    (hw : ∀ j < r, ConvexMeasurePermNs h.toExt ρ (w j)) (hap : ∀ j < r, CoreArithmeticNs1634 h.toExt {u j} {z, w j})
    (h0 : ∀ j < r, pt j = S.nu_2 (A • (u j ⊞₂ w j))) (h1 : ∀ j < r, pt (j + 1) = S.nu_2 (A • w j)) :
    S.b z (pt 0) - r * ((A : ℝ) * γ) ≤ S.b z (pt r) := by
  have key : ∀ n, n ≤ r → S.b z (pt 0) - n * ((A : ℝ) * γ) ≤ S.b z (pt n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < r := hn
      have ih' := ih hlt.le
      have hd := hI.drop (y n) (u n) (h_step_hyp_306 n hlt) z (w n) hz (hw n hlt) (hap n hlt)
      rw [← h0 n hlt, ← h1 n hlt] at hd
      push_cast
      calc S.b z (pt 0) - ((n : ℝ) + 1) * ((A : ℝ) * γ)
          = (S.b z (pt 0) - n * ((A : ℝ) * γ)) - (A : ℝ) * γ := by ring
        _ ≤ S.b z (pt n) - (A : ℝ) * γ := sub_le_sub_right ih' _
        _ ≤ S.b z (pt (n + 1)) := sub_le_comm.mp (abs_sub_le_iff.mp hd).1
  exact key r le_rfl

theorem artin_galois_le_lem_2512 (k : ℕ) (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 (k + 2)) (r : ℕ) (hr : (r : ℝ) ≤ E.Z) :
    (r : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  obtain ⟨-, hZT, hγ⟩ := hE
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hβ := E.g.val_fld_5168
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_diff_hyp).le
  have h_mem_hyp_2734 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := le_trans hZT (le_self_pow₀ hT (by omega))
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := le_trans hγ (inv_anti₀ (pow_pos h_diff_hyp _) h_mem_hyp_2734)
  rw [hA]
  calc (r : ℝ) * (E.g.β * E.Z * E.γ) ≤ E.Z * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        have h_le_hyp_1136 : 0 ≤ E.g.β * E.Z := (mul_pos hβ h_diff_hyp).le
        exact mul_le_mul hr (mul_le_mul_of_nonneg_left hγ' h_le_hyp_1136) (mul_nonneg h_le_hyp_1136 E.val_fld_704.le) h_diff_hyp.le
    _ = E.g.β * (E.Z ^ k)⁻¹ := by
        field_simp
        ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end
