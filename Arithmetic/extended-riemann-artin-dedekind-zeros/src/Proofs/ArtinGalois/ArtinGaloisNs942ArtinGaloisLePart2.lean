module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLe
public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGalois886
public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGalois220
public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs1014CoreArithmeticMem
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2526 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 (ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (F.artinGaloisDef_1102)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := CoreArithmeticNs1014.flat hH
  obtain ⟨c₂, h₂⟩ := CoreArithmeticNs1014.small hH
  obtain ⟨c₃, h₃⟩ := CoreArithmeticNs1014.IsMatrixLePred24 hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.ConvexMeasureSitesNs2 (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.ConvexMeasureSitesNs2 c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.ConvexMeasureSitesNs2 c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, h_step_hyp_13302, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have h_ne_zero_hyp_1368 : E.A ≠ 0 := by
    have hβ := E.g.val_fld_5168
    have IsConvexMeasureExistsPred82 : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ IsConvexMeasureExistsPred82)).ne'
  have hR' : ∀ i, CoreArithmeticNs1014.IsArtinGaloisLtPred60 F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [CoreArithmeticNs1014.IsArtinGaloisLtPred60, dif_neg hi]
      exact h_step_hyp_13302.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, core_arithmetic_prop_lem_1546 (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using h_step_hyp_13302.zero
    | succ n ih =>
      rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_step_hyp_13302 (fun i _ => hu i)]
      exact h_step_hyp_13302.box _ ih _ (hu n)
  have core_arithmetic_prop_lem_1342 : ∀ j, CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.artinGaloisDef_1102 ∈ 𝒦 := h_step_hyp_13302.smul _ _ hτ
  have h_eq_hyp_7968 : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := CombinatoricsGraphVarNs.convex_measure_eq_lem_5384 h_step_hyp_13302 hx hy h_step_hyp_13302.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F j = CoreArithmeticNs1014.IsArtinGaloisLtPred60 F j ⊞₂ CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold CoreArithmeticNs1014.IsMatrixLinearExistsPred212
    rw [hn, hn', CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_1084 h_step_hyp_13302 (fun i _ => hR' _), zero_add]
    congr 1
    apply CombinatoricsGraphVarNs.convex_measure_eq_lem_5068
    intro i _
    congr 1
    omega
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.prop_fld_1690
  have key : E.S.b F.B (E.S.nu_2 (E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F 0 ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.nu_2 (E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F F.S.r ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102))) :=
    CoreArithmeticNs1014.artin_galois_le_lem_466 E.indep F.B hB F.S.r (CoreArithmeticNs1014.IsArtinGaloisLtPred60 F) (CoreArithmeticNs1014.IsArtinGaloisLtPred60 F) (CoreArithmeticNs1014.wt F)
      (fun j => E.S.nu_2 (E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F j ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102)))
      (fun j hj => CoreArithmeticNs1014.IsCoreArithmeticMemPred22 E F j hj) hw hap
      (fun j hj => by
        show E.S.nu_2 (E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F j ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102)) =
          E.S.nu_2 (E.A • (CoreArithmeticNs1014.IsArtinGaloisLtPred60 F j ⊞₂ (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F (j + 1) ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102)))
        rw [hsplit j hj, h_eq_hyp_7968 _ _ _ (hR' j) (core_arithmetic_prop_lem_1342 _) ht])
      (fun j _ => rfl)
  have err := CoreArithmeticNs1014.artin_galois_le_lem_2512 k E hk F.S.r h_lin_indep_hyp_70
  have hlast : E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F F.S.r ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102) = F.artinGaloisDef_1102 := by
    simp [CoreArithmeticNs1014.IsMatrixLinearExistsPred212, smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_1368]
  have h_eq_hyp_6100 : E.A • (CoreArithmeticNs1014.IsMatrixLinearExistsPred212 F 0 ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102) = ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102 := by
    rw [convex_measure_eq_lem_5054, smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_1368, one_smul]
    congr 1
    unfold ArtinGaloisNs942.artinGaloisDef_738 SchemesCurvesNs564.artinGaloisDef_332 CoreArithmeticNs1014.IsMatrixLinearExistsPred212
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h_step_hyp_13302 (fun i _ => hR' i)]
    apply CombinatoricsGraphVarNs.convex_measure_eq_lem_5068
    intro i _
    rw [CoreArithmeticNs1014.IsArtinGaloisLtPred60, dif_pos i.isLt]
  rw [hlast, h_eq_hyp_6100] at key
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
