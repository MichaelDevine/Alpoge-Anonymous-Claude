module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois902
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois986
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs3072Zmod242
public import Proofs.ArtinGalois.ArtinGaloisNs3072SumNeZero
public import Proofs.ArtinGalois.ArtinGaloisNs3072WittSubspace534

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1422 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a s : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s →
      E.ArtinGaloisNs1166 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, core_arithmetic_eq_lem_7230⟩ := artin_galois_le_lem_2 (L := L) k
  obtain ⟨k₂, c₂, IsTensorLiouvillePropPred10⟩ := core_arithmetic_prop_lem_1624 (L := L) 0 k₁
  obtain ⟨k₃, c₃, h_eq_hyp_1620⟩ := ArtinGaloisNs3072.wittSubspaceDef_534 (L := L) k₂
  obtain ⟨c₄, h_step_hyp_47996⟩ := ArtinGaloisNs3072.sum_ne_zero_of_abs_lem (L := L) k₂
  obtain ⟨h_step_hyp_20200, hframe⟩ := ArtinGaloisNs3072.matrixDef_10 (L := L)
  obtain ⟨c₆, h_eq_hyp_5914⟩ := ArtinGaloisNs3072.artin_galois_le_lem_3760 (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max h_step_hyp_20200 c₆)))), ?_⟩
  intro E hE m r a s hm h_mem_hyp_2948 hmn ha hs hr hle h_mem_hyp_2456
  have h₁ : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.ConvexMeasureSitesNs2 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.ConvexMeasureSitesNs2 c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.ConvexMeasureSitesNs2 h_step_hyp_20200 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.ConvexMeasureSitesNs2 c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine core_arithmetic_eq_lem_7230 E h₁ m r a hm h_mem_hyp_2948 hmn ha hr ?_
  intro h_step_hyp_57970
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, h_eq_hyp_5926, h_eq_hyp_7634, hD, h_le_hyp_4372, h_step_hyp_21050, h_step_hyp_41038, h_step_hyp_44308, h_step_hyp_44110, h_step_hyp_33602,
    h_step_hyp_14352⟩ := hframe E h₅ m r a hm h_mem_hyp_2948 hmn ha hr h_step_hyp_57970
  have matrix_eq_lem_1888 : E.ArtinGaloisNs1154 m s E.top := (h_eq_hyp_5914 E h₆ m r s hm h_mem_hyp_2948 hmn hs hr h_step_hyp_57970).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact IsTensorLiouvillePropPred10 E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D) hcard hm h_mem_hyp_2948 hmn ha hr (fun _ => matrix_eq_lem_1888) hU hA₁ hA₂ h_eq_hyp_5926 h_eq_hyp_7634
    (h_step_hyp_47996 E h₄ m r a s hm h_mem_hyp_2948 hmn ha hs hr h_step_hyp_57970 D W h_le_hyp_4372)
    (h_eq_hyp_1620 E h₃ m r a s hm h_mem_hyp_2948 hmn ha hs hr hle h_mem_hyp_2456 h_step_hyp_57970 D D₁ A₁ W hD h_step_hyp_21050 hA₁ h_step_hyp_44308 h_step_hyp_33602)
    (h_eq_hyp_1620 E h₃ m r a s hm h_mem_hyp_2948 hmn ha hs hr hle h_mem_hyp_2456 h_step_hyp_57970 D D₂ A₂ W hD h_step_hyp_41038 hA₂ h_step_hyp_44110 h_step_hyp_14352) h_step_hyp_57970

end ArtinDedekindLSeries.SchemesCurvesNs564

end
