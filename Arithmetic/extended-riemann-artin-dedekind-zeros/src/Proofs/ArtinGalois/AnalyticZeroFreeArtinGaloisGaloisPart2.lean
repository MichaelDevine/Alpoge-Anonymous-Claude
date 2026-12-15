module

public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdeal
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisGalois

@[expose] public section

namespace AnalyticZeroFree

open NumberField

theorem artin_galois_prop_of_galois_lem_6
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ConvexMeasureNs632 (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ) :
    AllNumberFieldsZeroFreeAboveHalf := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := galois_mem_lem_6 K
  have hK' := artin_galois_prop_of_galois_lem_26 L K' (h L)
  unfold HasRightHalfZeroFreeContinuation at hK' ⊢
  rwa [dedekind_zeta_eq_lem_4 e]

end AnalyticZeroFree
