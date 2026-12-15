module
public import Proofs.ArtinGalois.ArtinGaloisNs2570ArtinGaloisEq
public import Proofs.ArtinGalois.NeronArtinGalois180

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.ArtinGaloisNs2570
open Module

theorem core_arithmetic_eq_lem_7082 : IsArtinGaloisMemPred56 := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq polynomial_rings_eq_lem_148 hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := CoreArithmeticNs2758.schemes_curves_le_lem_68 β c φ
    (artin_galois_prop_lem_1260 p q hK hpq polynomial_rings_eq_lem_148) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.ArtinGaloisNs2570
