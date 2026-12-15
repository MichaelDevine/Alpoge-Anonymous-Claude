import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.ArtinGaloisNs2512IdealPrimeExists

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_4426 : MvpolyPolyStruct78 := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := SmoothHypersurfaces.ArtinGaloisNs2512.SchemesCurvesNs32 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := witt_subspace_eq_lem_2272 F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end ProjectiveVarieties
