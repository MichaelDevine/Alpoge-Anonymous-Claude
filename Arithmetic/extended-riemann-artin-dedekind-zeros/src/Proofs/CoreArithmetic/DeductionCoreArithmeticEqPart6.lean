import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.WittSubspaceNs668ArtinGaloisStruct464
import Proofs.WittSubspace.WittSubspaceNs668WittSubspace648

namespace Deduction

theorem core_arithmetic_eq_lem_7270 : Statement2 → ArtinGaloisStruct504 := by
  intro h_eq_hyp_6606 K _ _ c
  obtain ⟨M, _, _, h⟩ := Deduction.WittSubspaceNs668.ArtinGaloisStruct464 c
  exact Deduction.WittSubspaceNs668.witt_subspace_prop_lem_648 h_eq_hyp_6606 h

end Deduction
