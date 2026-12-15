import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem witt_subspace_mem_of_ideal_lem_6 (S : Finset (Ideal (𝓞 K))) (x : 𝓞 K) (u : Kˣ) (hu : (u : K) = (x : K))
    (hx : ∀ q : Ideal (𝓞 K), q.IsMaximal → Ideal.span {x} ≤ q → q ∈ S) :
    u ∈ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S := by
  classical
  simp only [ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4, Subgroup.mem_iInf]
  rintro q ⟨hqm, h_mem_hyp_2486⟩
  apply Subgroup.subset_closure
  refine ⟨x, 1, ?_, ?_, ?_, ?_⟩
  · intro hxq
    exact h_mem_hyp_2486 (hx q hqm ((Ideal.span_singleton_le_iff_mem q).2 hxq))
  · intro h1
    exact hqm.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  · simp [hu]
  · simp

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
