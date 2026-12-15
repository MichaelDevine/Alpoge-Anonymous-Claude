import Mathlib

namespace ArtinGaloisNs790.SchemesCurvesNs92

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem IsCoreArithmeticEqPred10 : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem tendsto_iff_of_cont_lem_2 (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp IsCoreArithmeticEqPred10.continuous

theorem tendsto_iff_lem_6 {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  IsCoreArithmeticEqPred10.tendsto_nhds_iff.trans tendsto_pi_nhds

end ArtinGaloisNs790.SchemesCurvesNs92
