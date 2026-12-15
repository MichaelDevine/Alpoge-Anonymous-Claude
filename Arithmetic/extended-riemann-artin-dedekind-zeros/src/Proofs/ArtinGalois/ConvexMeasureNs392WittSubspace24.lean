module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesRep8

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs392

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace ArtinGaloisNs1184

variable (L M) in
noncomputable def wittSubspaceDef_24 : artinGaloisDef_436 K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp artinGaloisDef_990

theorem surj_eq_lem_68 : Function.Surjective (artinGaloisDef_990 (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem surj_eq_lem_70 : Function.Surjective (wittSubspaceDef_24 (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := surj_eq_lem_68 (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem det_eq_of_finrank_lem (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end ArtinGaloisNs1184

open ArtinGaloisNs1184

theorem RepFinrankRepStruct (hI : RepFinrankStruct6) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = repDef_8 M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (artinGaloisDef_436 K M) V := MonoidHom.comp ρ (wittSubspaceDef_24 L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := surj_eq_lem_70 (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (wittSubspaceDef_24 L M x)
  obtain ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (artinGaloisDef_436 K M) V τ
  refine ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem artin_galois_eq_of_rep_finrank_lem_2 [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : artinGaloisDef_436 K M →* ℂˣ, ∀ g, repDef_8 M ρ g = artinGaloisDef_1276 (artinGaloisDef_436 K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (wittSubspaceDef_24 L M)), fun g => ?_⟩
  refine congrArg (fun F => combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) F g) (funext fun h => ?_)
  simp only [galoisDef_2, zetaLseriesDef_10, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact det_eq_of_finrank_lem h1 _

end ArtinDedekindLSeries.ConvexMeasureNs392
