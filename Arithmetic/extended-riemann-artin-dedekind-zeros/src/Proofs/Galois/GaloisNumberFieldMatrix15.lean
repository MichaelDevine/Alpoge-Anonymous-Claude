module

public import Proofs.Galois.GaloisNumberFieldAlgHom20

@[expose] public section

namespace aux_sym_10207.AuxNs1394

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace GaloisNumberFieldNs53

variable (L M) in
noncomputable def aux_decl_284 : algHomSubgroupDef_2 K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp auxDef_8459

theorem aux_surjective_lem_71 : Function.Surjective (auxDef_8459 (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem aux_surjective_lem_75 : Function.Surjective (aux_decl_284 (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := aux_surjective_lem_71 (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem det_trace_eq_of_finrank_lem (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end GaloisNumberFieldNs53

open GaloisNumberFieldNs53

theorem finrank_complex_eq_lem_20 (hI : finrankSubgroupComplexDef) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = algHomComplexDef_18 M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (algHomSubgroupDef_2 K M) V := MonoidHom.comp ρ (aux_decl_284 L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := aux_surjective_lem_75 (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (aux_decl_284 L M x)
  obtain ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (algHomSubgroupDef_2 K M) V τ
  refine ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem complex_eq_of_finrank_lem [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : algHomSubgroupDef_2 K M →* ℂˣ, ∀ g, algHomComplexDef_18 M ρ g = subgroupComplexDef_12 (algHomSubgroupDef_2 K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (aux_decl_284 L M)), fun g => ?_⟩
  refine congrArg (fun F => subgroup_complex_aux (algHomSubgroupDef_2 K M) F g) (funext fun h => ?_)
  simp only [complexDef_201, complexDef_448, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact det_trace_eq_of_finrank_lem h1 _

end aux_sym_10207.AuxNs1394
