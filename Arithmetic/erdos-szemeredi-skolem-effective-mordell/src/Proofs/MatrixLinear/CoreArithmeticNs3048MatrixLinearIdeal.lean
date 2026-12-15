module
public import Proofs.SchemesCurves.CoreArithmeticNs3048ModuleSchemesCurvesExists
public import Proofs.PolynomialRings.CoreArithmeticNs3048MvpolyPolyMvpoly

@[expose] public section

namespace CoreArithmeticNs3048

theorem matrix_linear_prop_of_ideal_lem_32 {k P C ι : Type*} [CommRing k] [CommRing P] [CommRing C]
    [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    [Algebra.FinitePresentation P C]
    (D : ι → Derivation k P P) (E : ι → Derivation k C C)
    (hE : ∀ i p, E i (algebraMap P C p) = algebraMap P C (D i p))
    (T : Submonoid C) (C' : Type*) [CommRing C'] [Algebra C C'] [Algebra P C']
    [IsScalarTower P C C'] [IsLocalization T C'] [Algebra.FormallySmooth P C']
    (hT : ∀ J : Ideal C, (∀ i, ∀ c ∈ J, E i c ∈ J) → (∃ t ∈ T, t ∈ J) → J = ⊤) :
    Algebra.Smooth P C := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType P C)
  let : Algebra (MvPolynomial (Fin n) P) C := φ.toRingHom.toAlgebra
  have : IsScalarTower P (MvPolynomial (Fin n) P) C :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (φ.commutes p).symm
  have : Algebra.Smooth P (MvPolynomial (Fin n) P) := {}
  have hφ' : Function.Surjective (algebraMap (MvPolynomial (Fin n) P) C) := hφ
  choose E' h_step_hyp_22614 h_eq_hyp_6106 using fun i ↦ mvpoly_poly_eq_lem_426 φ hφ (D i) (E i) (hE i)
  set I := RingHom.ker (algebraMap (MvPolynomial (Fin n) P) C)
  set J₀ := idealIdealDef_48 P I
  have hJ₀ : ∀ i, ∀ s ∈ J₀, E' i s ∈ J₀ := fun i s hs ↦
    matrix_linear_mem_of_ideal_lem_38 (E' i) (fun p ↦ ⟨D i p, (h_step_hyp_22614 i p).symm⟩)
      (fun f hf ↦ by
        change φ (E' i f) = 0
        rw [h_eq_hyp_6106, show φ f = 0 from hf, map_zero])
      hs
  have matrix_eq_zero_lem_168 : J₀.map φ = ⊤ := by
    refine hT _ (fun i c hc ↦ ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hc
      rw [← h_eq_hyp_6106]
      exact Ideal.mem_map_of_mem φ (hJ₀ i s hs)
    · obtain ⟨c, hc, h_card_hyp_30⟩ := schemes_curves_exists_of_surj_lem_6 (P := P) hφ' T C'
      exact ⟨_, h_card_hyp_30, Ideal.mem_map_of_mem φ hc⟩
  obtain ⟨s, hs, hs1⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp
    (matrix_eq_zero_lem_168 ▸ Submodule.mem_top : (1 : C) ∈ J₀.map φ)
  have h1 : (1 : MvPolynomial (Fin n) P) ∈ J₀ := by
    have hI : 1 - s ∈ I := by
      change φ (1 - s) = 0
      rw [map_sub, hs1, map_one, sub_self]
    simpa using J₀.add_mem hs (ideal_le_lem_108 I hI)
  have := schemes_curves_prop_of_surj_lem_20 hφ' h1
  exact {}

end CoreArithmeticNs3048
