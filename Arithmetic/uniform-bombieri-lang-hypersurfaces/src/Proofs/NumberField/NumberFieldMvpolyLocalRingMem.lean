module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs4368

namespace AuxNs1115

open aux_sym_5167.V.aux_sym_956 IsLocalRing

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_mem_lem [NumberField k] [CharZero K] (O : ValuationSubring K) (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) (c : k) :
    algebraMap k K c ∈ O := by
  let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by
    simpa using hO q
  have hc : IsIntegral O (algebraMap k K c) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
  exact hy ▸ y.2

theorem of_alg_hom_lem_187 (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O)
    {ι : Type} (z : ι → O) (P : MvPolynomial ι k) :
    letI : Algebra k (ResidueField O) :=
      ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
    O.valuation (MvPolynomial.aeval (fun i => (z i : K)) P) = 1 ↔
      MvPolynomial.aeval (fun i => residue O (z i)) P ≠ 0 := by
  let φ : k →+* O := (algebraMap k K).codRestrict O hk
  let _ : Algebra k (ResidueField O) := ((residue O).comp φ).toAlgebra
  have hK : ((MvPolynomial.eval₂ φ z P : O) : K) = MvPolynomial.aeval (fun i => (z i : K)) P :=
    MvPolynomial.eval₂_comp_left (algebraMap O K) φ z P
  have hR : residue O (MvPolynomial.eval₂ φ z P) = MvPolynomial.aeval (fun i => residue O (z i)) P :=
    MvPolynomial.eval₂_comp_left (residue O) φ z P
  rw [← hK, ← hR, ← O.valuation_eq_one_iff, residue_ne_zero_iff_isUnit]

end AuxNs1115

open aux_sym_5167.V.aux_sym_956 IsLocalRing AuxNs1115

theorem aux_lem_2553 : AuxNs1115 := by
  intro k K _ _ _ _ _ n O hO
  obtain ⟨hQ, htop, z, hz, aux_sym_1515⟩ := hO
  have hk : ∀ c : k, algebraMap k K c ∈ O := alg_hom_mem_lem O hQ
  refine ⟨hk, htop, z, hz, fun P hP => ?_⟩
  let z' : Fin (n - 1) → O := fun i => ⟨z i, hz i⟩
  let ψ : k →+* ResidueField O := (residue O).comp ((algebraMap k K).codRestrict O hk)
  let _ : Algebra k (ResidueField O) := ψ.toAlgebra
  let _ : Algebra ℚ (ResidueField O) := (ψ.comp (algebraMap ℚ k)).toAlgebra
  have : IsScalarTower ℚ k (ResidueField O) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hind : AlgebraicIndependent ℚ fun i => residue O (z' i) := by
    refine algebraicIndependent_iff.2 fun Q h_step_17208 => by_contra fun aux_sym_8036 => ?_
    have h1 := aux_sym_1515 Q aux_sym_8036
    rw [← MvPolynomial.aeval_map_algebraMap k] at h1 h_step_17208
    exact (of_alg_hom_lem_187 O hk z' _).1 h1 h_step_17208
  have h_step_14974 : AlgebraicIndependent k fun i => residue O (z' i) := hind.extendScalars k
  exact (of_alg_hom_lem_187 O hk z' P).2 fun h0 => hP (algebraicIndependent_iff.1 h_step_14974 P h0)

end aux_sym_5167.AuxNs416.AuxNs4368
