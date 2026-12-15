import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs430

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def mvpolyPolySuppDef_80 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem coeff_eq_of_mvpoly_poly_lem_224 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (mvpolyPolySuppDef_80 ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [mvpolyPolySuppDef_80, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem sum_mem_of_mvpoly_poly_lem_108 (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    mvpolyPolySuppDef_80 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, mvpolyPolySuppDef_80 ψ (f i) := by
  ext d
  simp only [coeff_eq_of_mvpoly_poly_lem_224, coeff_sum, map_sum]

theorem matrix_linear_eq_of_mvpoly_poly_lem_456 (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    mvpolyPolySuppDef_80 ψ (P * g) = mvpolyPolySuppDef_80 ψ P * g := by
  ext d
  rw [coeff_eq_of_mvpoly_poly_lem_224, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_eq_of_mvpoly_poly_lem_224, hψ _ _ (hg _)]

end MatrixLinearNs430

theorem MatrixLinearNs430 : MvpolyPolyCoeffStruct54 := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap F L) G' = MatrixLinearNs430.mvpolyPolySuppDef_80 ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, MatrixLinearNs430.coeff_eq_of_mvpoly_poly_lem_224, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [mvpoly_poly_coeff_eq_lem_106, ← hc, MatrixLinearNs430.sum_mem_of_mvpoly_poly_lem_108, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have matrix_linear_eq_lem_10524 : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, MatrixLinearNs430.matrix_linear_eq_of_mvpoly_poly_lem_456 ψ _ hψ _ _ matrix_linear_eq_lem_10524, map_mul, hg0, mul_zero]

end Arithmetic2.ArtinGaloisNs2112
