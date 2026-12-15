module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial KaehlerDifferential

private theorem schemes_curves_eq_lem_2102 (k K : Type) [Field k] [Field K]
    [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : AlgebraicIndependent k x)
    (htop : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  let _ : Algebra (MvPolynomial (Fin g) k) K :=
    (aeval x : MvPolynomial (Fin g) k →ₐ[k] K).toRingHom.toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p, algebraMap (MvPolynomial (Fin g) k) K p = aeval x p := fun _ => rfl
  have _ : IsScalarTower k (MvPolynomial (Fin g) k) K :=
    IsScalarTower.of_algebraMap_eq fun r => by rw [mvpoly_poly_coeff_eq_lem_106, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin g) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependent_iff_injective_aeval.1 hx)
  have _ : IsFractionRing (MvPolynomial (Fin g) k) K := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range x) := htop ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k x z).1 hz
    exact ⟨r, s, hrs⟩
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin g) k) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin g) k))
  have hb := isBaseChange_of_formallyEtale k (MvPolynomial (Fin g) k) K
  refine ⟨hb.basis (mvPolynomialBasis k (Fin g)), fun j => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, mvpoly_poly_coeff_eq_lem_106, aeval_X]

private theorem schemes_curves_eq_lem_2590 (k K : Type) [Field k] [CharZero k]
    [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : IsTranscendenceBasis k x) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  set E := IntermediateField.adjoin k (Set.range x)
  let y : Fin g → E := fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp E.val hx.1
  have htop : IntermediateField.adjoin k (Set.range y) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin k (Set.range y)).map E.val = E := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : K) ∈ (IntermediateField.adjoin k (Set.range y)).map E.val := mvpoly_poly_coeff_eq_lem_106.ge z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have h_step_hyp_34710 : w = z := Subtype.ext hwz
    exact h_step_hyp_34710 ▸ hw
  obtain ⟨b₀, hb₀⟩ := schemes_curves_eq_lem_2102 k E g y hy htop
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have hb := isBaseChange_of_formallyEtale k E K
  refine ⟨hb.basis b₀, fun j => ?_⟩
  rw [IsBaseChange.basis_apply, hb₀, map_D]
  rfl

private theorem det_eq_lem_240 {F V N : Type} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup N] [Module F N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι F V) (f : V [⋀^ι]→ₗ[F] N) (v : ι → V) : f v = e.det v • f e := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_
  have h := congrArg (fun G => G v) ((φ.compAlternatingMap f).eq_smul_basis_det e)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

private theorem schemes_curves_ne_zero_lem_112 {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Module.Basis (Fin n) F V) : exteriorPower.ιMulti F n ⇑b ≠ 0 := by
  intro h
  have h₁ := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det ⇑b
  rw [h, map_zero, Module.Basis.det_self] at h₁
  exact zero_ne_one h₁

theorem schemes_curves_eq_lem_2972 : IsArtinGaloisExistsPred166 := by
  intro g L E _ _ _ _ m m'
  obtain ⟨b, hb⟩ := schemes_curves_eq_lem_2590 L E g
    (fun j => (m.coord j : E)) m.isTranscendenceBasis
  obtain ⟨b', hb'⟩ := schemes_curves_eq_lem_2590 L E g
    (fun j => (m'.coord j : E)) m'.isTranscendenceBasis
  have hc : (m.coeff : E) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hc' : (m'.coeff : E) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  have sumDef_264 : m.sum_eq_lem_32 = (m.coeff : E) • exteriorPower.ιMulti E g ⇑b := by
    rw [AbelianHeightsNs168.sum_eq_lem_32, show (fun j => D L E (m.coord j : E)) = ⇑b from (funext hb).symm]
  have h_step_hyp_15798 : m'.sum_eq_lem_32 = (m'.coeff : E) • exteriorPower.ιMulti E g ⇑b' := by
    rw [AbelianHeightsNs168.sum_eq_lem_32, show (fun j => D L E (m'.coord j : E)) = ⇑b' from (funext hb').symm]
  have h_step_hyp_7510 : exteriorPower.ιMulti E g ⇑b = b'.det ⇑b • exteriorPower.ιMulti E g ⇑b' :=
    det_eq_lem_240 b' (exteriorPower.ιMulti E g) ⇑b
  have diff_det_eq_of_matrix_lem_6 : b'.det ⇑b ≠ 0 := by
    intro h
    apply schemes_curves_ne_zero_lem_112 b
    rw [h_step_hyp_7510, h, zero_smul]
  refine ⟨?_, (m.coeff : E) * b'.det ⇑b / m'.coeff, ?_, ?_⟩
  · rw [sumDef_264]
    exact smul_ne_zero hc (schemes_curves_ne_zero_lem_112 b)
  · exact div_ne_zero (mul_ne_zero hc diff_det_eq_of_matrix_lem_6) hc'
  · rw [sumDef_264, h_step_hyp_15798, h_step_hyp_7510, smul_smul, smul_smul, div_mul_cancel₀ _ hc']

end Arithmetic2.AbelianHeights
