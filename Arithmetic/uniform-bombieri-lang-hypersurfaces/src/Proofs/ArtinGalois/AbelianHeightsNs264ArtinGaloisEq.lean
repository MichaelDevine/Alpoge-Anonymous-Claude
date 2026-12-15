import Proofs.MatrixLinear.AbelianHeightsNs264ArtinGaloisMem
import Proofs.ArtinGalois.AbelianHeightsNs264DoublingConvexMeasureExists
import Proofs.ArtinGalois.CurvesArtinGalois2004
import Proofs.ArtinGalois.CurvesPolynomialRingsEq
import Proofs.MatrixLinear.CurvesLinIndep78
import Proofs.ArtinGalois.CurvesArtinGaloisSubmodule
import Proofs.MatrixLinear.CurvesArtinGaloisMem
import Proofs.CoreArithmetic.CurvesCoreArithmeticEqPart4
import Proofs.MatrixLinear.CurvesHomogeneousMvpolyPolySupp
import Proofs.WittSubspace.CurvesValuesTensorLiouvilleEq
import Proofs.CoreArithmetic.CurvesSchemesCurvesNs32
import Proofs.CoreArithmetic.CoreArithmeticNs3454MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs3454CoreArithmeticEq

noncomputable section

namespace Arithmetic2.AbelianHeightsNs264

open Polynomial IntermediateField Module V V.EffectiveForm Corollaries.Curves

theorem artin_galois_eq_lem_2352 : ArtinGaloisNs304.IsInjNatDegEqPred :=
  have h := matrix_linear_eq_lem_8142 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88 (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)
  ArtinGaloisNs304.MatrixLinearNs2762 h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem matrix_linear_le_lem_1288 [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : MatrixLinearNs232 k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | Specialises x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ genus k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := artin_galois_eq_lem_1848 k K h _ hx
  have := ArtinGaloisNs304.MatrixLinearNs2762.matrix_linear_finite_lem_22 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := mvpoly_poly_sum_exists_lem_48 hx int
  have hG : IsModel G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, deriv_sum_eq_of_coeff_lem⟩ := core_arithmetic_eq_lem_2902 k K L h
  obtain ⟨D, D₁, D₂⟩ := deriv_sum_eq_of_coeff_lem 0 𝓑.D
  have hGE := MatrixLinearHomogeneousNs.matrix_linear_prop_of_lin_indep_lem_12 emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.prop_fld_716) hG
  obtain ⟨Γ, hΓ⟩ := CoreArithmeticNs3454.core_arithmetic_eq_lem_10258 (artin_galois_eq_lem_8852 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88) (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88) SchemesCurvesNs32
    CoreArithmeticNs3454.matrix_linear_eq_lem_192 k K G _ u h hG
  let z : CoreArithmeticNs62 k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : genus L E = genus k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [MatrixLinearHomogeneousNs.matrix_linear_eq_lem_10004 z fun c => by simp [CoreArithmeticNs62.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := ideal_mem_of_mvpoly_poly_lem (artin_galois_eq_lem_2352 L E hE (show genus L E ≤ 1 by omega) (matrix_linear_eq_lem_14026 hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem artin_galois_eq_lem_6768 : ArtinGaloisNs960 := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := artin_galois_eq_lem_1848 k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := WittSubspaceValuesNs4.matrix_linear_prop_of_ideal_prime_lem_10 (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88) 𝓑
    (matrix_linear_le_lem_1288 (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.prop_fld_716, h⟩

end Arithmetic2.AbelianHeightsNs264
