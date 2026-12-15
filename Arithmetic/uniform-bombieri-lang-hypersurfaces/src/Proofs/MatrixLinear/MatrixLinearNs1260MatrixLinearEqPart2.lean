import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.MatrixLinear.MatrixLinearNs258DisjointAbsPrime
import Proofs.MatrixLinear.MatrixLinearNs2412MatrixLinear284
import Proofs.PolynomialRings.MatrixLinearNs2412MatrixLinearNot

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1260
open Filter Submodule Set MatrixLinearNs258
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_eq_lem_10214 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  have := submoduleDef_248 ArtinGaloisStruct462 K
  ⟨h, matrixDef_8⟩

theorem matrix_linear_eq_lem_12498 : UniformBounds.IsPolynomialRingsEqPred1610 := by
  intro pow artin_galois_le_of_submodule_sum_lem Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  obtain ⟨W, hW⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨m, m1, c, l, b, E, V, F, polynomial_rings_eq_lem_1896, PolynomialRingsNs1206, MvpolyPolyStruct214, -, tac_step_4, hF, h⟩ := artin_galois_le_of_submodule_sum_lem Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem polynomial_rings_eq_lem_1896
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => tac_step_4 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, combinatoricsGraphDef_404, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := matrix_linear_eq_lem_10214 h_step_hyp_28236
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 L (Fin n) ι hι
  have r2 : PolynomialRingsNs1660 ArtinGaloisStruct462 R := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans polynomial_rings_iff_lem_218.fg)
  have matrix_linear_le_lem_238 : PolynomialRingsNs1660 ArtinGaloisStruct462 L := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans fL)
  obtain ⟨e, coreArithmeticDef_222, e0⟩ := (Submodule.ne_bot_iff E).1 PolynomialRingsNs1206
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW Ω L
    have fr : ∃ᶠ p in CombinatoricsGraphNs812, p % m = 1 := IsDisjointAbsPrimeEventuallyPred m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := (fr.and_eventually (linear_recurrence_eq_lem_486.and ((linear_recurrence_eq_lem_320 _ (finite_singleton (∏ i, ι i e))).and
      ((linear_recurrence_eq_lem_844 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (matrix_linear_prop_lem_232 combinatoricsGraphDef_404)).1.and ((hW.mem R e).and ev))))).exists
    refine matrix_linear_le_lem_512.2.2 ?_ (mem_span_singleton_self _)
    rw [core_arithmetic_ne_zero_lem_70.1, image_singleton, span_singleton_le_iff_mem]
    have := matrix_linear_eq_lem_10522 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 coreArithmeticDef_222 core_arithmetic_iff_lem_736, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, polynomialRingsDef_390, rfl⟩
    exact ⟨g, subset_span polynomialRingsDef_390, rfl⟩
  obtain ⟨a, AlgClosureLoc2, a0⟩ := sum_eq_lem_20 ψ ι (ind _ ψ li) (MvpolyPolyStruct214 coreArithmeticDef_222) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ AlgClosureLoc2).1, a0⟩

end UniformBounds.MatrixLinearNs1260
