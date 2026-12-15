module
public import Proofs.CombinatoricsGraph.CurveReductionCoreCombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CurveReductionCombinatoricsGraphEq
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
import all Proofs.CoreArithmetic.CurveReductionAbsLt340

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502}
include hG

private theorem WittSubspaceNs516.tensor_liouville_prop_lem_2 (h : WittSubspaceNs516 ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (core_arithmetic_eq_lem_15176 : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.tensor_liouville_le_lem_8 hG hu core_arithmetic_eq_lem_15176) (ν.matrix_linear_le_lem_14 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem WittSubspaceNs516.core_arithmetic_prop_lem_2292 (h : WittSubspaceNs516 ν (G^[i + 60] b) π ρ) (hs : s.CoreArithmeticNs3446 (G^[i] b)) {t : CoreArithmeticNs1012 s R}
    (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (H : (t.schemesCurvesDef_528 ρ).ArtinGaloisNs2492) : (t.schemesCurvesDef_528 π).ArtinGaloisNs2492 := by
  have hp := hs.model.core_arithmetic_le_lem_2126 hG
  have hp2 : s.σ.coreArithmeticDef_362 ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.tensor_liouville_le_lem_8 hp hp
  refine ⟨h.matrix_linear_prop_of_matrix_lem hG hs.model ht.core H.core,
    (h.ideal_prime_eq_zero_lem hG (i := i + 40) (by omega)).artin_galois_eq_lem_34 hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.ideal_prime_eq_zero_lem hG (by omega)).tensor_liouville_prop_lem_2 hG ht.U ht.prop_fld_1488 H.prop_fld_1530, (h.ideal_prime_eq_zero_lem hG (by omega)).tensor_liouville_prop_lem_2 hG ht.q ht.abs_eq_lem_636 H.prop_fld_1588,
    fun η => (h.ideal_prime_eq_zero_lem hG (i := i + 3) (by omega)).polynomial_rings_prop_lem_1514 hG (ht.prop_fld_1540 η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.coreArithmeticDef_362 ^ 2 ≤ G^[i + 6] b :=
      hG.tensor_liouville_le_lem_8 (hG.up (exp_le_lem_82 hG hs.model.genus k) (by omega)) (hG.up hp2 (by omega))
    exact (h.ideal_prime_eq_zero_lem hG (i := i + 6 + 30) (by omega)).artin_galois_prop_lem_8 hG (hs.model.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := WittSubspaceNs8.nat_deg_eq_lem_10 t.core (s.coreArithmeticDef_2152 η)
    have hP : ν.CombinatoricsGraphNs350.size (t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ≤ G^[i + 19] b := hG.up (ht.core_arithmetic_le_lem_858 hG hs _) (by omega)
    have hE : ν.CombinatoricsGraphNs350.size (t.mvpolyPolyMvpolyDef_354 η * (derivative (t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 *
        C (derivative (t.coreArithmeticDef_1302 η))) - C (C (t.finrankExpDef η)) * t.derivAbsDef_16 η * C ((t.denom η).comp (t.mvpolyPolyDef_630 η))) ≤
        G^[i + 19] b := by
      have hD := ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (ht.core_arithmetic_le_lem_858 hG hs (s.coreArithmeticDef_2152 η))
      have hL := ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.deriv_coeff_eq_lem_20 hG (ht.abs_le_lem_2102 hG hs η))
      have hK := ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.sum_eq_lem_1878 hG (hG.up (ht.denom η) (by omega)) (ht.core_arithmetic_le_lem_1396 hG hs η))
      have hR := ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.core_arithmetic_le_lem_4586 hG (ht.abs_le_lem_1352 hG η))
      refine ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (ht.mvpolyPolyMvpolyDef_354 η) (by omega))
        (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hR (by omega)) (ht.abs_le_lem_668 hG hs η)) (hG.up hK (by omega)))
    have hc := H.mvpolyPolyMvpolyDef_354 η
    rw [← CoreArithmeticNs1012.deriv_eq_lem_356, CoreArithmeticNs1012.core_arithmetic_eq_lem_1166] at hc
    have hd := (h.ideal_prime_eq_zero_lem hG (i := i + 19 + 10) (by omega)).polynomial_rings_dvd_lem_2 hG hm hP hE hc
    rwa [CoreArithmeticNs1012.deriv_eq_lem_356, ← CoreArithmeticNs1012.core_arithmetic_eq_lem_1166] at hd

end Arithmetic2.CurveReduction
