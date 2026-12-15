module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7
public import Proofs.PolynomialRings.CurveReductionRelationsWittSubspaceNs516
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEq

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem core_arithmetic_prop_lem_3982 {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : CoreArithmeticNs3424 n q) (e : ℕ) :
    CoreArithmeticNs3424 (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502}
include hG

theorem WittSubspaceNs516.core_arithmetic_prop_lem_2294 (h : WittSubspaceNs516 ν (G^[i + 60] b) π ρ) (hs : s.CoreArithmeticNs3446 (G^[i] b)) {u : CoreArithmeticNs1012 s R}
    (hu : u.CoreArithmeticNs3446 ν (G^[i] b)) {P : CoreArithmeticNs244 R} (hP : P.CoreArithmeticNs3446 ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.schemesCurvesDef_528 ρ).ArtinGaloisNs2492 (u.schemesCurvesDef_528 ρ) c c' e) :
    (P.schemesCurvesDef_528 π).ArtinGaloisNs2492 (u.schemesCurvesDef_528 π) c c' e := by
  have hpd : s.σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hs.model.core_arithmetic_le_lem_2126 hG
  have hE (d : s.σ.Γ) : ν.CombinatoricsGraphNs350.size (u.mvpolyPolyDef_636 d) ≤ G^[i + 10] b := hu.core_arithmetic_le_lem_858 hG hs d
  have hN (t : s.σ.CoreArithmeticStepNs2) : ν.CombinatoricsGraphNs350.size (u.coreArithmeticDef_472 c t) ≤ G^[i + 10] b := hu.core_arithmetic_le_lem_1674 hG hs c t
  have hnorm : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P.coeffDef_66 ≤ G^[i + 2] b := hP.core_arithmetic_le_lem_282 hG
  have hm : (u.mvpolyPolyDef_636 c).Monic := WittSubspaceNs8.nat_deg_eq_lem_10 u.core c
  have h_zmod_eq_hyp_14 {T : Type} [CommRing T] (f : R →+* T) :
      (u.schemesCurvesDef_528 f).mvpolyPolyDef_636 = fun d => (u.mvpolyPolyDef_636 d).map (mapRingHom f) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 u f)
  have h_dvd_hyp_224 {T : Type} [CommRing T] (f : R →+* T) :
      (u.schemesCurvesDef_528 f).coreArithmeticDef_472 c = fun t => (u.coreArithmeticDef_472 c t).map (mapRingHom f) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_10068 u f c)
  have hD {x : R[X][Y]} (hx : ν.CombinatoricsGraphNs350.size x ≤ G^[i + 40] b)
      (hd : (u.mvpolyPolyDef_636 c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.mvpolyPolyDef_636 c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.ideal_prime_eq_zero_lem hG (i := i + 50) (by omega)).polynomial_rings_dvd_lem_2 hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.CombinatoricsGraphNs350.size (u.coreArithmeticDef_472 c (s.σ.s c' 1) * P.den - u.coreArithmeticDef_472 c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hN _) (hG.up hP.den (by omega)))
        (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [h_zmod_eq_hyp_14, h_dvd_hyp_224] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h1)
    rw [h_zmod_eq_hyp_14, h_dvd_hyp_224]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h2
  ·
    have h2 := (h.ideal_prime_eq_zero_lem hG (i := i + 3) (by omega)).polynomial_rings_prop_lem_1514 hG hP.prop_fld_1234 hP.poly
      (by simpa [CoreArithmeticNs244.schemesCurvesDef_528] using H.nonzero)
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h2
  ·
    have diff_deriv_eq_lem_12 : ν.CombinatoricsGraphNs350.size (derivative (u.mvpolyPolyDef_636 c)) ≤ G^[i + 14] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (hE c)
    have hx : ν.CombinatoricsGraphNs350.size (derivative (u.mvpolyPolyDef_636 c) ^ s.σ.coreArithmeticDef_362 * P.prop_fld_1980 - C P.n) ≤
        G^[i + 17] b :=
      ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG diff_deriv_eq_lem_12 (hG.up hpd (by omega)))
        (hG.up hP.prop_fld_1980 (by omega))) (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [h_zmod_eq_hyp_14] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [CoreArithmeticNs244.schemesCurvesDef_528, derivative_map] using h1)
    rw [h_zmod_eq_hyp_14]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, derivative_map] using h2
  ·
    have hw : ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_1032 (u.mvpolyPolyDef_636 c) P.den P.num) ≤ G^[i + 30] b :=
      ν.combinatorics_graph_le_lem_1010 hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (P.n * P.coeffDef_66 ^ e) ≤ G^[i + 4] b :=
      ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hP.poly (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG hnorm (hG.up he (by omega)))
    have hx : ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_1032 (u.mvpolyPolyDef_636 c) P.den P.num * P.prop_fld_684 -
        C (P.n * P.coeffDef_66 ^ e)) ≤ G^[i + 32] b :=
      ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG hw (hG.up hP.prop_fld_684 (by omega)))
        (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [h_zmod_eq_hyp_14, CoreArithmeticNs244.poly_coeff_eq_lem_42] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [CoreArithmeticNs244.schemesCurvesDef_528, core_arithmetic_eq_lem_5680] using h1)
    rw [h_zmod_eq_hyp_14, CoreArithmeticNs244.poly_coeff_eq_lem_42]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, core_arithmetic_eq_lem_5680] using h2
  ·
    have h2 := ((h.ideal_prime_eq_zero_lem hG (i := i + 3) (by omega)).witt_subspace_eq_of_mvpoly_poly_lem hG (i := i + 2)).polynomial_rings_prop_lem_1958 hG (i := i) hP.eqn
      (by simpa [CoreArithmeticNs244.schemesCurvesDef_528] using H.val_fld_6388)
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h2
  ·
    have h2 := (h.ideal_prime_eq_zero_lem hG (i := i + 2) (by omega)).nat_deg_abs_le_lem_2 hG (i := i + 1) (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hP.eqn j)
      (by simpa [CoreArithmeticNs244.schemesCurvesDef_528, coeff_map] using H.coeff_nat_deg_le_fld j)
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, coeff_map] using h2
  ·
    have mvpoly_poly_log_height_exists_lem_14 : ν.CombinatoricsGraphNs350.size (s.σ.derivDef_90 u.mvpolyPolyDef_636 (u.coreArithmeticDef_472 c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)).combinatorics_graph_le_lem_1922 hG hE hN c'
    have hx : ν.CombinatoricsGraphNs350.size (∑ j ∈ Finset.range (s.σ.coreArithmeticDef_362 + 1), C (P.χ.coeff j) *
        (u.coreArithmeticDef_472 c (s.σ.s c' 0) * s.σ.derivDef_90 u.mvpolyPolyDef_636 (u.coreArithmeticDef_472 c) c') ^ j *
          u.coreArithmeticDef_472 c (s.σ.s c 0) ^ (s.σ.coreArithmeticDef_362 * (s.σ.coreArithmeticDef_362 - j))) ≤ G^[i + 29] b := by
      refine ν.CombinatoricsGraphNs350.log_card_sum_le_lem_2 hG (hG.card_le_lem_16 (hG.up (hG.combinatorics_graph_le_lem_26 hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.coreArithmeticDef_362 * (s.σ.coreArithmeticDef_362 - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.tensor_liouville_le_lem_8 hpd hpd)) (by omega)
      have hC : ν.CombinatoricsGraphNs350.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hP.eqn j)) (by omega)
      have h_eq_hyp_6708 := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN (s.σ.s c' 0)) (by omega)) mvpoly_poly_log_height_exists_lem_14) hj'
      have h_eq_hyp_30 := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN (s.σ.s c 0)) hk
      exact ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG hC h_eq_hyp_6708) (hG.up h_eq_hyp_30 (by omega))
    have h1 := H.eqn
    rw [h_zmod_eq_hyp_14, h_dvd_hyp_224] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_sum, WittSubspaceNs8.polynomial_rings_eq_lem_6674] using h1)
    rw [h_zmod_eq_hyp_14, h_dvd_hyp_224]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_sum, WittSubspaceNs8.polynomial_rings_eq_lem_6674] using h2
  ·
    have h1 := H.detDef_34
    rw [CoreArithmeticNs244.poly_coeff_eq_lem_42] at h1
    rw [CoreArithmeticNs244.poly_coeff_eq_lem_42]
    exact (h.ideal_prime_eq_zero_lem hG (i := i + 4) (by omega)).polynomial_rings_prop_lem_1958 hG (i := i + 2) hnorm h1
  ·
    have h1 := H.artin_galois_eq_lem_1140
    have hmn := H.detDef_34
    rw [CoreArithmeticNs244.poly_coeff_eq_lem_42] at h1 hmn
    have hn : s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362 * e ≤ G^[i + 5] b :=
      hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hpd hpd) (hG.up he (by omega))
    have hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (P.coeffDef_66 ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.matrix_linear_le_lem_14 hG) (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.ideal_prime_eq_zero_lem hG (i := i + 19) (by omega)).polynomial_rings_dvd_lem_30 hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact core_arithmetic_prop_lem_3982 hmn e) hn hq hr
      (by simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h1)
    rw [CoreArithmeticNs244.poly_coeff_eq_lem_42]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h2

end Arithmetic2.CurveReduction
