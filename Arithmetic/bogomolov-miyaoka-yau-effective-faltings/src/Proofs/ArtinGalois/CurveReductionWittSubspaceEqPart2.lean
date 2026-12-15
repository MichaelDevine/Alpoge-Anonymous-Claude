module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

private theorem witt_subspace_eq_lem_996 {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B)
    (A : S[X][Y]) : aevalAeval x y A = (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : S[X][Y] →ₐ[S] B) : S[X][Y] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : S[X] →ₐ[S] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : S[X][Y] →+* B => φ A) h

private theorem coeff_sum_mem_lem_44 {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B) {n : ℕ}
    {A : S[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A = ∑ j : Fin n, aeval x (A.coeff j) * y ^ (j : ℕ) := by
  rcases eq_or_ne A 0 with rfl | h0
  · simp
  have hN : (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).natDegree < n :=
    natDegree_map_le.trans_lt ((natDegree_lt_iff_degree_lt h0).mpr hA)
  rw [witt_subspace_eq_lem_996, eval_eq_sum_range' hN, ← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

theorem IsFrame.coeff_iff_of_deg_lem {x y : L} {n : ℕ} (h : R.IsFrame x fun j : Fin n => y ^ (j : ℕ))
    {A : k[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A ∈ R.W ↔ ∀ j i, (A.coeff j).coeff i ∈ R.matrixLinearDef_1540 := by
  rw [coeff_sum_mem_lem_44 x y hA]
  constructor
  · intro hW j i
    rw [ValuationSubring.mem_comap, val_iff_lem_396]
    by_cases hj : j < n
    · exact (h.sum_le_lem_1324 (fun j : Fin n => A.coeff j) ⟨j, hj⟩ i).trans (val_iff_lem_396.mp hW)
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      simp
  · intro hc
    refine R.W.sum_mem fun j _ => mul_mem ?_ (h.mem j)
    obtain ⟨q, hq, -⟩ := mvpoly_poly_eq_lem_2190 (R := R) (hc j)
    rw [← hq, aeval_map_algebraMap]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_744 h.val_fld_4866.mem q).1

theorem artin_galois_eq_of_coeff_lem_4 {A : k[X][Y]} (hA : ∀ j i, (A.coeff j).coeff i ∈ R.matrixLinearDef_1540) :
    ∃ A' : R.matrixLinearDef_1540[X][Y], A'.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) = A := by
  have hl : A ∈ lifts (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    obtain ⟨q, hq, -⟩ := mvpoly_poly_eq_lem_2190 (R := R) (hA j)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  exact (mem_lifts A).1 hl

theorem coeff_iff_lem_24 {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) {p : k[X]} :
    aeval x p ∈ R.W ↔ ∀ i, p.coeff i ∈ R.matrixLinearDef_1540 := by
  have hxW : x ∈ R.W := val_iff_lem_396.mpr (artin_galois_eq_lem_1108 hx).le
  constructor
  · intro hW i
    rw [ValuationSubring.mem_comap, val_iff_lem_396]
    exact ((coeff_exists_lem_12 hx p).1 i).trans (val_iff_lem_396.mp hW)
  · intro hc
    obtain ⟨q, hq, -⟩ := mvpoly_poly_eq_lem_2190 (R := R) hc
    rw [← hq, aeval_map_algebraMap]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW q).1

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem artin_galois_eq_lem_8020 (x y : K) (A : F[X][Y]) :
    algebraMap K L (aevalAeval x y A) =
      aevalAeval (algebraMap K L x) (algebraMap K L y) (A.map (mapRingHom (algebraMap F k))) := by
  have h : (algebraMap K L).comp ((aevalAeval x y : F[X][Y] →ₐ[F] K) : F[X][Y] →+* K) =
      ((aevalAeval (algebraMap K L x) (algebraMap K L y) : k[X][Y] →ₐ[k] L) : k[X][Y] →+* L).comp
        (mapRingHom (mapRingHom (algebraMap F k))) := by
    refine ringHom_ext (fun p => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, aevalAeval_C, coe_mapRingHom, map_C, aeval_map_algebraMap]
      exact (aeval_algebraMap_apply L x p).symm
    · simp
  exact congrArg (fun φ : F[X][Y] →+* L => φ A) h

theorem IsFrame.coeff_iff_of_deg_lem_2 {x y : K} {n : ℕ}
    (h : R.IsFrame (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : F[X][Y]}
    (hA : A.degree < n) :
    algebraMap K L (aevalAeval x y A) ∈ R.W ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  have hA' : (A.map (mapRingHom (algebraMap F k))).degree < n := degree_map_le.trans_lt hA
  rw [artin_galois_eq_lem_8020 (k := k), h.coeff_iff_of_deg_lem hA']
  simp only [coeff_map, coe_mapRingHom, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

theorem coeff_iff_lem_92 {x : K} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 (algebraMap K L x))) {p : F[X]} :
    algebraMap K L (aeval x p) ∈ R.W ↔ ∀ i, algebraMap F L (p.coeff i) ∈ R.W := by
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap k, coeff_iff_lem_24 hx]
  simp only [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

variable (F) in
theorem IsFrame.artin_galois_eq_of_deg_lem_2 [Algebra.IsPushout F K k L] {x y f : K} {n : ℕ}
    (h : R.IsFrame (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : k[X][Y]}
    (hA : A.degree < n) (hf : aevalAeval (algebraMap K L x) (algebraMap K L y) A = algebraMap K L f) :
    ∃ A' : F[X][Y], A'.map (mapRingHom (algebraMap F k)) = A ∧ aevalAeval x y A' = f := by
  have h' : R.IsFrame (algebraMap K L x) fun j : Fin n => algebraMap K L (y ^ (j : ℕ)) := by
    simpa only [map_pow] using h
  have hc : algebraMap K L f =
      ∑ j : Fin n, aeval (algebraMap K L x) (A.coeff j) * algebraMap K L (y ^ (j : ℕ)) := by
    rw [← hf, coeff_sum_mem_lem_44 _ _ hA]
    simp only [map_pow]
  obtain ⟨c', hc'⟩ := h'.witt_subspace_exists_of_supp_lem (y := fun j : Fin n => y ^ (j : ℕ)) F hc
  have hl : A ∈ lifts (mapRingHom (algebraMap F k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    by_cases hj : j < n
    · exact ⟨c' ⟨j, hj⟩, hc' ⟨j, hj⟩⟩
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      exact ⟨0, map_zero _⟩
  obtain ⟨A', rfl⟩ := (mem_lifts A).1 hl
  refine ⟨A', rfl, (algebraMap K L).injective ?_⟩
  rw [artin_galois_eq_lem_8020 (k := k), hf]

end MatrixLinearNs112

end Arithmetic2.CurveReduction
