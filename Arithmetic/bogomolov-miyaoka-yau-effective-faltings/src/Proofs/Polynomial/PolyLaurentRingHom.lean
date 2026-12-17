import Proofs.Polynomial.PolyLaurentFilterDefs

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

def polyComplexSumDef_6 (u : AuxNs1909 k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : AuxStruct7 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem eq_of_complex_lem_580 (u : AuxNs1909 k d) (T : ℂ) : (polyComplexSumDef_6 u).map (evalRingHom T) = u.F T := by
  simp only [polyComplexSumDef_6, AuxNs1909.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem poly_complex_lem_5 (u : AuxNs1909 k d) : polyComplexSumDef_6 u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : AuxStruct7 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [polyComplexSumDef_6, sub_eq_add_neg, add_assoc]

private theorem poly_complex_lt_lem_2 (hk : 0 < k) (u : AuxNs1909 k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : AuxStruct7 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem poly_lem_16 (hk : 0 < k) (u : AuxNs1909 k d) : (polyComplexSumDef_6 u).Monic := by
  rw [poly_complex_lem_5]
  exact monic_X_pow_add (poly_complex_lt_lem_2 hk u)

theorem poly_eq_lem_121 (hk : 0 < k) (u : AuxNs1909 k d) : (polyComplexSumDef_6 u).natDegree = k := by
  rw [poly_complex_lem_5, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact poly_complex_lt_lem_2 hk u

theorem poly_of_complex_lem_4 (hk : 0 < k) (u : AuxNs1909 k d) (T : ℂ) : (u.F T).Monic := by
  rw [← eq_of_complex_lem_580]
  exact (poly_lem_16 hk u).map _

theorem poly_eq_of_complex_lem_6 (hk : 0 < k) (u : AuxNs1909 k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← eq_of_complex_lem_580, (poly_lem_16 hk u).natDegree_map, poly_eq_lem_121 hk]

theorem aux_eq_lem_6911 (u : AuxNs1909 k d) (φ f : A) : subst φ f (polyComplexSumDef_6 u) = aux_decl_124 u.1 φ f := by
  simp only [subst, polyComplexSumDef_6, aux_decl_124, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem eval_eq_of_poly_alg_hom_lem_3 (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => aeval_eval_eq_of_poly_lem_20 x φ q

theorem iff_of_poly_complex_lem_2 (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (hu : aux_decl_124 u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ polyComplexSumDef_6 u ∣ P := by
  have hm := poly_lem_16 hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, aux_eq_lem_6911, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ polyComplexSumDef_6 u with hr
  have aux_sym_8921 : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := poly_eq_lem_121 hk u
      rw [e, natDegree_one] at this
      omega
    rwa [poly_eq_lem_121 hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (polyComplexSumDef_6 u), map_add, map_mul, aux_eq_lem_6911, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ aux_sym_8921, Finset.sum_range] at h0
  have h1 := (aux_lem_25415 hf).aux_eq_zero_lem_13 (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, aeval_eq_lem_38,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs5282
