import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

variable {K : Type} [Field K]

def mvpolyPolyCoeffDef_36 (d : ℕ) (c : K[X]) : Arithmetic2.D.ArtinGaloisNs1316 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem deg_eq_lem_84 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem polynomial_rings_eq_of_supp_lem_6 {F : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← deg_eq_lem_84]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem mvpoly_poly_eq_lem_1130 (m : Fin 2 →₀ ℕ) (c : K) :
    mvpolyPolyDef_348 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvpolyPolyDef_348, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem supp_coeff_sum_mem_lem (F : Arithmetic2.D.ArtinGaloisNs1316 K) :
    mvpolyPolyDef_348 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [mvpolyPolyDef_348, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_poly_eq_lem_1130 m _

private theorem polynomial_rings_eq_lem_460 (F F' : Arithmetic2.D.ArtinGaloisNs1316 K) :
    mvpolyPolyDef_348 (F * F') = mvpolyPolyDef_348 F * mvpolyPolyDef_348 F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem mvpoly_poly_deg_le_lem_10 (d : ℕ) (c : K[X]) : (mvpolyPolyCoeffDef_36 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (deg_eq_lem_84 _).trans (by simp at hj ⊢; omega)

theorem polynomial_rings_eq_of_nat_deg_lem_2 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    mvpolyPolyDef_348 (mvpolyPolyCoeffDef_36 d c) = c := by
  rw [mvpolyPolyCoeffDef_36, mvpolyPolyDef_348, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (mvpoly_poly_eq_lem_1130 _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem nat_deg_le_lem_192 {F : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyDef_348 F).natDegree ≤ d := by
  rw [supp_coeff_sum_mem_lem]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := polynomial_rings_eq_of_supp_lem_6 hF hm
  omega

private theorem mvpoly_poly_coeff_eq_lem_14 {F : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (mvpolyPolyDef_348 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [supp_coeff_sum_mem_lem, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := polynomial_rings_eq_of_supp_lem_6 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem nat_deg_eq_of_mvpoly_poly_lem_10 {F : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvpolyPolyDef_348 F).natDegree = d :=
  (nat_deg_le_lem_192 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [mvpoly_poly_coeff_eq_lem_14 hF]))

private def mvpolyPolyDef_1028 : FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K) :=
  algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)) (MvPolynomial.X 0)

private def coreArithmeticDef_2034 : K[X] →+* FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K) :=
  eval₂RingHom ((algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K))).comp MvPolynomial.C)
    (algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)) (MvPolynomial.X 1) / mvpolyPolyDef_1028)

private theorem mvpoly_poly_eq_lem_752 {F : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)) F =
      mvpolyPolyDef_1028 ^ d * coreArithmeticDef_2034 (mvpolyPolyDef_348 F) := by
  have hx : (mvpolyPolyDef_1028 : FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [supp_coeff_sum_mem_lem, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← polynomial_rings_eq_of_supp_lem_6 hF hm, pow_add]
  simp only [coreArithmeticDef_2034, mvpolyPolyDef_1028, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem polynomial_rings_eq_lem_1914 {F F' : Arithmetic2.D.ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : mvpolyPolyDef_348 F = mvpolyPolyDef_348 F') : F = F' :=
  IsFractionRing.injective (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)) (by
    rw [mvpoly_poly_eq_lem_752 hF, mvpoly_poly_eq_lem_752 hF', h])

theorem nat_deg_dvd_lem_6 {D : Arithmetic2.D.ArtinGaloisNs1316 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ mvpolyPolyDef_348 D) :
    mvpolyPolyCoeffDef_36 h.natDegree h ∣ D := by
  by_cases h0 : mvpolyPolyDef_348 D = 0
  · rw [polynomial_rings_eq_lem_1914 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, mvpolyPolyDef_348, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have IsPolyCoeffNatDegLePred6 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul infPlaceFinPlaceDiscrDef core_arithmetic_exists_lem_758, ← hk]; exact nat_deg_le_lem_192 hD
  refine ⟨mvpolyPolyCoeffDef_36 (δ - h.natDegree) k, polynomial_rings_eq_lem_1914 hD ?_ ?_⟩
  · have := (mvpoly_poly_deg_le_lem_10 h.natDegree h).mul
      (mvpoly_poly_deg_le_lem_10 (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [polynomial_rings_eq_lem_460, polynomial_rings_eq_of_nat_deg_lem_2 le_rfl,
      polynomial_rings_eq_of_nat_deg_lem_2 (by omega), hk]

theorem nat_deg_tot_deg_eq_lem_2 {h : K[X]} (h0 : h ≠ 0) :
    (mvpolyPolyCoeffDef_36 h.natDegree h).totalDegree = h.natDegree :=
  (mvpoly_poly_deg_le_lem_10 _ _).totalDegree fun e => h0 (by
    rw [← polynomial_rings_eq_of_nat_deg_lem_2 (c := h) le_rfl, e, mvpolyPolyDef_348, map_zero])

theorem supp_coeff_mem_of_mvpoly_poly_lem_60 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) (i : ℕ) :
    (mvpolyPolyDef_462 G).coeff i = mvpolyPolyDef_348 (G.coeff i) := by
  simp [mvpolyPolyDef_462, mvpolyPolyDef_348]

theorem polynomial_rings_prop_lem_210 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) :
    (mvpolyPolyDef_462 G).Monic :=
  hG.monic.map _

theorem nat_deg_eq_lem_208 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) :
    (mvpolyPolyDef_462 G).natDegree = N := by
  rw [mvpolyPolyDef_462, hG.monic.natDegree_map, hG.deg]

private theorem polynomial_rings_eq_lem_5860 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) :
    ((mvpolyPolyDef_462 G).map coreArithmeticDef_2034).scaleRoots (mvpolyPolyDef_1028 ^ a) =
      G.map (algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, supp_coeff_mem_of_mvpoly_poly_lem_60,
    (polynomial_rings_prop_lem_210 hG).natDegree_map, nat_deg_eq_lem_208 hG]
  by_cases hi : i ≤ N
  · rw [mvpoly_poly_eq_lem_752 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [mvpolyPolyDef_348]

theorem irred_prop_lem_24 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} (hG : Arithmetic2.D.PolynomialRingsNs232 a N G)
    (hi : Irreducible G) :
    Irreducible (mvpolyPolyDef_462 G) := by
  have h_le_hyp_14560 : Irreducible (G.map (algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (polynomial_rings_prop_lem_210 hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← nat_deg_eq_lem_208 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 : G.map (algebraMap (Arithmetic2.D.ArtinGaloisNs1316 K) (FractionRing (Arithmetic2.D.ArtinGaloisNs1316 K))) =
      (f.map coreArithmeticDef_2034).scaleRoots (mvpolyPolyDef_1028 ^ a) *
        (g.map coreArithmeticDef_2034).scaleRoots (mvpolyPolyDef_1028 ^ a) := by
    rw [← polynomial_rings_eq_lem_5860 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (h_le_hyp_14560.isUnit_or_isUnit mvpoly_poly_tot_deg_le_lem_206).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map coreArithmeticDef_2034, ← natDegree_scaleRoots _ (mvpolyPolyDef_1028 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map coreArithmeticDef_2034, ← natDegree_scaleRoots _ (mvpolyPolyDef_1028 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end ExplicitBounds.Curves
