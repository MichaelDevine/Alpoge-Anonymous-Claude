import Proofs.WittSubspace.DCoreArithmeticNs626

noncomputable section
namespace Arithmetic2.D
open Polynomial

variable {K : Type} [Field K]

def artin_galois_eq_lem_1890 (d : ℕ) (c : K[X]) : ArtinGaloisNs1316 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem deg_eq_lem_84 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem supp_deg_mem_lem_2 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact deg_eq_lem_84 m

theorem polynomial_rings_eq_of_supp_lem_2 {F : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← deg_eq_lem_84]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem mvpoly_poly_supp_mem_lem_56 (m : Fin 2 →₀ ℕ) (c : K) : mvpolyPolyDef_1364 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvpolyPolyDef_1364, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem supp_coeff_sum_mem_lem_14 (F : ArtinGaloisNs1316 K) : mvpolyPolyDef_1364 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [mvpolyPolyDef_1364, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_poly_supp_mem_lem_56 m _

theorem polynomial_rings_eq_lem_1650 (F F' : ArtinGaloisNs1316 K) : mvpolyPolyDef_1364 (F * F') = mvpolyPolyDef_1364 F * mvpolyPolyDef_1364 F' := map_mul _ _ _

theorem mvpoly_poly_nat_deg_le_lem_40 (d : ℕ) (c : K[X]) : (artin_galois_eq_lem_1890 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [supp_deg_mem_lem_2]; simp at hj ⊢; omega

theorem coeff_sum_mem_of_nat_deg_lem_18 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : mvpolyPolyDef_1364 (artin_galois_eq_lem_1890 d c) = c := by
  have e : mvpolyPolyDef_1364 (artin_galois_eq_lem_1890 d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [artin_galois_eq_lem_1890, mvpolyPolyDef_1364, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvpolyPolyDef_1364 _ = _
    rw [mvpoly_poly_supp_mem_lem_56]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem nat_deg_le_lem_176 {F : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) : (mvpolyPolyDef_1364 F).natDegree ≤ d := by
  rw [supp_coeff_sum_mem_lem_14]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := polynomial_rings_eq_of_supp_lem_2 hF hm; omega

theorem mvpoly_poly_coeff_eq_lem_154 {F : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyDef_1364 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [supp_coeff_sum_mem_lem_14, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := polynomial_rings_eq_of_supp_lem_2 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem nat_deg_eq_of_mvpoly_poly_lem_24 {F : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvpolyPolyDef_1364 F).natDegree = d :=
  le_antisymm (nat_deg_le_lem_176 hF) (le_natDegree_of_ne_zero (by rwa [mvpoly_poly_coeff_eq_lem_154 hF]))

def IsMvpolyPolyIdealIffPred20 : K[X] →+* FractionRing (ArtinGaloisNs1316 K) :=
  eval₂RingHom ((algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K))).comp MvPolynomial.C)
    (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 1) /
      algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0))

theorem mvpoly_poly_ne_zero_lem_30 : algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem mvpoly_poly_eq_lem_752 {F : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) F =
      algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ^ d * IsMvpolyPolyIdealIffPred20 (mvpolyPolyDef_1364 F) := by
  have hx := (mvpoly_poly_ne_zero_lem_30 : algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [supp_coeff_sum_mem_lem_14, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := polynomial_rings_eq_of_supp_lem_2 hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [IsMvpolyPolyIdealIffPred20, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem polynomial_rings_eq_lem_1922 {F F' : ArtinGaloisNs1316 K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : mvpolyPolyDef_1364 F = mvpolyPolyDef_1364 F') : F = F' :=
  IsFractionRing.injective (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (by
    rw [mvpoly_poly_eq_lem_752 hF, mvpoly_poly_eq_lem_752 hF', h])

theorem nat_deg_dvd_lem_2 {D : ArtinGaloisNs1316 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ mvpolyPolyDef_1364 D) :
    artin_galois_eq_lem_1890 h.natDegree h ∣ D := by
  by_cases h0 : mvpolyPolyDef_1364 D = 0
  · have : D = 0 := polynomial_rings_eq_lem_1922 hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [mvpolyPolyDef_1364])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have IsPolyCoeffNatDegLePred6 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul infPlaceFinPlaceDiscrDef core_arithmetic_exists_lem_758, ← hk]; exact nat_deg_le_lem_176 hD
  refine ⟨artin_galois_eq_lem_1890 (δ - h.natDegree) k, polynomial_rings_eq_lem_1922 hD ?_ ?_⟩
  · have := (mvpoly_poly_nat_deg_le_lem_40 h.natDegree h).mul (mvpoly_poly_nat_deg_le_lem_40 (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [polynomial_rings_eq_lem_1650, coeff_sum_mem_of_nat_deg_lem_18 le_rfl, coeff_sum_mem_of_nat_deg_lem_18 (by omega), hk]

theorem nat_deg_tot_deg_eq_lem {h : K[X]} (h0 : h ≠ 0) : (artin_galois_eq_lem_1890 h.natDegree h).totalDegree = h.natDegree :=
  (mvpoly_poly_nat_deg_le_lem_40 _ _).totalDegree fun e => h0 (by
    have := coeff_sum_mem_of_nat_deg_lem_18 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [mvpolyPolyDef_1364])

theorem coeff_eq_of_mvpoly_poly_lem_172 (G : (ArtinGaloisNs1316 K)[X]) (i : ℕ) : (mvpolyPolyCoeffDef_20 G).coeff i = mvpolyPolyDef_1364 (G.coeff i) := by
  simp [mvpolyPolyCoeffDef_20, mvpolyPolyDef_1364]

theorem nat_deg_eq_lem_58 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : (mvpolyPolyCoeffDef_20 G).Monic := hG.monic.map _

theorem mvpoly_poly_nat_deg_eq_lem_18 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : (mvpolyPolyCoeffDef_20 G).natDegree = N := by
  rw [mvpolyPolyCoeffDef_20, hG.monic.natDegree_map, hG.deg]

theorem mvpoly_poly_eq_lem_1876 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    ((mvpolyPolyCoeffDef_20 G).map IsMvpolyPolyIdealIffPred20).scaleRoots (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_eq_of_mvpoly_poly_lem_172, (nat_deg_eq_lem_58 hG).natDegree_map, mvpoly_poly_nat_deg_eq_lem_18 hG]
  by_cases hi : i ≤ N
  · rw [mvpoly_poly_eq_lem_752 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [mvpolyPolyDef_1364]

theorem irred_prop_lem_22 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (hi : Irreducible G) :
    Irreducible (mvpolyPolyCoeffDef_20 G) := by
  have h_le_hyp_14560 : Irreducible (G.map (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((nat_deg_eq_lem_58 hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := mvpoly_poly_nat_deg_eq_lem_18 hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have mvpoly_poly_tot_deg_le_lem_206 : G.map (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K))) =
      (f.map IsMvpolyPolyIdealIffPred20).scaleRoots (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ^ a) *
        (g.map IsMvpolyPolyIdealIffPred20).scaleRoots (algebraMap (ArtinGaloisNs1316 K) (FractionRing (ArtinGaloisNs1316 K)) (MvPolynomial.X 0) ^ a) := by
    rw [← mvpoly_poly_eq_lem_1876 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map IsMvpolyPolyIdealIffPred20).leadingCoeff, (hg.map IsMvpolyPolyIdealIffPred20).leadingCoeff, mul_one]; exact one_ne_zero
  rcases h_le_hyp_14560.isUnit_or_isUnit mvpoly_poly_tot_deg_le_lem_206 with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end Arithmetic2.D
