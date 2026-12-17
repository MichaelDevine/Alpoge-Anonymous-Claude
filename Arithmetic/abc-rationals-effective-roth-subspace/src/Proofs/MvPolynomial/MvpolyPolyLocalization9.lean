import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

variable {K : Type} [Field K]

def mvpolyPolyFinsetDef_18 (d : ℕ) (c : K[X]) : aux_sym_5167.D.AuxStruct153 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem finsupp_eq_lem_121 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem aux_eq_lem_10690 {F : aux_sym_5167.D.AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsupp_eq_lem_121]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem mvpoly_eq_lem_94 (m : Fin 2 →₀ ℕ) (c : K) :
    mvpolyPolyAevalDef_6 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvpolyPolyAevalDef_6, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem coeff_sum_eq_lem_3 (F : aux_sym_5167.D.AuxStruct153 K) :
    mvpolyPolyAevalDef_6 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [mvpolyPolyAevalDef_6, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_eq_lem_94 m _

private theorem aux_eq_lem_1177 (F F' : aux_sym_5167.D.AuxStruct153 K) :
    mvpolyPolyAevalDef_6 (F * F') = mvpolyPolyAevalDef_6 F * mvpolyPolyAevalDef_6 F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem of_poly_lem_84 (d : ℕ) (c : K[X]) : (mvpolyPolyFinsetDef_18 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (finsupp_eq_lem_121 _).trans (by simp at hj ⊢; omega)

theorem eq_of_poly_lem_113 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    mvpolyPolyAevalDef_6 (mvpolyPolyFinsetDef_18 d c) = c := by
  rw [mvpolyPolyFinsetDef_18, mvpolyPolyAevalDef_6, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (mvpoly_eq_lem_94 _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem poly_le_lem_124 {F : aux_sym_5167.D.AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyAevalDef_6 F).natDegree ≤ d := by
  rw [coeff_sum_eq_lem_3]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := aux_eq_lem_10690 hF hm
  omega

private theorem mvpoly_coeff_eq_lem_3 {F : aux_sym_5167.D.AuxStruct153 K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (mvpolyPolyAevalDef_6 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [coeff_sum_eq_lem_3, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := aux_eq_lem_10690 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem poly_eq_of_mvpoly_eval_lem {F : aux_sym_5167.D.AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (aux_sym_3145 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvpolyPolyAevalDef_6 F).natDegree = d :=
  (poly_le_lem_124 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [mvpoly_coeff_eq_lem_3 hF]))

private def mvpolyLocalizationAlgHomDef_4 : FractionRing (aux_sym_5167.D.AuxStruct153 K) :=
  algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K)) (MvPolynomial.X 0)

private def auxDef_9798 : K[X] →+* FractionRing (aux_sym_5167.D.AuxStruct153 K) :=
  eval₂RingHom ((algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K))).comp MvPolynomial.C)
    (algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K)) (MvPolynomial.X 1) / mvpolyLocalizationAlgHomDef_4)

private theorem localization_alg_hom_lem_3 {F : aux_sym_5167.D.AuxStruct153 K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K)) F =
      mvpolyLocalizationAlgHomDef_4 ^ d * auxDef_9798 (mvpolyPolyAevalDef_6 F) := by
  have hx : (mvpolyLocalizationAlgHomDef_4 : FractionRing (aux_sym_5167.D.AuxStruct153 K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [coeff_sum_eq_lem_3, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← aux_eq_lem_10690 hF hm, pow_add]
  simp only [auxDef_9798, mvpolyLocalizationAlgHomDef_4, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem aux_eq_lem_4506 {F F' : aux_sym_5167.D.AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : mvpolyPolyAevalDef_6 F = mvpolyPolyAevalDef_6 F') : F = F' :=
  IsFractionRing.injective (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K)) (by
    rw [localization_alg_hom_lem_3 hF, localization_alg_hom_lem_3 hF', h])

theorem poly_lem_66 {D : aux_sym_5167.D.AuxStruct153 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ mvpolyPolyAevalDef_6 D) :
    mvpolyPolyFinsetDef_18 h.natDegree h ∣ D := by
  by_cases h0 : mvpolyPolyAevalDef_6 D = 0
  · rw [aux_eq_lem_4506 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, mvpolyPolyAevalDef_6, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have aux_sym_6142 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have aux_sym_8921 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul aux_sym_8602 aux_sym_6142, ← hk]; exact poly_le_lem_124 hD
  refine ⟨mvpolyPolyFinsetDef_18 (δ - h.natDegree) k, aux_eq_lem_4506 hD ?_ ?_⟩
  · have := (of_poly_lem_84 h.natDegree h).mul
      (of_poly_lem_84 (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [aux_eq_lem_1177, eq_of_poly_lem_113 le_rfl,
      eq_of_poly_lem_113 (by omega), hk]

theorem mvpoly_poly_eq_lem_42 {h : K[X]} (h0 : h ≠ 0) :
    (mvpolyPolyFinsetDef_18 h.natDegree h).totalDegree = h.natDegree :=
  (of_poly_lem_84 _ _).totalDegree fun e => h0 (by
    rw [← eq_of_poly_lem_113 (c := h) le_rfl, e, mvpolyPolyAevalDef_6, map_zero])

theorem coeff_lem_29 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) (i : ℕ) :
    (aux_sym_3584 G).coeff i = mvpolyPolyAevalDef_6 (G.coeff i) := by
  simp [aux_sym_3584, mvpolyPolyAevalDef_6]

theorem poly_lem_20 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]} (hG : aux_sym_5167.D.AuxNs781 a N G) :
    (aux_sym_3584 G).Monic :=
  hG.monic.map _

theorem poly_eq_lem_200 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]} (hG : aux_sym_5167.D.AuxNs781 a N G) :
    (aux_sym_3584 G).natDegree = N := by
  rw [aux_sym_3584, hG.monic.natDegree_map, hG.deg]

private theorem localization_alg_hom_lem_12 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) :
    ((aux_sym_3584 G).map auxDef_9798).scaleRoots (mvpolyLocalizationAlgHomDef_4 ^ a) =
      G.map (algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_lem_29,
    (poly_lem_20 hG).natDegree_map, poly_eq_lem_200 hG]
  by_cases hi : i ≤ N
  · rw [localization_alg_hom_lem_3 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [mvpolyPolyAevalDef_6]

theorem aux_lem_18394 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]} (hG : aux_sym_5167.D.AuxNs781 a N G)
    (hi : Irreducible G) :
    Irreducible (aux_sym_3584 G) := by
  have h_step_52682 : Irreducible (G.map (algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (poly_lem_20 hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← poly_eq_lem_200 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have aux_sym_8200 : G.map (algebraMap (aux_sym_5167.D.AuxStruct153 K) (FractionRing (aux_sym_5167.D.AuxStruct153 K))) =
      (f.map auxDef_9798).scaleRoots (mvpolyLocalizationAlgHomDef_4 ^ a) *
        (g.map auxDef_9798).scaleRoots (mvpolyLocalizationAlgHomDef_4 ^ a) := by
    rw [← localization_alg_hom_lem_12 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (h_step_52682.isUnit_or_isUnit aux_sym_8200).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map auxDef_9798, ← natDegree_scaleRoots _ (mvpolyLocalizationAlgHomDef_4 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map auxDef_9798, ← natDegree_scaleRoots _ (mvpolyLocalizationAlgHomDef_4 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end aux_sym_4781.AuxNs6255
