import Proofs.WittVector.WittDerivationMvpoly6

noncomputable section
namespace aux_sym_5167.D
open Polynomial

variable {K : Type} [Field K]

def aux_sym_2222 (d : ℕ) (c : K[X]) : AuxStruct153 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem finsupp_eq_lem_121 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem aux_eq_lem_16158 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact finsupp_eq_lem_121 m

theorem aux_eq_lem_3726 {F : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsupp_eq_lem_121]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem mvpoly_eq_lem_102 (m : Fin 2 →₀ ℕ) (c : K) : mvpolyPolyAevalDef_23 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvpolyPolyAevalDef_23, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem coeff_sum_eq_lem_9 (F : AuxStruct153 K) : mvpolyPolyAevalDef_23 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [mvpolyPolyAevalDef_23, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_eq_lem_102 m _

theorem aux_eq_lem_3918 (F F' : AuxStruct153 K) : mvpolyPolyAevalDef_23 (F * F') = mvpolyPolyAevalDef_23 F * mvpolyPolyAevalDef_23 F' := map_mul _ _ _

theorem of_poly_lem_209 (d : ℕ) (c : K[X]) : (aux_sym_2222 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [aux_eq_lem_16158]; simp at hj ⊢; omega

theorem eq_of_poly_lem_233 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : mvpolyPolyAevalDef_23 (aux_sym_2222 d c) = c := by
  have e : mvpolyPolyAevalDef_23 (aux_sym_2222 d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [aux_sym_2222, mvpolyPolyAevalDef_23, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvpolyPolyAevalDef_23 _ = _
    rw [mvpoly_eq_lem_102]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem poly_le_lem_115 {F : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) : (mvpolyPolyAevalDef_23 F).natDegree ≤ d := by
  rw [coeff_sum_eq_lem_9]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := aux_eq_lem_3726 hF hm; omega

theorem mvpoly_coeff_eq_lem_45 {F : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyAevalDef_23 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [coeff_sum_eq_lem_9, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := aux_eq_lem_3726 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem poly_eq_of_mvpoly_eval_lem_2 {F : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) (aux_sym_3145 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvpolyPolyAevalDef_23 F).natDegree = d :=
  le_antisymm (poly_le_lem_115 hF) (le_natDegree_of_ne_zero (by rwa [mvpoly_coeff_eq_lem_45 hF]))

def auxDef_9137 : K[X] →+* FractionRing (AuxStruct153 K) :=
  eval₂RingHom ((algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K))).comp MvPolynomial.C)
    (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 1) /
      algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0))

theorem mvpoly_localization_ne_zero_lem : algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (AuxStruct153 K) (FractionRing (AuxStruct153 K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem localization_alg_hom_lem_3 {F : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) F =
      algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ^ d * auxDef_9137 (mvpolyPolyAevalDef_23 F) := by
  have hx := (mvpoly_localization_ne_zero_lem : algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [coeff_sum_eq_lem_9, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := aux_eq_lem_3726 hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [auxDef_9137, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem aux_eq_lem_4514 {F F' : AuxStruct153 K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : mvpolyPolyAevalDef_23 F = mvpolyPolyAevalDef_23 F') : F = F' :=
  IsFractionRing.injective (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (by
    rw [localization_alg_hom_lem_3 hF, localization_alg_hom_lem_3 hF', h])

theorem poly_lem_17 {D : AuxStruct153 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ mvpolyPolyAevalDef_23 D) :
    aux_sym_2222 h.natDegree h ∣ D := by
  by_cases h0 : mvpolyPolyAevalDef_23 D = 0
  · have : D = 0 := aux_eq_lem_4514 hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [mvpolyPolyAevalDef_23])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have aux_sym_6142 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have aux_sym_8921 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul aux_sym_8602 aux_sym_6142, ← hk]; exact poly_le_lem_115 hD
  refine ⟨aux_sym_2222 (δ - h.natDegree) k, aux_eq_lem_4514 hD ?_ ?_⟩
  · have := (of_poly_lem_209 h.natDegree h).mul (of_poly_lem_209 (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [aux_eq_lem_3918, eq_of_poly_lem_233 le_rfl, eq_of_poly_lem_233 (by omega), hk]

theorem mvpoly_poly_eq_lem_21 {h : K[X]} (h0 : h ≠ 0) : (aux_sym_2222 h.natDegree h).totalDegree = h.natDegree :=
  (of_poly_lem_209 _ _).totalDegree fun e => h0 (by
    have := eq_of_poly_lem_233 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [mvpolyPolyAevalDef_23])

theorem coeff_eq_lem_86 (G : (AuxStruct153 K)[X]) (i : ℕ) : (aux_sym_3706 G).coeff i = mvpolyPolyAevalDef_23 (G.coeff i) := by
  simp [aux_sym_3706, mvpolyPolyAevalDef_23]

theorem poly_lem_45 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : (aux_sym_3706 G).Monic := hG.monic.map _

theorem poly_eq_lem_105 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : (aux_sym_3706 G).natDegree = N := by
  rw [aux_sym_3706, hG.monic.natDegree_map, hG.deg]

theorem mvpoly_localization_lem_9 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    ((aux_sym_3706 G).map auxDef_9137).scaleRoots (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_eq_lem_86, (poly_lem_45 hG).natDegree_map, poly_eq_lem_105 hG]
  by_cases hi : i ≤ N
  · rw [localization_alg_hom_lem_3 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [mvpolyPolyAevalDef_23]

theorem aux_lem_18249 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (hi : Irreducible G) :
    Irreducible (aux_sym_3706 G) := by
  have h_step_52682 : Irreducible (G.map (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((poly_lem_45 hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := poly_eq_lem_105 hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have aux_sym_8200 : G.map (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K))) =
      (f.map auxDef_9137).scaleRoots (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ^ a) *
        (g.map auxDef_9137).scaleRoots (algebraMap (AuxStruct153 K) (FractionRing (AuxStruct153 K)) (MvPolynomial.X 0) ^ a) := by
    rw [← mvpoly_localization_lem_9 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map auxDef_9137).leadingCoeff, (hg.map auxDef_9137).leadingCoeff, mul_one]; exact one_ne_zero
  rcases h_step_52682.isUnit_or_isUnit aux_sym_8200 with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end aux_sym_5167.D
