module

public import Proofs.ArtinGalois.CoreArithmeticNs2822ExpansionPolynomialRingsMvpoly
public import Proofs.ArtinGalois.PolynomialRingsNs1946ArtinGaloisEqPart2

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype ArtinGaloisNs1256.MatrixLinearNs158 CoreArithmeticNs2822

public theorem IsCardAbsSumLePred2 : CoreArithmeticNs2822 := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, h_step_hyp_23118, h_step_hyp_60506, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : ArtinGaloisNs758 := ArtinGaloisNs758.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (PolynomialRingsNs1946.artin_galois_mem_lem_946 E L Z hX).1
  set lt : Option ι → L := PolynomialRingsNs1946.IsCardAbsSumLePred2 Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have h_le_hyp_6126 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have h_eq_hyp_5878 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_36490 : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : AlgOfSize s E'.y 0 := by
    refine ⟨X none, fun h => ?_, mvpoly_poly_le_lem_296 (by omega) (mvpoly_poly_inj_le_lem_8 none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, AlgOfSize (G s) E'.y (E'.y i) := (h_mem_hyp_2498 E' s 0 0 h0 h0).2.2.2.2.1
  have h_step_hyp_62560 : ∀ o, AlgOfSize (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_36 s).le (artin_galois_eq_lem_6694 Z (hw.2.2 l))
  have sumDef_264 : ∀ j, AlgOfSize (G (G s)) E'.y (mvpolyPolyDef_1122 cone j) := by
    intro j
    have h_step_hyp_21568 : ∀ q, Bounded2 (ρ + 3) (schemesCurvesDef_318 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [schemesCurvesDef_318]
      exact mvpoly_poly_le_lem_296 (by omega)
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) ρ))
          (mvpoly_poly_inj_le_lem_8 _))
    have h_abs_hyp_36 : ∀ q, Bounded2 (s + (ρ + 3)) (C (cone.ℓ j q) * schemesCurvesDef_318 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (h_step_hyp_21568 q)
    have hsum := ((combinatorics_graph_eq_lem_6106 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => h_abs_hyp_36 q).1
    refine (h_step_hyp_56674 E' (G s) (Option ι)).1 lt _ h_step_hyp_62560 ⟨_, 1, mvpoly_poly_le_lem_296 ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, h_eq_hyp_5878, h_step_hyp_36490, h_le_hyp_6126]
    · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [mvpolyPolyDef_1122, PolynomialRingsNs1946.forms, schemesCurvesDef_318, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i ≤ s, AlgOfSize (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [h_eq_hyp_5878, h_step_hyp_36490, h_le_hyp_6126]
    refine (h_step_hyp_56674 E' (G s) (Option ι)).1 lt _ h_step_hyp_62560 ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      mvpoly_poly_le_lem_296 his (polynomial_rings_prop_of_mvpoly_poly_lem_318 cone.size.2.2.2.1 i), mvpoly_poly_le_lem_296 his (polynomial_rings_prop_of_mvpoly_poly_lem_318
        ((combinatorics_graph_eq_lem_6106 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.contDef_14.1]
  set g2 := G (G s) with hg2
  have det_eq_lem_132 : s + 2 ≤ g2 := hG.artin_galois_le_lem_3310 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.ConvexMeasureNs1988 g2 (mvpolyPolyDef_1122 cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, sumDef_264⟩
  have h_step_hyp_10432 : E'.ConvexMeasureNs1988 g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => deriv_coeff_nat_deg_le_lem_6 i (by have := i.2; omega)⟩
  have h_step_hyp_31840 : ∀ o, AlgOfSize g2 E'.y (lt o) := fun o => artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_36 _).le (h_step_hyp_62560 o)
  obtain ⟨F', h_step_hyp_6122, h_step_hyp_43890, h_step_hyp_3596⟩ := poly_nat_deg_eq_zero_lem_2 cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (mvpolyPolyDef_1122 cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => submodule_nat_deg_mem_of_mvpoly_poly_lem _ h_step_hyp_6122 h_step_hyp_43890 h_step_hyp_3596 (cone.contDef_14.2 o)
  choose a ha hx using fun o =>
    h_step_hyp_60506 E' g2 (Fin (n + 2)) (Fin d) (mvpolyPolyDef_1122 cone) _ (lt o) hFc h_step_hyp_10432 (h_step_hyp_31840 o) (hmem o)
  have h_cont_hyp_14 : E'.ConvexMeasureNs1988 (G g2) (mvpolyPolyDef_1122 cone) := ⟨hFc.1.trans (hG.core_arithmetic_le_lem_36 _).le, hFc.2.1.trans (hG.core_arithmetic_le_lem_36 _).le,
    fun j => artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_36 _).le (hFc.2.2 j)⟩
  choose p q hp hq polynomial_rings_eq_lem_1442 hpq using fun o j =>
    h_step_hyp_23118 E' (G g2) (Fin (n + 2)) (mvpolyPolyDef_1122 cone) (a o j) h_cont_hyp_14 (ha o j).2 (ha o j).1
  obtain ⟨D₀, h_step_hyp_20520, h_step_hyp_58352, h_step_hyp_29954, h_eq_hyp_3386, coreArithmeticDef_2274⟩ := CoreArithmeticStruct82 (mvpolyPolyDef_1122 cone) cone.y lt a p q hp hq polynomial_rings_eq_lem_1442 hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [h_eq_hyp_5878, h_step_hyp_36490, h_le_hyp_6126]
    exact h1.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  have h_le_hyp_7930 : G (G g2) = G^[4] s := rfl
  have h_eq_hyp_6070 : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [h_le_hyp_7930]
    exact hG.up (hG.log_le_lem_14 (hG.up (hG.tensor_liouville_le_lem_8 hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.core_arithmetic_le_lem_262 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have h_finrank_ne_zero_hyp_2 : homogeneousComponent m D₀ ≠ 0 := tot_deg_ne_zero_of_mvpoly_poly_lem_8 h_eq_hyp_3386
  have h_eq_hyp_6942 : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have h_step_hyp_24056 : (homogeneousComponent m D₀).totalDegree = m := h_eq_hyp_6942.totalDegree h_finrank_ne_zero_hyp_2
  set κ : Fin (n + 2) → E.K := fun j => PolynomialRingsNs1946.forms cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have matrix_eq_lem_2288 : mvpolyPolyDef_1122 cone = fun j => Z * algebraMap E.K L (κ j) := funext (polynomial_rings_eq_lem_1910 cone)
  refine ⟨homogeneousComponent m D₀, fun o => IsMvpolyPolyCoeffLePred cone.wt (m + o.elim 1 fun _ => 0) (h_step_hyp_20520 o),
    mvpoly_poly_le_lem_296 h_eq_hyp_6070 (polynomial_rings_prop_of_mvpoly_poly_lem_572 h_step_hyp_58352 m), fun o => ?_, h_finrank_ne_zero_hyp_2, by rw [h_step_hyp_24056]; exact h_eq_hyp_6942,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := artin_galois_prop_of_mvpoly_poly_lem_188 (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (h_step_hyp_29954 o)
    exact ⟨h1.1.trans h_eq_hyp_6070, fun k => mvpoly_poly_le_lem_296 h_eq_hyp_6070 (h1.2 k)⟩
  · rw [coeff_le_of_mvpoly_poly_lem_68]
    split_ifs with hi
    · right
      exact ⟨_, by rw [h_step_hyp_24056, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have val_fld_4140 : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, PolynomialRingsNs1946.IsCardAbsSumLePred2]
    have h1 := coreArithmeticDef_2274 o
    rw [matrix_eq_lem_2288, hc0, val_fld_4140] at h1
    have h2 := artin_galois_eq_of_mvpoly_poly_lem_108 hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (h_step_hyp_20520 o) h1
    rw [abelianHeightsDef_36, matrix_eq_lem_2288, hc0, val_fld_4140]
    exact h2

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2
