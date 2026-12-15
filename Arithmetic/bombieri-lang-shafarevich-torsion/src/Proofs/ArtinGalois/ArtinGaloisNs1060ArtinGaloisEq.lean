module
public import Proofs.ArtinGalois.ArtinGaloisSpreadNs6SpreadMvpolyPolyPrime
public import Proofs.ArtinGalois.AbelianHeightsLePrimeSpectrum
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060

open IsDedekindDomain NumberField ArtinGaloisSpreadNs6
open scoped WithZero

public theorem artin_galois_eq_lem_6144 : ArtinGaloisSpreadNs6 := by
  intro hloc L K _ _ _ _ g δ l w u D hl h_log_height_eq_hyp_10 hu hfin hδ h_step_hyp_36800
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, h_step_hyp_48764, hq⟩ := artin_galois_eq_lem_6680 L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_dvd_hyp_206 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π nat_deg_lt_fld_2 h_dvd_hyp_206).2
  have h_val_hyp_92 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_eq_hyp_10
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [h_step_hyp_36800]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    polynomial_rings_prop_of_prime_spectrum_val_lem u w π O hu hO h_step_hyp_48764 nat_deg_lt_fld_2 h_dvd_hyp_206 hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have h_step_hyp_25626 : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy h_mem_hyp_2612 =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, h_mem_hyp_2612⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have h_step_hyp_56608 : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have h_mem_hyp_2136 : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_step_hyp_49836 : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (h_step_hyp_56608 _) (prod_mem fun i _ => pow_mem (h_mem_hyp_2136 i) _)
  have h_mem_hyp_1800 : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have h_mvpoly_poly_mem_hyp_14 : ∀ P ∈ mvpolyPolyPrimeSpectrumDef w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    h_step_hyp_25626 _ (h_step_hyp_49836 P) ((hO P).2 hP)
  have h_step_hyp_36104 : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    h_step_hyp_25626 _ (inv_mem (h_step_hyp_49836 P)) (mvpoly_poly_mem_lem_198 u w π O hO nat_deg_lt_fld_2 h_dvd_hyp_206 hrank P hP hP1)
  have h_mem_hyp_1174 : algebraMap L K π ∈ F := h_step_hyp_56608 π
  have val_fld_6744 : algebraMap L K π ∈ O := (h_step_hyp_48764 π).2 h_dvd_hyp_206.le
  let h_step_hyp_53400 : G := ⟨⟨_, h_mem_hyp_1174⟩, val_fld_6744⟩
  have h_ideal_mem_hyp_58 : h_step_hyp_53400 ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [core_arithmetic_eq_lem_15176] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, h_step_hyp_48764, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have prop_fld_54 : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C h_step_hyp_53400 ∈ v.asIdeal := by
      have h : h_step_hyp_53400 ∈ v.asIdeal.under G := hmax ▸ h_ideal_mem_hyp_58
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C h_step_hyp_53400)).2 hmem
  have diff_deriv_eq_lem_12 : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact artin_galois_prop_of_prime_spectrum_finrank_lem hloc w u hl h_val_hyp_92 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (h_step_hyp_25626 _ (h_step_hyp_56608 c) ((h_step_hyp_48764 c).2 hc)))
      (fun i => (hrange _).2 (h_step_hyp_25626 _ (h_mem_hyp_2136 i) (h_mem_hyp_1800 i)))
      (fun P hP hP1 => (hrange _).2 (h_step_hyp_36104 P hP hP1)) prop_fld_54 (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have h_mem_hyp_2074 : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ mvpolyPolyPrimeSpectrumDef w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ mvpolyPolyPrimeSpectrumDef w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine mvpoly_poly_exists_of_coeff_lem_6 w u O hO h_step_hyp_48764 hπ hrank hu (p.map (algebraMap G K))
      (matrix_linear_eq_lem_7668.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 h_step_hyp_1450 hPc h_prod_le_hyp_18 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have h_mem_hyp_2310 : ∀ k, b k ∈ C := fun k => mul_mem (h_mvpoly_poly_mem_hyp_14 _ (hS k)) (c k).2
  have h_mvpoly_poly_hyp_42 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    mvpoly_poly_ne_zero_lem_208 w u hu (hS1 k)
  have h_step_hyp_48144 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := h_mem_hyp_2074 ⟨_, diff_deriv_eq_lem_12 t.1 _ (h_mem_hyp_2310 t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using h_step_hyp_48144
  choose s p hs hs1 hp mvpoly_poly_submodule_exists_lem_6 using fun convexMeasureDef_126 : (Fin g × Fin n) × Fin n =>
    mvpoly_poly_coeff_exists_lem_42 w u O hO hu ((a convexMeasureDef_126.1 convexMeasureDef_126.2 : G) : F).2 (a convexMeasureDef_126.1 convexMeasureDef_126.2).2
  have h_step_hyp_43198 : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ mvpolyPolyPrimeSpectrumDef w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ mvpolyPolyPrimeSpectrumDef w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ mvpolyPolyPrimeSpectrumDef w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      artin_galois_prop_of_mvpoly_poly_lem_390 w u O hO h_step_hyp_48764 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have h_step_hyp_294 : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ mvpolyPolyPrimeSpectrumDef w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    prod_mem_of_mvpoly_poly_lem_24 w u O hO h_step_hyp_48764 hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have h_step_hyp_60120 : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ convexMeasureDef_126 ∈ t, s convexMeasureDef_126) ∈ mvpolyPolyPrimeSpectrumDef w g ∧
      ∃ d, w.valuation L ((∏ convexMeasureDef_126 ∈ t, s convexMeasureDef_126).coeff d) = 1 := fun t =>
    prod_mem_of_mvpoly_poly_lem_24 w u O hO h_step_hyp_48764 hπ hrank hu t s fun convexMeasureDef_126 _ => ⟨hs convexMeasureDef_126, hs1 convexMeasureDef_126⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ convexMeasureDef_126, s convexMeasureDef_126 := ⟨_, rfl⟩
  have h_eq_hyp_206 := hh ▸ h_step_hyp_43198 _ _ (h_step_hyp_294 Finset.univ) (h_step_hyp_60120 Finset.univ)
  have h_step_hyp_41820 : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b := by
    intro k
    have h_prod_mem_hyp_4 := h_step_hyp_43198 _ _ (h_step_hyp_294 (Finset.univ.erase k)) (h_step_hyp_60120 Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ convexMeasureDef_126, s convexMeasureDef_126) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact mvpoly_poly_mem_lem_138 w u b _ _ h_prod_mem_hyp_4.1 (mvpoly_poly_ne_zero_lem_208 w u hu h_prod_mem_hyp_4.2)
  have h_step_hyp_33802 : ∀ convexMeasureDef_126, (MvPolynomial.aeval u (s convexMeasureDef_126))⁻¹ ∈
      primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b := by
    intro convexMeasureDef_126
    have h_prod_mem_hyp_4 := h_step_hyp_43198 _ _ (h_step_hyp_294 Finset.univ) (h_step_hyp_60120 (Finset.univ.erase convexMeasureDef_126))
    have e : h = s convexMeasureDef_126 * ((∏ k, S k) * ∏ h_step_hyp_53974 ∈ Finset.univ.erase convexMeasureDef_126, s h_step_hyp_53974) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ convexMeasureDef_126)]; ring
    rw [e]
    exact mvpoly_poly_mem_lem_138 w u b _ _ h_prod_mem_hyp_4.1 (mvpoly_poly_ne_zero_lem_208 w u hu h_prod_mem_hyp_4.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [h_mvpoly_poly_hyp_42 i]
  refine ⟨h, n, b, P, h_eq_hyp_206.1, h_eq_hyp_206.2, mvpoly_poly_ne_zero_lem_208 w u hu h_eq_hyp_206.2,
    fun k => ⟨h_step_hyp_1450 k, fun i => hPc k i, h_prod_le_hyp_18 k⟩, ?_, ?_⟩
  ·
    intro x
    have h_step_hyp_52858 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := h_step_hyp_52858.exists_integral_multiple
    obtain ⟨a', ha'⟩ := h_mem_hyp_2074 ⟨_, hyx⟩
    have h_step_hyp_17542 : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change ArtinGaloisSpreadNs8 _ x
    rw [ex]
    have h_step_hyp_5636 : ∀ z : G,
        ArtinGaloisSpreadNs8 (primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, core_arithmetic_eq_zero_lem_70, log_height_finrank_log_le_lem_8, h_eq_zero_hyp_76, hpz, h_norm_hyp_18⟩ := mvpoly_poly_coeff_exists_lem_42 w u O hO hu ((z : F)).2 z.2
      exact ⟨_, mvpoly_poly_mem_lem_246 w u _ b hpz, _, mvpoly_poly_mem_lem_246 w u _ b log_height_finrank_log_le_lem_8,
        mvpoly_poly_ne_zero_lem_208 w u hu h_eq_zero_hyp_76, h_norm_hyp_18⟩
    refine (h_step_hyp_5636 y).core_arithmetic_eq_lem_90.mul (ArtinGaloisSpreadNs8.core_arithmetic_prop_lem_8 _ _ fun i _ => (h_step_hyp_5636 (a' i)).mul ?_)
    exact ⟨b i, mvpoly_poly_mem_lem_204 w u _ b i, _, mvpoly_poly_mem_lem_246 w u _ b (hS i), h_mvpoly_poly_hyp_42 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have artin_galois_eq_lem_9628 : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      mvpoly_poly_ne_zero_lem_208 w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← mvpoly_poly_submodule_exists_lem_6 ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (mvpoly_poly_mem_lem_246 w u _ b (hp _)) (h_step_hyp_33802 _))
      (mul_mem (h_step_hyp_41820 i) (mvpoly_poly_mem_lem_204 w u _ b i))

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060
