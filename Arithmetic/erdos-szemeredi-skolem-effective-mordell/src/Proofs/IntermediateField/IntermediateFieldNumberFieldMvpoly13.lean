module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe4
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417

open IsDedekindDomain NumberField AuxNs4420
open scoped WithZero

public theorem aux_lem_19727 : AuxNs4420 := by
  intro hloc L K _ _ _ _ g δ l w u D hl h_step_45958 hu hfin hδ h_step_32482
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, h_step_43160, hq⟩ := aux_lem_21332 L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_step_42874 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π aux_sym_5293 h_step_42874).2
  have h_step_15363 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_step_45958
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [h_step_32482]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    intermediate_field_alg_hom_of_number_field_lem u w π O hu hO h_step_43160 aux_sym_5293 h_step_42874 hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have h_step_22649 : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy h_step_33697 =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, h_step_33697⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have h_step_50107 : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have h_step_27687 : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_step_44108 : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (h_step_50107 _) (prod_mem fun i _ => pow_mem (h_step_27687 i) _)
  have h_step_22509 : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have h_step_40936 : ∀ P ∈ valuationMvpolySubringDef_3 w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    h_step_22649 _ (h_step_44108 P) ((hO P).2 hP)
  have h_step_31850 : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    h_step_22649 _ (inv_mem (h_step_44108 P)) (mvpoly_aeval_mem_of_number_field_lem u w π O hO aux_sym_5293 h_step_42874 hrank P hP hP1)
  have h_step_14575 : algebraMap L K π ∈ F := h_step_50107 π
  have aux_sym_10996 : algebraMap L K π ∈ O := (h_step_43160 π).2 h_step_42874.le
  let h_step_47286 : G := ⟨⟨_, h_step_14575⟩, aux_sym_10996⟩
  have h_step_49910 : h_step_47286 ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, aux_sym_6589⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [aux_sym_6589] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, h_step_43160, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have aux_sym_681 : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C h_step_47286 ∈ v.asIdeal := by
      have h : h_step_47286 ∈ v.asIdeal.under G := hmax ▸ h_step_49910
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C h_step_47286)).2 hmem
  have aux_sym_2511 : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact alg_hom_mem_of_intermediate_field_derivation_lem hloc w u hl h_step_15363 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (h_step_22649 _ (h_step_50107 c) ((h_step_43160 c).2 hc)))
      (fun i => (hrange _).2 (h_step_22649 _ (h_step_27687 i) (h_step_22509 i)))
      (fun P hP hP1 => (hrange _).2 (h_step_31850 P hP hP1)) aux_sym_681 (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have h_step_26873 : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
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
      S ∈ valuationMvpolySubringDef_3 w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ valuationMvpolySubringDef_3 w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, aux_sym_6094, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine mvpoly_poly_eq_zero_of_intermediate_field_lem w u O hO h_step_43160 hπ hrank hu (p.map (algebraMap G K))
      (aux_sym_6094.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 h_step_1237 hPc h_step_50477 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have h_step_30018 : ∀ k, b k ∈ C := fun k => mul_mem (h_step_40936 _ (hS k)) (c k).2
  have h_step_13458 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    mvpoly_aeval_ne_zero_of_coeff_lem w u hu (hS1 k)
  have h_step_42596 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := h_step_26873 ⟨_, aux_sym_2511 t.1 _ (h_step_30018 t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using h_step_42596
  choose s p hs hs1 hp aux_sym_2720 using fun aux_sym_1530 : (Fin g × Fin n) × Fin n =>
    coeff_aeval_lem_2 w u O hO hu ((a aux_sym_1530.1 aux_sym_1530.2 : G) : F).2 (a aux_sym_1530.1 aux_sym_1530.2).2
  have h_step_38143 : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ valuationMvpolySubringDef_3 w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ valuationMvpolySubringDef_3 w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ valuationMvpolySubringDef_3 w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      coeff_eq_lem_172 w u O hO h_step_43160 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have h_step_231 : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ valuationMvpolySubringDef_3 w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    coeff_prod_eq_of_mvpoly_lem_2 w u O hO h_step_43160 hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have h_step_53222 : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ aux_sym_1530 ∈ t, s aux_sym_1530) ∈ valuationMvpolySubringDef_3 w g ∧
      ∃ d, w.valuation L ((∏ aux_sym_1530 ∈ t, s aux_sym_1530).coeff d) = 1 := fun t =>
    coeff_prod_eq_of_mvpoly_lem_2 w u O hO h_step_43160 hπ hrank hu t s fun aux_sym_1530 _ => ⟨hs aux_sym_1530, hs1 aux_sym_1530⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ aux_sym_1530, s aux_sym_1530 := ⟨_, rfl⟩
  have h_step_1334 := hh ▸ h_step_38143 _ _ (h_step_231 Finset.univ) (h_step_53222 Finset.univ)
  have h_step_36904 : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ subringDef_36 w u (MvPolynomial.aeval u h) b := by
    intro k
    have h_step_12352 := h_step_38143 _ _ (h_step_231 (Finset.univ.erase k)) (h_step_53222 Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ aux_sym_1530, s aux_sym_1530) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact mvpoly_aeval_mem_lem_3 w u b _ _ h_step_12352.1 (mvpoly_aeval_ne_zero_of_coeff_lem w u hu h_step_12352.2)
  have h_step_29772 : ∀ aux_sym_1530, (MvPolynomial.aeval u (s aux_sym_1530))⁻¹ ∈
      subringDef_36 w u (MvPolynomial.aeval u h) b := by
    intro aux_sym_1530
    have h_step_12352 := h_step_38143 _ _ (h_step_231 Finset.univ) (h_step_53222 (Finset.univ.erase aux_sym_1530))
    have e : h = s aux_sym_1530 * ((∏ k, S k) * ∏ h_step_47765 ∈ Finset.univ.erase aux_sym_1530, s h_step_47765) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ aux_sym_1530)]; ring
    rw [e]
    exact mvpoly_aeval_mem_lem_3 w u b _ _ h_step_12352.1 (mvpoly_aeval_ne_zero_of_coeff_lem w u hu h_step_12352.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [h_step_13458 i]
  refine ⟨h, n, b, P, h_step_1334.1, h_step_1334.2, mvpoly_aeval_ne_zero_of_coeff_lem w u hu h_step_1334.2,
    fun k => ⟨h_step_1237 k, fun i => hPc k i, h_step_50477 k⟩, ?_, ?_⟩
  ·
    intro x
    have h_step_46792 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := h_step_46792.exists_integral_multiple
    obtain ⟨a', ha'⟩ := h_step_26873 ⟨_, hyx⟩
    have h_step_15471 : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change AuxNs6069 _ x
    rw [ex]
    have h_step_4938 : ∀ z : G,
        AuxNs6069 (subringDef_36 w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, aux_sym_874, aux_sym_2965, h_step_25411, hpz, h_step_7548⟩ := coeff_aeval_lem_2 w u O hO hu ((z : F)).2 z.2
      exact ⟨_, mvpoly_aeval_mem_lem_12 w u _ b hpz, _, mvpoly_aeval_mem_lem_12 w u _ b aux_sym_2965,
        mvpoly_aeval_ne_zero_of_coeff_lem w u hu h_step_25411, h_step_7548⟩
    refine (h_step_4938 y).aux_decl_130.mul (AuxNs6069.aux_sym_39 _ _ fun i _ => (h_step_4938 (a' i)).mul ?_)
    exact ⟨b i, aux_mem_lem_1879 w u _ b i, _, mvpoly_aeval_mem_lem_12 w u _ b (hS i), h_step_13458 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have aux_sym_10045 : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      mvpoly_aeval_ne_zero_of_coeff_lem w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← aux_sym_2720 ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (mvpoly_aeval_mem_lem_12 w u _ b (hp _)) (h_step_29772 _))
      (mul_mem (h_step_36904 i) (aux_mem_lem_1879 w u _ b i))

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417
