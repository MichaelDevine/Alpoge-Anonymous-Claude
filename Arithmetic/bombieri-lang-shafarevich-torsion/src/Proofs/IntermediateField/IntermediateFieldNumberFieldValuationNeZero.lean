module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHom
public import Proofs.General.LinIndepAlgHom
public import Proofs.IntermediateField.IntermediateFieldAlgHom6
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyExists
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe5
public import Proofs.General.AuxLemmas495
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs912
open NumberField IsDedekindDomain MvPolynomial
open aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem_12 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem aeval_eq_lem_40 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : numberFieldMvpolyCoeffDef_3 w u O) (h_step_43160 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (aux_sym_1515 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have h_step_22516 : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm h_step_22516 ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := aux_sym_1515 (aeval u P)
  have aux_sym_8036 : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact aux_sym_8036 hc
  have h_step_41280 : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ h_step_41280]
  have h_step_36023 := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at h_step_36023
  have hinv : algebraMap L K c⁻¹ ∈ O := (h_step_43160 _).2 h_step_36023
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have h_step_12390 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact aux_sym_8036
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ h_step_12390, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem intermediate_field_of_mvpoly_poly_lem {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (h_step_16576 : f.Monic) (aux_sym_5102 : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let aux_sym_7866 : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) aux_sym_7866).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [aux_sym_7866]
    · simp [aux_sym_7866]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) aux_sym_7866).toRingHom, h_step_16576.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact aux_sym_5102
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem alg_hom_aeval_eq_of_mvpoly_lem_2 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem le_of_number_field_kaehler_lem {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (h_step_43326 : AuxNs1400) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (h_step_206 : AuxNs4886.AuxStruct170 w' O' T) (h_step_1004 : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ AuxNs4886.smoothMultipliers_2 L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' h_step_206.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := AuxNs1271.eq_of_subring_sum_lem_2 O'.toSubring T h_step_206.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((h_step_43326 L' K' g T).2.1).1 h_step_206.indep
    simpa [aux_sym_198] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have h_step_21904 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have h_step_29086 : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← h_step_21904, mul_assoc, mul_inv_cancel₀ h_step_1004, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (h_step_206.above c).1 h_step_29086

theorem aux_lem_870 (hA : ringHomAlgHomDef_13) (hB : intermediateFieldDef_56) (h_step_43326 : AuxNs1400) : AuxNs912 := by
  intro L K F _ _ _ _ _ _ a ψ aux_sym_446 g m
  classical
  have halg := hA L K F a ψ aux_sym_446
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have aux_sym_8993 : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := aux_sym_8993.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, h_step_16576, aux_sym_5102, h_step_20222, hD⟩ :=
    AuxNs764.aux_lem_16387 L K g u hind hfin
  set φ : K := (m.coeff : K) with h_step_6776
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_12 hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_12 hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := AuxNs764.aux_lem_33 L K g u θ f A B D (Fin 2) _ s e aux_sym_8993 halg hadj aux_sym_5102 hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_step_5858, h_step_18062, h_step_47028, hf, hB', h_step_19628, h_step_5181, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have h_step_10328 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    intermediate_field_of_mvpoly_poly_lem h_step_18062 (h_step_16576.map _) h_step_47028
  obtain ⟨O, h_step_41784, h_step_43160, hrank⟩ := aux_sym_5167.aux_sym_6953.aux_lem_21332 L' K' g (algebraMap K K' ∘ u) w' h_step_5858
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_step_35968 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_step_20222
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨aux_sym_1515, hres⟩ := AuxNs764.aux_lem_26764 L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_step_18062 (h_step_16576.map _) h_step_47028 h_step_35968
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_step_19628 d)
    (by obtain ⟨d, hd⟩ := h_step_5181; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_step_41784 h_step_43160 hrank
  obtain ⟨O', h_step_40423, h_step_206⟩ := AuxNs4886.aux_sym_683 L' K' g w' O (algebraMap K K' ∘ u) h_step_5858 h_step_10328 h_step_41784 aux_sym_1515 hres
  have h_step_36023 : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have aux_sym_8200 : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := aux_sym_8200.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    aeval_eq_lem_40 h_step_5858 h_step_41784 h_step_43160 aux_sym_1515 (h_step_36023 P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    aeval_eq_lem_40 h_step_5858 h_step_41784 h_step_43160 aux_sym_1515 (h_step_36023 P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x aux_sym_6589 hx
    rw [map_mul, alg_hom_aeval_eq_of_mvpoly_lem_2 hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, aux_sym_6589, one_mul] at hx
  have h_step_40608 : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O h_step_41784 0)
  have h_step_32994 : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O h_step_41784 1)
  refine le_of_number_field_kaehler_lem h_step_43326 h_step_206 ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, h_step_40423]; exact h_step_32994) ?_
  exact hc

end aux_sym_5167.aux_sym_6953.Dual.AuxNs912

namespace aux_sym_5167.aux_sym_6953.Dual

public theorem aux_lem_16958 : auxDef_6013 :=
  AuxNs912.aux_lem_870 AuxNs912.aux_lem_13788 AuxNs912.aux_lem_13390

end aux_sym_5167.aux_sym_6953.Dual
