module
public import Proofs.ArtinGalois.ArtinGaloisNs310ArtinGaloisStruct106
public import Proofs.MatrixLinear.ArtinGaloisNs310LinIndepEq
public import Proofs.ArtinGalois.ArtinGaloisNs310ArtinGaloisEq
public import Proofs.ArtinGalois.AbelianHeightsNs50MvpolyPoly724
public import Proofs.ArtinGalois.GoodReductionPrimeSpectrum2
public import Proofs.ArtinGalois.AbelianHeightsNs268RingArtinGaloisLe
public import Proofs.CoreArithmetic.NeronCoreArithmeticEqPart4
public import Proofs.ArtinGalois.AbelianHeightsLePrimeSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs310
open NumberField IsDedekindDomain MvPolynomial
open Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_poly_ne_zero_lem_274 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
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

theorem polynomial_rings_prop_of_mvpoly_poly_lem_286 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : IsPrimeSpectrumPropPred20 w u O) (h_step_hyp_48764 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (zmodDef_48 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have h_val_hyp_138 : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm h_val_hyp_138 ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := zmodDef_48 (aeval u P)
  have coeff_ne_zero_of_val_lem : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact coeff_ne_zero_of_val_lem hc
  have h_val_hyp_252 : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ h_val_hyp_252]
  have h_step_hyp_40776 := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at h_step_hyp_40776
  have hinv : algebraMap L K c⁻¹ ∈ O := (h_step_hyp_48764 _).2 h_step_hyp_40776
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have h_lt_hyp_468 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact coeff_ne_zero_of_val_lem
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ h_lt_hyp_468, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem polynomial_rings_finite_of_mvpoly_poly_lem {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (h_step_hyp_18768 : f.Monic) (witt_subspace_prop_of_mvpoly_poly_lem_138 : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let zmodDef_278 : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) zmodDef_278).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [zmodDef_278]
    · simp [zmodDef_278]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) zmodDef_278).toRingHom, h_step_hyp_18768.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem polynomial_rings_eq_of_mvpoly_poly_lem_74 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem val_le_of_prime_spectrum_lem_60 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (h_step_hyp_48964 : MatrixLinearRelationsNs) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (h_step_hyp_260 : Neron.IsChart w' O' T) (h_ne_zero_hyp_34 : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ Neron.smoothMultipliers L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' h_step_hyp_260.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := CombinatoricsGraphNs168.combinatorics_graph_exists_of_sum_lem_2 O'.toSubring T h_step_hyp_260.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((h_step_hyp_48964 L' K' g T).2.1).1 h_step_hyp_260.indep
    simpa [sum_eq_lem_32] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have h_step_hyp_24750 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have h_mem_hyp_2236 : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← h_step_hyp_24750, mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_34, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (h_step_hyp_260.above c).1 h_mem_hyp_2236

theorem polynomial_rings_eq_lem_158 (hA : ArtinGaloisStruct106) (hB : ArtinGaloisStruct492) (h_step_hyp_48964 : MatrixLinearRelationsNs) : ArtinGaloisNs310 := by
  intro L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m
  classical
  have halg := hA L K F a ψ polynomial_rings_eq_lem_148
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have val_prod_le_lem_4 : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := val_prod_le_lem_4.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, h_step_hyp_18768, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_22856, hD⟩ :=
    AbelianHeightsNs50.artin_galois_eq_lem_5074 L K g u hind hfin
  set φ : K := (m.coeff : K) with h_step_hyp_7710
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := mvpoly_poly_ne_zero_lem_274 hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := mvpoly_poly_ne_zero_lem_274 hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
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
  obtain ⟨S, hS⟩ := AbelianHeightsNs50.mvpoly_poly_exists_lem L K g u θ f A B D (Fin 2) _ s e val_prod_le_lem_4 halg hadj witt_subspace_prop_of_mvpoly_poly_lem_138 hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_inj_hyp_40, h_eq_hyp_3164, h_coeff_eq_hyp_52, hf, hB', h_prod_le_hyp_10, h_step_hyp_5912, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have h_finite_hyp_38 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    polynomial_rings_finite_of_mvpoly_poly_lem h_eq_hyp_3164 (h_step_hyp_18768.map _) h_coeff_eq_hyp_52
  obtain ⟨O, h_eq_hyp_7290, h_step_hyp_48764, hrank⟩ := Arithmetic2.AbelianHeights.artin_galois_eq_lem_6680 L' K' g (algebraMap K K' ∘ u) w' h_inj_hyp_40
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_step_hyp_40712 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_step_hyp_22856
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨zmodDef_48, hres⟩ := AbelianHeightsNs50.artin_galois_eq_lem_8464 L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_eq_hyp_3164 (h_step_hyp_18768.map _) h_coeff_eq_hyp_52 h_step_hyp_40712
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_prod_le_hyp_10 d)
    (by obtain ⟨d, hd⟩ := h_step_hyp_5912; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_eq_hyp_7290 h_step_hyp_48764 hrank
  obtain ⟨O', h_subset_hyp_190, h_step_hyp_260⟩ := Neron.core_arithmetic_eq_lem_972 L' K' g w' O (algebraMap K K' ∘ u) h_inj_hyp_40 h_finite_hyp_38 h_eq_hyp_7290 zmodDef_48 hres
  have h_step_hyp_40776 : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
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
    have mvpoly_poly_tot_deg_le_lem_206 : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := mvpoly_poly_tot_deg_le_lem_206.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_286 h_inj_hyp_40 h_eq_hyp_7290 h_step_hyp_48764 zmodDef_48 (h_step_hyp_40776 P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_286 h_inj_hyp_40 h_eq_hyp_7290 h_step_hyp_48764 zmodDef_48 (h_step_hyp_40776 P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x core_arithmetic_eq_lem_15176 hx
    rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_74 hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, core_arithmetic_eq_lem_15176, one_mul] at hx
  have h_mem_hyp_3136 : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O h_eq_hyp_7290 0)
  have h_mem_hyp_2554 : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O h_eq_hyp_7290 1)
  refine val_le_of_prime_spectrum_lem_60 h_step_hyp_48964 h_step_hyp_260 ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, h_subset_hyp_190]; exact h_mem_hyp_2554) ?_
  exact hc

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs310

namespace Arithmetic2.AbelianHeights.Dual

public theorem polynomial_rings_eq_lem_3754 : IsCoreArithmeticEqPred1270 :=
  ArtinGaloisNs310.polynomial_rings_eq_lem_158 ArtinGaloisNs310.lin_indep_eq_lem_34 ArtinGaloisNs310.artin_galois_eq_lem_4136

end Arithmetic2.AbelianHeights.Dual
