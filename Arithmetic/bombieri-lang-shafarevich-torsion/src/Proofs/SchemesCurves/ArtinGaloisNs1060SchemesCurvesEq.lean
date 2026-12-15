module
public import Proofs.ArtinGalois.ArtinGaloisNs1060PrimeSpectrumAbs
public import Proofs.ArtinGalois.ArtinGaloisNs1060ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1060MvpolyPoly122
public import Proofs.MatrixLinear.ArtinGaloisNs1060NatDegLe
public import Proofs.AbelianHeights.ArtinGaloisNs1060LeCoeff

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060

open IsDedekindDomain NumberField

section PolynomialRingsNs1502
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma schemes_curves_eq_lem_1338 [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma schemes_curves_eq_lem_1682 [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    {M : Type} [AddCommGroup M] [Module K' M] [Module L' M] [IsScalarTower L' K' M]
    (D₁ D₂ : Derivation L' K' M) (h : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  set D := D₁ - D₂ with hD
  have hP : ∀ p : P, D (algebraMap P K' p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hPK, MvPolynomial.aeval_C]
      exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hPK (MvPolynomial.X i),
        MvPolynomial.aeval_X]
      rw [hD, Derivation.sub_apply, h, sub_self, smul_zero]
  letI : Module P M := Module.compHom M (algebraMap P K')
  haveI : IsScalarTower P K' M := ⟨fun p x m => mul_smul (algebraMap P K' p) x m⟩
  let D' : Derivation P K' M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun p x => by
        change D (algebraMap P K' p * x) = algebraMap P K' p • D x
        rw [Derivation.leibniz, hP, smul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext x
  have hx : D x = 0 := by
    change D' x = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D',
      Subsingleton.elim (KaehlerDifferential.D P K' x) 0, map_zero]
  rw [hD, Derivation.sub_apply, sub_eq_zero] at hx
  exact hx

end PolynomialRingsNs1502

section SchemesCurvesNs112
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma schemes_curves_mem_lem_106 {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
    (D : Derivation R₀ K K) {S : Set K} {T : Subring K} (hST : Subring.closure S ≤ T)
    (hS : ∀ s ∈ S, D s ∈ T) : ∀ x ∈ Subring.closure S, D x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact T.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact T.neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (hST hx') hy) (T.mul_mem (hST hy') hx)

private lemma artin_galois_mem_of_mvpoly_poly_lem_90 (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : IsPrimeSpectrumValAbsExistsPred2 w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma schemes_curves_prop_lem_1356 (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma schemes_curves_exists_lem_256 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_hyp_1960, core_arithmetic_eq_lem_9086⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 h_ne_zero_hyp_1960, ?_⟩
  rw [← hxs, ← core_arithmetic_eq_lem_9086]; ring

private lemma schemes_curves_exists_lem_204 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_hyp_1960, core_arithmetic_eq_lem_9086⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 h_ne_zero_hyp_1960, ?_⟩
  rw [← hxs, ← core_arithmetic_eq_lem_9086]; ring

end SchemesCurvesNs112

private lemma val_iff_of_prime_spectrum_lem_22 {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {h_prime_spectrum_hyp_2 : HeightOneSpectrum (𝓞 E)}
    (h : IsAbovePlace w h_prime_spectrum_hyp_2) (c : L) :
    h_prime_spectrum_hyp_2.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem schemes_curves_prop_lem_800 (hS : ArtinGaloisSpreadNs6) (hU : MvpolyPolyPrimeSpectrumStruct10) (hC : IsFinrankMemPred)
    (hP : AbelianHeightsNs414) : ArtinGaloisNs1060 := by
  intro hLog h_step_hyp_10462 L K _ _ _ _ g δ l w u hl h_log_height_eq_hyp_10 _ halg hu hfin hδ core_arithmetic_eq_lem_7230
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := schemes_curves_eq_lem_1338 u hu hfin
  obtain ⟨h, m, b, P, hh, h_step_hyp_26740, infPlaceFinPlaceDiscrDef, h_mem_hyp_1110, hfr, hst⟩ := hS hLog L K g δ l w u D hl h_log_height_eq_hyp_10 hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, h_prime_spectrum_hyp_2, u₀, h_step_hyp_28640, h_ne_zero_hyp_810, h_step_hyp_56064, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh h_step_hyp_26740 fun k => (h_mem_hyp_1110 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, h_mem_hyp_2074, h_mem_hyp_1296, h_step_hyp_42578, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set h_eq_hyp_9212 := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with h_mem_hyp_370
  set φ : K →+* h_eq_hyp_9212 := (algebraMap K (AlgebraicClosure K)).codRestrict h_eq_hyp_9212
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K h_eq_hyp_9212 := φ.toAlgebra
  have h_mvpoly_poly_hyp_50 : ∀ c : L, φ (algebraMap L K c) = algebraMap E h_eq_hyp_9212 (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have h_inj_hyp_330 : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with h_step_hyp_24626
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with h_step_hyp_4686
  have h_surj_hyp_32 : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have h_eq_hyp_6194 : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (h_mvpoly_poly_hyp_50 c).symm
    · intro i
      simp
  have h_step_hyp_39192 : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [h_step_hyp_4686, Polynomial.map_map, h_eq_hyp_6194, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (h_mem_hyp_1110 k).2.2, map_zero]
  have h_eq_hyp_1824 : ∀ d, h_prime_spectrum_hyp_2.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [h_step_hyp_24626, MvPolynomial.coeff_map, val_iff_of_prime_spectrum_lem_22 h_step_hyp_28640]; exact hh d
  set R := primeSpectrumDef_60 h_prime_spectrum_hyp_2 (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, h_step_hyp_50566, h_step_hyp_25926, h_step_hyp_36716⟩ := hP E h_eq_hyp_9212 g m h_prime_spectrum_hyp_2 (φ ∘ u) h' (φ ∘ b) P' u₀ h_mem_hyp_1296 h_eq_hyp_1824 h_ne_zero_hyp_810 h_step_hyp_56064
    fun k => ⟨(h_mem_hyp_1110 k).1.map _, fun i d => by
      rw [h_step_hyp_4686]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [val_iff_of_prime_spectrum_lem_22 h_step_hyp_28640]; exact (h_mem_hyp_1110 k).2.1 i d, h_step_hyp_39192 k, hsplit k⟩
  have matrix_linear_mem_lem_1642 : ∀ c : E, h_prime_spectrum_hyp_2.valuation E c ≤ 1 → algebraMap E h_eq_hyp_9212 c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have artin_galois_iff_lem_616 : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have artin_galois_eq_zero_lem_826 : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have mvpoly_poly_coeff_eq_lem_106 : primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [h_mvpoly_poly_hyp_50]
      exact matrix_linear_mem_lem_1642 _ ((val_iff_of_prime_spectrum_lem_22 h_step_hyp_28640 c).2 hc)
    · exact artin_galois_iff_lem_616 i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, h_surj_hyp_32]; exact mem_inv
    · exact artin_galois_eq_zero_lem_826 k
  obtain ⟨D₀, h_eq_hyp_3386⟩ := schemes_curves_eq_lem_1338 (L' := E) (φ ∘ u) h_mem_hyp_1296 h_step_hyp_42578
  haveI : IsScalarTower L K h_eq_hyp_9212 := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have h_eq_hyp_1154 : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := schemes_curves_eq_lem_1682 u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K h_eq_hyp_9212).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, h_eq_hyp_3386, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K h_eq_hyp_9212 => d x) this
  set D' : Fin g → Derivation E h_eq_hyp_9212 h_eq_hyp_9212 := fun j => ((l : h_eq_hyp_9212) ^ e) • D₀ j with hD'
  have h_step_hyp_58212 : ∀ i j, D' j (φ (u i)) = if i = j then (l : h_eq_hyp_9212) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, h_eq_hyp_3386, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have h_step_hyp_25824 : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [h_step_hyp_58212]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have h_step_hyp_41428 : ∀ j (c : E), D' j (algebraMap E h_eq_hyp_9212 c) = 0 := fun j c => (D' j).map_algebraMap c
  have h_eq_hyp_2056 : Subring.closure (IsPrimeSpectrumValAbsExistsPred2 h_prime_spectrum_hyp_2 ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact matrix_linear_mem_lem_1642 c hc
    · exact artin_galois_iff_lem_616 i
  have h_mem_hyp_3808 : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (IsPrimeSpectrumValAbsExistsPred2 h_prime_spectrum_hyp_2 ∪ Set.range (φ ∘ u)) :=
    artin_galois_mem_of_mvpoly_poly_lem_90 h_prime_spectrum_hyp_2 (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' h_eq_hyp_1824
  have h_step_hyp_23066 : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine schemes_curves_mem_lem_106 (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [h_step_hyp_41428]; exact R.zero_mem
    · exact h_step_hyp_25824 j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine schemes_curves_mem_lem_106 (D' j) h_eq_hyp_2056 ?_ _ h_mem_hyp_3808
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [h_step_hyp_41428]; exact R.zero_mem
      · exact h_step_hyp_25824 j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, h_eq_hyp_1154, smul_eq_mul,
        show ((l : h_eq_hyp_9212) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact mvpoly_poly_coeff_eq_lem_106 (hst j k)
  have h_eq_hyp_7502 : ∀ x : h_eq_hyp_9212, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := h_mem_hyp_2074 x
    refine Finset.sum_induction _ (fun x : h_eq_hyp_9212 => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => schemes_curves_exists_lem_256) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine schemes_curves_exists_lem_204 ?_ ?_
    · obtain ⟨a, d, hd, h_step_hyp_47982⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have core_arithmetic_exists_lem_828 : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E h_eq_hyp_9212 (algebraMap (𝓞 E) E a), matrix_linear_mem_lem_1642 _ (h_prime_spectrum_hyp_2.valuation_le_one a),
        algebraMap E h_eq_hyp_9212 (algebraMap (𝓞 E) E d), matrix_linear_mem_lem_1642 _ (h_prime_spectrum_hyp_2.valuation_le_one d),
        (map_ne_zero _).2 core_arithmetic_exists_lem_828, ?_⟩
      rw [← h_step_hyp_47982, ← map_mul, div_mul_cancel₀ _ core_arithmetic_exists_lem_828]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, mvpoly_poly_coeff_eq_lem_106 hr, φ s, mvpoly_poly_coeff_eq_lem_106 hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have h_step_hyp_4140 : (l : 𝓞 E) ∈ h_prime_spectrum_hyp_2.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_eq_hyp_10
    have h2 := (h_step_hyp_28640 (l : L)).2 h1
    rw [map_natCast] at h2
    exact (h_prime_spectrum_hyp_2.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), artin_galois_iff_lem_616 i⟩
  obtain ⟨O, hO⟩ := h_step_hyp_10462 E h_eq_hyp_9212 g l e h_prime_spectrum_hyp_2 R u' D' ev hl h_step_hyp_4140 h_mem_hyp_1296 (schemes_curves_prop_lem_1356 R h_eq_hyp_7502)
    h_step_hyp_42578 (fun c hc => ⟨matrix_linear_mem_lem_1642 c hc, h_step_hyp_50566 c hc _⟩) h_step_hyp_36716 (fun i j => h_step_hyp_58212 i j) h_step_hyp_23066
  refine core_arithmetic_eq_lem_7230 E h_eq_hyp_9212 h_prime_spectrum_hyp_2 hcomp h_step_hyp_28640 ⟨fun i => ev (u' i), O, fun i => h_step_hyp_36716 _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060

namespace Arithmetic2.AbelianHeights.Neron

public theorem schemes_curves_eq_lem_3280 : ArtinGaloisNs1060 :=
  ArtinGaloisNs1060.schemes_curves_prop_lem_800 ArtinGaloisNs1060.artin_galois_eq_lem_6144 ArtinGaloisNs1060.artin_galois_eq_lem_7588
    ArtinGaloisNs1060.sum_exists_lem_132 ArtinGaloisNs1060.abelian_heights_ne_zero_lem_58

end Arithmetic2.AbelianHeights.Neron
