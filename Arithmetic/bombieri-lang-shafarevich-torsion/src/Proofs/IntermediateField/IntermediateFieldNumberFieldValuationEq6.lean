module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation13
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly13
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyExists2
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleLe
public import Proofs.NumberField.NumberFieldValuationMvpolyLe4

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417

open IsDedekindDomain NumberField

section AuxNs4363
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma derivation_eq_of_intermediate_field_lem_2 [CharZero L'] {n : ℕ} (u : Fin n → K')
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

private lemma eq_of_intermediate_field_derivation_lem_4 [CharZero L'] {n : ℕ} (u : Fin n → K')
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

end AuxNs4363

section AuxNs934
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma subring_mem_of_derivation_lem {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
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

private lemma aux_sym_8037 (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : algHomDef_95 w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma of_subring_lem_22 (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma aux_lem_26949 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_step_52723, aux_sym_3988⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 h_step_52723, ?_⟩
  rw [← hxs, ← aux_sym_3988]; ring

private lemma aux_lem_21047 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_step_52723, aux_sym_3988⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 h_step_52723, ?_⟩
  rw [← hxs, ← aux_sym_3988]; ring

end AuxNs934

private lemma alg_hom_iff_of_number_field_lem_2 {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {h_step_15634 : HeightOneSpectrum (𝓞 E)}
    (h : IsAbovePlaceInternal w h_step_15634) (c : L) :
    h_step_15634.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem aux_lem_16615 (hS : AuxNs4420) (hU : intermediateFieldNumberFieldMvpolyDef_21) (hC : intermediateFieldNumberFieldFinrankDef_36)
    (hP : AuxNs4802) : AuxNs2417 := by
  intro hLog h_step_9196 L K _ _ _ _ g δ l w u hl h_step_45958 _ halg hu hfin hδ aux_sym_3246
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := derivation_eq_of_intermediate_field_lem_2 u hu hfin
  obtain ⟨h, m, b, P, hh, h_step_23650, aux_sym_8602, h_step_13890, hfr, hst⟩ := hS hLog L K g δ l w u D hl h_step_45958 hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, h_step_15634, u₀, h_step_25307, h_step_22970, h_step_49642, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh h_step_23650 fun k => (h_step_13890 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, h_step_26873, h_step_15817, h_step_37586, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set h_step_52698 := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with h_step_4225
  set φ : K →+* h_step_52698 := (algebraMap K (AlgebraicClosure K)).codRestrict h_step_52698
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K h_step_52698 := φ.toAlgebra
  have h_step_18507 : ∀ c : L, φ (algebraMap L K c) = algebraMap E h_step_52698 (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have h_step_53293 : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with h_step_21798
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with h_step_4114
  have h_step_22458 : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have h_step_35653 : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (h_step_18507 c).symm
    · intro i
      simp
  have h_step_34635 : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [h_step_4114, Polynomial.map_map, h_step_35653, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (h_step_13890 k).2.2, map_zero]
  have h_step_10390 : ∀ d, h_step_15634.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [h_step_21798, MvPolynomial.coeff_map, alg_hom_iff_of_number_field_lem_2 h_step_25307]; exact hh d
  set R := subringDef_36 h_step_15634 (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, h_step_44764, h_step_22921, h_step_32413⟩ := hP E h_step_52698 g m h_step_15634 (φ ∘ u) h' (φ ∘ b) P' u₀ h_step_15817 h_step_10390 h_step_22970 h_step_49642
    fun k => ⟨(h_step_13890 k).1.map _, fun i d => by
      rw [h_step_4114]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [alg_hom_iff_of_number_field_lem_2 h_step_25307]; exact (h_step_13890 k).2.1 i d, h_step_34635 k, hsplit k⟩
  have aux_sym_6621 : ∀ c : E, h_step_15634.valuation E c ≤ 1 → algebraMap E h_step_52698 c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have aux_sym_8079 : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have aux_sym_9110 : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have aux_sym_5060 : subringDef_36 w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [h_step_18507]
      exact aux_sym_6621 _ ((alg_hom_iff_of_number_field_lem_2 h_step_25307 c).2 hc)
    · exact aux_sym_8079 i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, h_step_22458]; exact mem_inv
    · exact aux_sym_9110 k
  obtain ⟨D₀, h_step_19176⟩ := derivation_eq_of_intermediate_field_lem_2 (L' := E) (φ ∘ u) h_step_15817 h_step_37586
  haveI : IsScalarTower L K h_step_52698 := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have h_step_6623 : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := eq_of_intermediate_field_derivation_lem_4 u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K h_step_52698).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, h_step_19176, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K h_step_52698 => d x) this
  set D' : Fin g → Derivation E h_step_52698 h_step_52698 := fun j => ((l : h_step_52698) ^ e) • D₀ j with hD'
  have h_step_51518 : ∀ i j, D' j (φ (u i)) = if i = j then (l : h_step_52698) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, h_step_19176, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have h_step_22830 : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [h_step_51518]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have h_step_36576 : ∀ j (c : E), D' j (algebraMap E h_step_52698 c) = 0 := fun j c => (D' j).map_algebraMap c
  have h_step_11691 : Subring.closure (algHomDef_95 h_step_15634 ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact aux_sym_6621 c hc
    · exact aux_sym_8079 i
  have h_step_48857 : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (algHomDef_95 h_step_15634 ∪ Set.range (φ ∘ u)) :=
    aux_sym_8037 h_step_15634 (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' h_step_10390
  have h_step_20424 : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine subring_mem_of_derivation_lem (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [h_step_36576]; exact R.zero_mem
    · exact h_step_22830 j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine subring_mem_of_derivation_lem (D' j) h_step_11691 ?_ _ h_step_48857
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [h_step_36576]; exact R.zero_mem
      · exact h_step_22830 j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, h_step_6623, smul_eq_mul,
        show ((l : h_step_52698) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact aux_sym_5060 (hst j k)
  have h_step_43002 : ∀ x : h_step_52698, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := h_step_26873 x
    refine Finset.sum_induction _ (fun x : h_step_52698 => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => aux_lem_26949) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine aux_lem_21047 ?_ ?_
    · obtain ⟨a, d, hd, h_step_42443⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have aux_sym_6653 : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E h_step_52698 (algebraMap (𝓞 E) E a), aux_sym_6621 _ (h_step_15634.valuation_le_one a),
        algebraMap E h_step_52698 (algebraMap (𝓞 E) E d), aux_sym_6621 _ (h_step_15634.valuation_le_one d),
        (map_ne_zero _).2 aux_sym_6653, ?_⟩
      rw [← h_step_42443, ← map_mul, div_mul_cancel₀ _ aux_sym_6653]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, aux_sym_5060 hr, φ s, aux_sym_5060 hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have h_step_3645 : (l : 𝓞 E) ∈ h_step_15634.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_step_45958
    have h2 := (h_step_25307 (l : L)).2 h1
    rw [map_natCast] at h2
    exact (h_step_15634.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), aux_sym_8079 i⟩
  obtain ⟨O, hO⟩ := h_step_9196 E h_step_52698 g l e h_step_15634 R u' D' ev hl h_step_3645 h_step_15817 (of_subring_lem_22 R h_step_43002)
    h_step_37586 (fun c hc => ⟨aux_sym_6621 c hc, h_step_44764 c hc _⟩) h_step_32413 (fun i j => h_step_51518 i j) h_step_20424
  refine aux_sym_3246 E h_step_52698 h_step_15634 hcomp h_step_25307 ⟨fun i => ev (u' i), O, fun i => h_step_32413 _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

public theorem aux_lem_26881 : AuxNs2417 :=
  AuxNs2417.aux_lem_16615 AuxNs2417.aux_lem_19727 AuxNs2417.aux_lem_24212
    AuxNs2417.aux_lem_13053 AuxNs2417.aux_lem_7041

end aux_sym_5167.aux_sym_6953.AuxNs4886
