import Proofs.Scheme.SchemeIntermediateFieldDerivation6

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs112

open AuxNs2369 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace AuxNs3851

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (x : K)

@[instance_reducible]
def aux_sym_6197 : Algebra O[X] F⟮x⟯ := (aeval (AdjoinSimple.gen F x)).toAlgebra

@[instance_reducible]
def aux_sym_971 : Algebra O[X] K :=
  ((algebraMap F⟮x⟯ K).comp (aeval (AdjoinSimple.gen F x)).toRingHom).toAlgebra

attribute [local instance] aux_sym_6197

theorem aux_sym_8097 : letI := aux_sym_971 O x; IsScalarTower O[X] F⟮x⟯ K :=
  letI := aux_sym_971 O x; IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem of_poly_lem_71 (p : O[X]) : letI := aux_sym_971 O x; algebraMap O[X] K p = aeval x p := by
  show algebraMap F⟮x⟯ K (aeval (AdjoinSimple.gen F x) p) = aeval x p
  have h := aeval_algHom_apply (IsScalarTower.toAlgHom O F⟮x⟯ K) (AdjoinSimple.gen F x) p
  simpa using h.symm

theorem poly_alg_hom_eq_lem_30 (p : O[X]) : ((algebraMap O[X] F⟮x⟯ p : F⟮x⟯) : K) = aeval x p :=
  of_poly_lem_71 O x p

theorem aux_injective_lem_2 (hx : Transcendental F x) : Function.Injective (algebraMap O[X] F⟮x⟯) := by
  intro p q h
  have h' := congrArg (fun w : F⟮x⟯ => (w : K)) h
  have e : ∀ r : O[X], aeval x r = aeval x (r.map (algebraMap O F)) :=
    fun r => (aeval_map_algebraMap F x r).symm
  simp only [poly_alg_hom_eq_lem_30] at h'
  rw [e p, e q] at h'
  exact Polynomial.map_injective _ (IsFractionRing.injective O F)
    ((transcendental_iff_injective.mp hx) h')


theorem aux_decl_9 (hx : Transcendental F x) : IsFractionRing O[X] F⟮x⟯ := by
  have : FaithfulSMul O[X] F⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (aux_injective_lem_2 O x hx)
  refine IsFractionRing.of_field _ _ fun w => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := F) (α := x) (w : K)).mp w.2
  obtain ⟨aux_sym_8407, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) r
  obtain ⟨aux_sym_6691, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) s
  refine ⟨C aux_sym_6691 * IsLocalization.integerNormalization (nonZeroDivisors O) r,
    C aux_sym_8407 * IsLocalization.integerNormalization (nonZeroDivisors O) s, ?_⟩
  apply Subtype.val_injective
  have e : ∀ t : O[X], aeval x t = aeval x (t.map (algebraMap O F)) :=
    fun t => (aeval_map_algebraMap F x t).symm
  have aux_sym_8036 : ∀ b ∈ nonZeroDivisors O, algebraMap F K (algebraMap O F b) ≠ 0 := by
    intro b hb
    rw [map_ne_zero_iff _ (algebraMap F K).injective,
      map_ne_zero_iff _ (IsFractionRing.injective O F)]
    exact nonZeroDivisors.ne_zero hb
  rw [IntermediateField.coe_div, poly_alg_hom_eq_lem_30, poly_alg_hom_eq_lem_30]
  simp only [map_mul, aeval_C]
  rw [e (IsLocalization.integerNormalization _ r), e (IsLocalization.integerNormalization _ s),
    h1, h2, hrs]
  rw [← algebraMap_smul F aux_sym_8407 r, ← algebraMap_smul F aux_sym_6691 s, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def]
  simp only [IsScalarTower.algebraMap_apply O F K]
  rw [show ∀ u v A B : K, u * (v * A) / (v * (u * B)) = (u * v) * A / ((u * v) * B) by
    intros; ring_nf]
  rw [mul_div_mul_left _ _ (mul_ne_zero (aux_sym_8036 aux_sym_6691 hb2) (aux_sym_8036 aux_sym_8407 hb1))]

theorem aux_decl_440 {z : K} (hz : z ∈ aux_sym_354 O x) : letI := aux_sym_971 O x; IsIntegral O[X] z := by
  letI := aux_sym_971 O x
  have hz' : IsIntegral (Algebra.adjoin O {x}) z := hz
  obtain ⟨f, hf, hfz⟩ := hz'
  have hmem : ∀ p : O[X], aeval x p ∈ Algebra.adjoin O {x} := fun p => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  let φ : O[X] →+* Algebra.adjoin O {x} := (aeval x).toRingHom.codRestrict _ hmem
  have hφ : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨p, rfl⟩ := hw
    exact ⟨p, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr (map_surjective φ hφ f)) hf
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap O[X] K = (algebraMap (Algebra.adjoin O {x}) K).comp φ := by
    exact RingHom.ext fun p => of_poly_lem_71 O x p
  rw [hcomp, ← eval₂_map, hq]
  exact hfz

theorem aux_decl_758 {y : K} (hxy : F⟮x, y⟯ = ⊤) (c : F⟮x⟯) (hc : y ^ 2 = c) (z : K) :
    ∃ p q : F⟮x⟯, z = p + q * y := by
  have hg : (Polynomial.X ^ 2 - C c : F⟮x⟯[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hgy : aeval y (Polynomial.X ^ 2 - C c : F⟮x⟯[X]) = 0 := by simp [hc]
  have hy : IsIntegral F⟮x⟯ y := ⟨_, hg, by simpa [aeval_def] using hgy⟩
  have hz : z ∈ (F⟮x⟯⟮y⟯ : IntermediateField F⟮x⟯ K) := by
    have : z ∈ (F⟮x⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, hxy]; trivial
    exact this
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hy.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨f, rfl⟩ := hz
  have aux_sym_8921 : (f %ₘ (Polynomial.X ^ 2 - C c)).natDegree < 2 := by
    have := natDegree_modByMonic_lt f hg (by
      intro h; have := congrArg natDegree h; simp [natDegree_X_pow_sub_C] at this)
    rwa [natDegree_X_pow_sub_C] at this
  refine ⟨(f %ₘ (Polynomial.X ^ 2 - C c)).coeff 0, (f %ₘ (Polynomial.X ^ 2 - C c)).coeff 1, ?_⟩
  have e : aeval y f = aeval y (f %ₘ (Polynomial.X ^ 2 - C c)) := by
    conv_lhs => rw [← modByMonic_add_div f (Polynomial.X ^ 2 - C c)]
    simp only [map_add, map_mul, hgy, zero_mul, add_zero]
  show aeval y f = _
  rw [e, aeval_eq_sum_range' aux_sym_8921]
  simp [Finset.sum_range_succ, Algebra.smul_def]


theorem conj (hx : Transcendental F x) (h2 : IsUnit (2 : O)) {y z : K} (hyL : y ∉ F⟮x⟯)
    (c p q : F⟮x⟯) (hc : y ^ 2 = c) (hz : letI := aux_sym_971 O x; IsIntegral O[X] z)
    (h_step_50983 : z = p + q * y) :
    (∃ P, algebraMap O[X] F⟮x⟯ P = p) ∧ ∃ N, algebraMap O[X] F⟮x⟯ N = p ^ 2 - q ^ 2 * c := by
  letI := aux_sym_971 O x
  haveI := aux_sym_8097 O x
  haveI := aux_decl_9 O x hx
  by_cases hq : q = 0
  · subst hq
    have hp : IsIntegral O[X] p := by
      refine IsIntegral.tower_bot (algebraMap F⟮x⟯ K).injective ?_
      simpa [h_step_50983] using hz
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp
    exact ⟨⟨P, hP⟩, P ^ 2, by rw [map_pow, hP]; ring⟩
  · set g : F⟮x⟯[X] := Polynomial.X ^ 2 - C (2 * p) * Polynomial.X + C (p ^ 2 - q ^ 2 * c)
      with h_step_45057
    have hgm : g.Monic := by rw [h_step_45057]; monicity!
    have hgd : g.natDegree = 2 := by rw [h_step_45057]; compute_degree!
    have h_step_5611 : aeval z g = 0 := by
      rw [h_step_45057]
      have two : ((2 : F⟮x⟯) : K) = 2 := map_ofNat (algebraMap F⟮x⟯ K) 2
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
        IntermediateField.algebraMap_apply, two]
      rw [h_step_50983]
      linear_combination (q : K) ^ 2 * hc
    have hzi : IsIntegral F⟮x⟯ z := ⟨g, hgm, by simpa [aeval_def] using h_step_5611⟩
    have hnot : z ∉ (algebraMap F⟮x⟯ K).range := by
      rintro ⟨w, hw⟩
      apply hyL
      have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
      have hy : y = (((w - p) / q : F⟮x⟯) : K) := by
        push_cast
        rw [eq_div_iff hq']
        have hw' : (w : K) = z := hw
        rw [hw', h_step_50983]
        ring
      rw [hy]
      exact SetLike.coe_mem _
    have aux_sym_8921 : 2 ≤ (minpoly F⟮x⟯ z).natDegree := by
      have h1 := minpoly.natDegree_pos hzi
      have h_step_48525 : (minpoly F⟮x⟯ z).natDegree ≠ 1 :=
        fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
      omega
    have aux_sym_2099 : g = minpoly F⟮x⟯ z :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzi) hgm (minpoly.dvd _ _ h_step_5611)
        (by rw [hgd]; exact aux_sym_8921)
    have aux_sym_5060 := minpoly.isIntegrallyClosed_eq_field_fractions' F⟮x⟯ hz
    rw [← aux_sym_2099] at aux_sym_5060
    have c1 := congrArg (fun f => f.coeff 1) aux_sym_5060
    have c0 := congrArg (fun f => f.coeff 0) aux_sym_5060
    simp only [h_step_45057, coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C, coeff_X_one] at c1 c0
    norm_num at c1 c0
    have h2' : IsUnit (2 : O[X]) := by
      have h := h2.map (C : O →+* O[X])
      rwa [map_ofNat] at h
    obtain ⟨v, aux_sym_6589⟩ := h2'.exists_left_inv
    have hv' : algebraMap O[X] F⟮x⟯ v * 2 = 1 := by
      have h := congrArg (algebraMap O[X] F⟮x⟯) aux_sym_6589
      rwa [map_mul, map_ofNat, map_one] at h
    refine ⟨⟨-(v * (minpoly O[X] z).coeff 1), ?_⟩, ⟨(minpoly O[X] z).coeff 0, ?_⟩⟩
    · rw [map_neg, map_mul]
      linear_combination (algebraMap O[X] F⟮x⟯ v) * c1 + p * hv'
    · linear_combination -c0

end AuxNs3851

theorem alg_hom_eq_lem_285 {A L : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field L] [Algebra A L] [IsFractionRing A L] {a s : A} (ha : Squarefree a) {q : L}
    (h : q ^ 2 * algebraMap A L a = algebraMap A L s) : ∃ Q, algebraMap A L Q = q := by
  have key := IsFractionRing.mk'_num_den' A q
  have aux_sym_6653 : algebraMap A L (IsFractionRing.den A q) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den A q).2
  rw [← key, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ aux_sym_6653)] at h
  have h' : IsFractionRing.num A q ^ 2 * a = s * (IsFractionRing.den A q : A) ^ 2 :=
    IsFractionRing.injective A L (by simpa [map_mul, map_pow] using h)
  have hdvd : (IsFractionRing.den A q : A) ^ 2 ∣ IsFractionRing.num A q ^ 2 * a :=
    ⟨s, by rw [h']; ring⟩
  have hda : (IsFractionRing.den A q : A) ^ 2 ∣ a :=
    ((IsFractionRing.num_den_reduced A q).symm.pow).dvd_of_dvd_mul_left hdvd
  have hu : IsUnit (IsFractionRing.den A q : A) := ha _ (by rwa [← sq])
  exact IsFractionRing.isInteger_of_isUnit_den hu

theorem AuxNs3851 : auxDef_7115 := by
  intro F K _ _ _ O _ x y a h2 hd hsq z
  obtain ⟨hx, hxy, hy2, hyL⟩ := hd
  letI := AuxNs3851.aux_sym_6197 O x
  haveI := AuxNs3851.aux_decl_9 O x hx
  have ha : aeval x a = y ^ 2 := by
    rw [hy2]; exact (aeval_map_algebraMap F x a).symm
  have hc : y ^ 2 = ((algebraMap O[X] F⟮x⟯ a : F⟮x⟯) : K) := by
    rw [AuxNs3851.poly_alg_hom_eq_lem_30, ha]
  constructor
  · intro hz
    have hzi := AuxNs3851.aux_decl_440 O x hz
    obtain ⟨p, q, hpq⟩ := AuxNs3851.aux_decl_758 x hxy _ hc z
    obtain ⟨⟨P, hP⟩, N, hN⟩ := AuxNs3851.conj O x hx h2 hyL _ p q hc hzi hpq
    have h_step_12763 : q ^ 2 * algebraMap O[X] F⟮x⟯ a = algebraMap O[X] F⟮x⟯ (P ^ 2 - N) := by
      rw [map_sub, map_pow, hP, hN]; ring
    obtain ⟨Q, hQ⟩ := alg_hom_eq_lem_285 hsq h_step_12763
    refine ⟨P, Q, ?_⟩
    rw [hpq, ← hP, ← hQ, AuxNs3851.poly_alg_hom_eq_lem_30, AuxNs3851.poly_alg_hom_eq_lem_30]
  · rintro ⟨p, q, rfl⟩
    have aux_sym_7472 : ∀ r : O[X], aeval x r ∈ Algebra.adjoin O {x} := fun r => by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩
    have hmem : ∀ r : O[X], aeval x r ∈ aux_sym_354 O x := fun r => by
      show IsIntegral (Algebra.adjoin O {x}) (aeval x r)
      exact isIntegral_algebraMap (x := (⟨aeval x r, aux_sym_7472 r⟩ : Algebra.adjoin O {x}))
    have hyc : y ∈ aux_sym_354 O x := by
      show IsIntegral (Algebra.adjoin O {x}) y
      refine ⟨Polynomial.X ^ 2 - C ⟨aeval x a, aux_sym_7472 a⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp [ha]
    exact (aux_sym_354 O x).add_mem (hmem p) ((aux_sym_354 O x).mul_mem (hmem q) hyc)

end aux_sym_5167.AuxNs6225.AuxNs112
