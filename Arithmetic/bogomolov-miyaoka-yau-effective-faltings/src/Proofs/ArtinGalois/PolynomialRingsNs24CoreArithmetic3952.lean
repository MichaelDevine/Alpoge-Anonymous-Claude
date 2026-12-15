import Mathlib.Tactic
import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.SchemesCurves.AbelianVarietyPointsSchemesCurvesPoints
import Proofs.ArtinGalois.PlaceUltraNormLe822

namespace ExplicitBounds.PolynomialRingsNs24

open NumberField
section
variable {F : artinGaloisDef_1604} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem core_arithmetic_prop_lem_3952 {m m' : ℕ} {g : RingAut artinGaloisDef_782} (h : IsPrimeExistsPred10 m' g)
    (hm : m ≤ m') :
    IsPrimeExistsPred10 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : artinGaloisDef_1604}

theorem artin_galois_mem_lem_1114 (M : artinGaloisDef_1604) [NumberField M] :
    ∃ S : Finset artinGaloisDef_782, ∀ g : RingAut artinGaloisDef_782, (∀ a ∈ S, g a = a) → g ∈ primeDef_158 M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : artinGaloisDef_782), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : artinGaloisDef_782) * (b i : artinGaloisDef_782) := by
    have := congrArg (algebraMap M artinGaloisDef_782) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24.Place

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def IsNormAbsPrimeExistsPred (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem norm_eq_lem_262 {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) :
    ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem norm_le_lem_50 {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1)
    (h' : ξ ^ N = 1)
    (coeff_ne_zero_of_val_lem : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := norm_eq_lem_262 hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => coeff_ne_zero_of_val_lem ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have core_arithmetic_eq_lem_23628 : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact norm_le_lem_822 (by rwa [norm_mul, norm_eq_lem_262 hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have h_dvd_hyp_98 := norm_sum_lt_lem_6 (Finset.range N) one_pos fun i _ => core_arithmetic_eq_lem_23628 i
  rw [Finset.sum_sub_distrib, h7] at h_dvd_hyp_98
  exact hN (AbelianHeightsNs2.norm_iff_lem_4.1 (by simpa using h_dvd_hyp_98))

theorem norm_exists_lem_218 {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0)
    (h : ‖x ^ N - 1‖ < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ ‖x - ζ‖ < 1 := by
  by_contra h1
  have hm : (X ^ N - C 1 : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C 1 hN
  have h2 := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm x
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
  rw [h2] at h
  refine absurd h (not_lt.2 (Multiset.prod_induction (fun y : PadicAlgCl p => 1 ≤ ‖y‖) _
    (fun a b ha hb => ?_) (by simp) fun a ha => ?_))
  · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨ζ, h3, rfl⟩ := Multiset.mem_map.1 ha
    have h4 := (mem_roots hm.ne_zero).1 h3
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h4
    exact not_lt.1 fun h5 => h1 ⟨ζ, h4, h5⟩

theorem norm_eq_lem_338 (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (IsNormAbsPrimeExistsPred p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin hx
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : FiniteDimensional E (adjoin E (T : Set (PadicAlgCl p))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  generalize hL : adjoin E (T : Set (PadicAlgCl p)) = L at *
  have schemes_curves_eq_lem_3492 := algHom_ext_of_eq_adjoin E (K := PadicAlgCl p) hL.symm
  have hsub : (T : Set (PadicAlgCl p)) ⊆ L := hL ▸ subset_adjoin E _
  have iso : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : L), ‖σ y‖ = ‖(y : PadicAlgCl p)‖ := by
    intro σ y
    have h1 := minpoly.algHom_eq (σ.restrictScalars ℚ_[p]) σ.injective y
    have h2 := minpoly.algHom_eq (L.val.restrictScalars ℚ_[p]) L.val.injective y
    exact congrArg spectralValue (h1.trans h2.symm)
  let M : Submonoid L :=
    { carrier := {y | ∃ N, ¬ p ∣ N ∧ y ^ N = 1}
      one_mem' := ⟨1, hp.out.not_dvd_one, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨N, h1, h2⟩ ⟨N', h3, h4⟩
        refine ⟨N * N', fun h => (hp.out.dvd_mul.1 h).elim h1 h3, ?_⟩
        rw [mul_pow, pow_mul, h2, mul_comm N, pow_mul, h4, one_pow, one_pow, one_mul] }
  have hM : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : M), ‖σ y‖ = 1 := by
    rintro σ ⟨y, N, h1, h2⟩
    exact norm_eq_lem_262 h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := card_norm_sum_lt_lem_2 (fun σ : L →ₐ[E] PadicAlgCl p =>
    (σ : L →* PadicAlgCl p).comp M.subtype)
    le_rfl (fun σ y => (hM σ y).le) (fun σ τ coeff_ne_zero_of_val_lem => ?_) _ Finset.univ (fun σ => σ ⟨x, hx⟩) ‖x‖ rfl
    (fun y => ?_) L.val (Finset.mem_univ _)
  · simp at this
  · by_contra h1
    refine coeff_ne_zero_of_val_lem (schemes_curves_eq_lem_3492 fun t ht => ?_)
    obtain ⟨N, h2, h3⟩ := hT ht
    have h4 : (⟨t, hsub ht⟩ : L) ^ N = 1 := Subtype.ext h3
    by_contra h5
    refine h1 ⟨⟨⟨t, hsub ht⟩, N, h2, h4⟩, ?_⟩
    rw [one_mul]
    have core_arithmetic_eq_lem_23628 : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact norm_le_lem_50 h2 (core_arithmetic_eq_lem_23628 σ) (core_arithmetic_eq_lem_23628 τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (norm_sum_le_lem_64 _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem norm_exists_lem_228 {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p)
    {a : PadicAlgCl p}
    (ha : a ∈ adjoin ℚ_[p] (Set.range ι)) : ∃ w, ‖a‖ = ‖ι w‖ := by
  have h1 : ∀ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q ∈ ι.fieldRange.topologicalClosure := by
    intro q
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => ?_
    exact ι.fieldRange.le_topologicalClosure ⟨r, by simp⟩
  have h2 : a ∈ closure (Set.range ι) :=
    (adjoin_le_iff (T := ι.fieldRange.topologicalClosure.toIntermediateField h1)).2
      ι.fieldRange.le_topologicalClosure ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h2 _ (norm_pos_iff.2 h0)
  exact ⟨w, (norm_sum_le_lem_116 (by rwa [dist_eq_norm] at hw)).symm⟩

theorem artin_galois_eq_lem_10572 : IsFinrankPrimeNormExistsPred := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ artinGaloisDef_782 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ artinGaloisDef_782 := IsAlgClosure.isGalois ℚ artinGaloisDef_782
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k artinGaloisDef_782)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (IsNormAbsPrimeExistsPred p) by
    obtain ⟨a, ha⟩ := norm_eq_lem_338 E h
    obtain ⟨w, hw⟩ := norm_exists_lem_228 ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (IsNormAbsPrimeExistsPred p)),
    mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra artinGaloisDef_782 (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ artinGaloisDef_782 (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : artinGaloisDef_782 →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' artinGaloisDef_782 x) = γ (e x) :=
    fun x => φ.restrictNormal_commutes artinGaloisDef_782 x
  let g : primeDef_158 k := ⟨(φ.restrictNormal' artinGaloisDef_782).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, core_arithmetic_eq_lem_23628, h7, -, h_dvd_hyp_98⟩ :=
      norm_lt_lem_30 (e.comp (algebraMap ℚ⟮x⟯ artinGaloisDef_782))
    obtain ⟨ζ, h_eq_hyp_32, h_step_hyp_48100⟩ :=
      norm_exists_lem_218 core_arithmetic_eq_lem_23628 (h_dvd_hyp_98 ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace h_step_hyp_48100 : ‖e x - ζ‖ < 1 := h_step_hyp_48100
    have h_step_hyp_13094 := norm_le_lem_252 ((iso _).trans_lt h_step_hyp_48100) h_step_hyp_48100
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, h_eq_hyp_32⟩), sub_sub_sub_cancel_right] at h_step_hyp_13094
  · exact norm_le_lem_252 ((iso _).trans_lt h5) h5

end ExplicitBounds.PolynomialRingsNs24.Place

namespace ExplicitBounds.PolynomialRingsNs24

open MvPolynomial
variable {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_88 {σ : Type} (k : artinGaloisDef_1604)
    (f : MvPolynomial σ artinGaloisDef_782) :
    ∃ T : Finset (MvPolynomial σ artinGaloisDef_782), (∀ m ∈ T, ∀ d, m.coeff d ∈ k) ∧
      f ∈ Ideal.span (T : Set (MvPolynomial σ artinGaloisDef_782)) ∧
      ∀ x : σ → artinGaloisDef_782, (∀ g : primeDef_158 k, eval (fun i => g.1 (x i)) f = 0) → ∀ m ∈ T,
        eval x m = 0 := by
  classical
  obtain ⟨b, h1, -, h2, h3⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (FixedPoints.subfield (primeDef_158 k) artinGaloisDef_782) id)
      (Set.empty_subset (f.coeffs : Set artinGaloisDef_782))
  lift b to Finset artinGaloisDef_782 using f.coeffs.finite_toSet.subset h1
  have h4 : ∀ d, ∃ c : artinGaloisDef_782 → FixedPoints.subfield (primeDef_158 k) artinGaloisDef_782, ∑ a ∈ b,
    c a • a = f.coeff d :=
    fun d => by
      by_cases h : f.coeff d = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (h2 (coeff_mem_coeffs d h))
        exact ⟨c, hc⟩
  choose c hc using h4
  let F : artinGaloisDef_782 → MvPolynomial σ artinGaloisDef_782 :=
    fun a => ∑ d ∈ f.support, monomial d (c d a : artinGaloisDef_782)
  have h5 : f = ∑ a ∈ b, C a * F a := by
    simp only [F, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [← map_sum, ← hc]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  refine ⟨b.image F, ?_, h5 ▸ Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem F ha))), fun x hx => ?_⟩
  · simp only [Finset.forall_mem_image, F, coeff_sum, coeff_monomial]
    refine fun a _ d => sum_mem fun d' _ => ?_
    split_ifs
    · exact artin_galois_mem_lem_442 k (c d' a).2
    · exact zero_mem _
  · rw [Finset.forall_mem_image]
    refine linearIndepOn_finset_iff.1 (FixedPoints.linearIndependent_smul_of_linearIndependent
      (primeDef_158 k) artinGaloisDef_782 h3) (fun a => eval x (F a)) (funext fun g => ?_)
    have core_arithmetic_eq_lem_23628 := congrArg g.1 (hx g⁻¹)
    rw [h5, map_zero, map_sum, map_sum] at core_arithmetic_eq_lem_23628
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans core_arithmetic_eq_lem_23628
    have h7 : ∀ d, g.1 (c d a) = c d a := fun d => (c d a).2 g
    have h_dvd_hyp_98 : ∀ y, g.1 (g⁻¹.1 y) = y := fun y => g.1.apply_symm_apply y
    simp only [F, map_mul, eval_C, map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, h7, h_dvd_hyp_98]
    exact mul_comm _ _

end ExplicitBounds.PolynomialRingsNs24
