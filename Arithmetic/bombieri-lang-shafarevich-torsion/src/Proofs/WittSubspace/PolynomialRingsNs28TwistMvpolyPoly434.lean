module
public import Proofs.WittSubspace.PolynomialRingsNs28SubmoduleSumStruct4

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open MvPolynomial

variable {τ : Type*}

private noncomputable def mvpolyPolyDef_434 (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma poly_eq_lem_166 (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    mvpolyPolyDef_434 W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [mvpolyPolyDef_434, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma coeff_eq_of_mvpoly_poly_lem_384 (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (mvpolyPolyDef_434 W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [poly_eq_lem_166, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma poly_eq_of_mvpoly_lem_122 (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    mvpolyPolyDef_434 W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [coeff_eq_of_mvpoly_poly_lem_384, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma witt_subspace_eq_of_mvpoly_poly_lem_14 (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (mvpolyPolyDef_434 W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (mvpolyPolyDef_434 W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [mvpolyPolyDef_434]) (fun i => by simp [mvpolyPolyDef_434])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev mvpolyPolyDef_738 :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma mvpoly_poly_ideal_iff_lem_8 (P : MvPolynomial σ ℚ) : mvpolyPolyDef_738 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def mvpolyPolyDef_558 :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (mvpolyPolyDef_738 𝔭)).comp (mvpolyPolyDef_434 w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, coeff_eq_of_mvpoly_poly_lem_384,
        (mvpoly_poly_ideal_iff_lem_8 𝔭 _).mpr (hhom P hP m)]

private lemma ideal_eq_of_mvpoly_poly_lem_44 (P : MvPolynomial σ ℚ) :
    mvpolyPolyDef_558 w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (mvpolyPolyDef_434 w P).map (mvpolyPolyDef_738 𝔭) :=
  rfl

private lemma inj_eq_lem_142 : Function.Injective (mvpolyPolyDef_558 w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [ideal_eq_of_mvpoly_poly_lem_44, Polynomial.eval_map, Polynomial.eval₂_at_one, witt_subspace_eq_of_mvpoly_poly_lem_14,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mvpoly_poly_ideal_iff_lem_8 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def mvpolyPolyDef_102 : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (mvpolyPolyDef_558 w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (inj_eq_lem_142 w 𝔭 hhom))

private lemma witt_subspace_eq_of_mvpoly_poly_lem_88 (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    mvpolyPolyDef_102 w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (mvpolyPolyDef_558 w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma poly_eq_of_mvpoly_lem_32 {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    mvpolyPolyDef_102 w 𝔭 hhom (mvpolyPolyDef_738 𝔭 F) =
      algebraMap _ _ (Polynomial.C (mvpolyPolyDef_738 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, witt_subspace_eq_of_mvpoly_poly_lem_88, ideal_eq_of_mvpoly_poly_lem_44,
    poly_eq_of_mvpoly_lem_122 w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma witt_subspace_le_of_mvpoly_poly_lem_24
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_step_hyp_14528 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (mvpolyPolyDef_738 𝔭 s / mvpolyPolyDef_738 𝔭 h))
    (h_ne_zero_hyp_1070 : mvpolyPolyDef_738 𝔭 s ≠ 0) : d ≤ m := by
  set G := mvpolyPolyDef_102 w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (mvpolyPolyDef_558 w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (witt_subspace_eq_of_mvpoly_poly_lem_88 w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have infPlaceFinPlaceDiscrDef : mvpolyPolyDef_738 𝔭 h ≠ 0 := fun h0 => h_step_hyp_14528 ((mvpoly_poly_ideal_iff_lem_8 𝔭 h).mp h0)
  have core_arithmetic_exists_lem_828 : Polynomial.C (mvpolyPolyDef_738 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr infPlaceFinPlaceDiscrDef) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, poly_eq_of_mvpoly_lem_32 w 𝔭 hhom hs,
    poly_eq_of_mvpoly_lem_32 w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr core_arithmetic_exists_lem_828), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (mvpolyPolyDef_738 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (mvpolyPolyDef_738 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact h_ne_zero_hyp_1070 this

private lemma poly_eq_of_mvpoly_lem_28
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_step_hyp_14528 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (mvpolyPolyDef_738 𝔭 s / mvpolyPolyDef_738 𝔭 h)) :
    mvpolyPolyDef_102 w 𝔭 hhom (mvpolyPolyDef_738 𝔭 s / mvpolyPolyDef_738 𝔭 h) = algebraMap _ _
      (Polynomial.C (mvpolyPolyDef_738 𝔭 s / mvpolyPolyDef_738 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases h_ne_zero_hyp_1070 : mvpolyPolyDef_738 𝔭 s = 0
  · simp [h_ne_zero_hyp_1070]
  have infPlaceFinPlaceDiscrDef : mvpolyPolyDef_738 𝔭 h ≠ 0 := fun h0 => h_step_hyp_14528 ((mvpoly_poly_ideal_iff_lem_8 𝔭 h).mp h0)
  have core_arithmetic_exists_lem_828 : Polynomial.C (mvpolyPolyDef_738 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr infPlaceFinPlaceDiscrDef) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, poly_eq_of_mvpoly_lem_32 w 𝔭 hhom hs,
    poly_eq_of_mvpoly_lem_32 w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr core_arithmetic_exists_lem_828), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ infPlaceFinPlaceDiscrDef, ← pow_add,
    Nat.sub_add_cancel (witt_subspace_le_of_mvpoly_poly_lem_24 hhom hs hh h_step_hyp_14528 hint h_ne_zero_hyp_1070)]

end Weights

private lemma witt_subspace_eq_zero_of_mvpoly_poly_lem_6 {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (mvpolyPolyDef_434 W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have h_eq_hyp_2758 := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at h_eq_hyp_2758
  have : (mvpolyPolyDef_434 W P).map f = 0 := hι (by rw [← h_eq_hyp_2758, map_zero])
  rw [← coeff_eq_of_mvpoly_poly_lem_384, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (abs_exists_lem_108 : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def mvpolyPolyIdealDef_4 : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) abs_exists_lem_108)

private lemma ideal_eq_of_mvpoly_poly_lem_74 (P : MvPolynomial σ ℚ) :
    mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108 (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, mvpolyPolyIdealDef_4, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [mvpolyPolyIdealDef_4, eval₂Hom_X', Sum.elim_inl]

private lemma mvpoly_poly_eq_lem_2046 (a : ℚ) :
    (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108 (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = mvpolyPolyDef_738 𝔭 (C a) := by
  rw [← rename_C Sum.inl, ideal_eq_of_mvpoly_poly_lem_74, Subalgebra.coe_algebraMap]
  rfl

private lemma mvpoly_poly_eq_lem_476 (i : σ) :
    (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108 (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      mvpolyPolyDef_738 𝔭 (X i) := by
  rw [← rename_X Sum.inl, ideal_eq_of_mvpoly_poly_lem_74, Subalgebra.coe_algebraMap]
  rfl

private lemma witt_subspace_eq_lem_470 (y : η) : mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108 (X (Sum.inr y)) = abs_exists_lem_108 y := by
  simp only [mvpolyPolyIdealDef_4, eval₂Hom_X', Sum.elim_inr]

private lemma witt_subspace_eq_lem_850 :
    (RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, ideal_eq_of_mvpoly_poly_lem_74, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact mvpoly_poly_ideal_iff_lem_8 𝔭 P

private lemma mvpoly_poly_mem_lem_252 (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108) := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hpe⟩ := (abs_exists_lem_108 y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) matrix_linear_eq_lem_7668
  refine ⟨q, hqm, ?_⟩
  have hcomp : (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (ideal_eq_of_mvpoly_poly_lem_74 𝔭 abs_exists_lem_108)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    witt_subspace_eq_lem_470, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma witt_subspace_mem_of_mvpoly_poly_lem_44 [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (abs_exists_lem_108 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = mvpolyPolyDef_738 𝔭 P / mvpolyPolyDef_738 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, witt_subspace_eq_lem_470,
    ideal_eq_of_mvpoly_poly_lem_74, ideal_eq_of_mvpoly_poly_lem_74, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((mvpoly_poly_ideal_iff_lem_8 𝔭 Q).mp h0))

private lemma surj_prop_of_mvpoly_poly_lem_8 {complex_analytic_eq_lem_98 : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (h_ideal_mem_hyp_38 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (complex_analytic_eq_lem_98 : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ complex_analytic_eq_lem_98, g ∈ (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108).range) :
    Function.Surjective (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108) := by
  intro x
  have hx := h_ideal_mem_hyp_38 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, ideal_eq_of_mvpoly_poly_lem_74, Algebra.smul_def]⟩

private lemma witt_subspace_mem_of_mvpoly_poly_lem_50 [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (h_step_hyp_26878 : ∀ y, mvpolyPolyDef_102 w 𝔭 hhom (abs_exists_lem_108 y) = algebraMap _ _
      (Polynomial.C (abs_exists_lem_108 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108)
  have hG : (mvpolyPolyDef_102 w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (mvpolyPolyDef_434 (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        poly_eq_of_mvpoly_lem_122 _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [mvpoly_poly_eq_lem_2046,
        poly_eq_of_mvpoly_lem_32 w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        poly_eq_of_mvpoly_lem_122 _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [mvpoly_poly_eq_lem_476,
          poly_eq_of_mvpoly_lem_32 w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [witt_subspace_eq_lem_470, h_step_hyp_26878, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact witt_subspace_eq_zero_of_mvpoly_poly_lem_6 _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem witt_subspace_eq_lem_2786 : IsWittSubspaceEqPred1482 := by
  intro hfin h_eq_hyp_7502 σ _ w 𝔭 h_step_hyp_14842 hhom
  obtain ⟨absDef_164, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨complex_analytic_eq_lem_98, h_ideal_mem_hyp_38⟩ := absDef_164.fg_top
  choose h d hh h_step_hyp_14528 T s hs hsum hint using fun g : complex_analytic_eq_lem_98 => h_eq_hyp_7502 σ w 𝔭 hhom (g : _) g.1.2
  let abs_exists_lem_108 (y : Σ g : complex_analytic_eq_lem_98, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨mvpolyPolyDef_738 𝔭 (s y.1 y.2) / mvpolyPolyDef_738 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108) := by
    refine surj_prop_of_mvpoly_poly_lem_8 𝔭 abs_exists_lem_108 h_ideal_mem_hyp_38 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [witt_subspace_eq_lem_470, abs_exists_lem_108]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : complex_analytic_eq_lem_98, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (mvpolyPolyIdealDef_4 𝔭 abs_exists_lem_108), RingHom.ker_isPrime _, witt_subspace_eq_lem_850 𝔭 abs_exists_lem_108,
    fun P hP m => witt_subspace_mem_of_mvpoly_poly_lem_50 𝔭 abs_exists_lem_108 w _ hhom
      (fun y => poly_eq_of_mvpoly_lem_28 hhom (hs y.1 y.2) (hh y.1) (h_step_hyp_14528 y.1) (hint y.1 y.2 y.2.2)) hP m,
    mvpoly_poly_mem_lem_252 𝔭 abs_exists_lem_108,
    fun y => ⟨s y.1 y.2, h y.1, h_step_hyp_14528 y.1, witt_subspace_mem_of_mvpoly_poly_lem_44 𝔭 abs_exists_lem_108 (h_step_hyp_14528 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
