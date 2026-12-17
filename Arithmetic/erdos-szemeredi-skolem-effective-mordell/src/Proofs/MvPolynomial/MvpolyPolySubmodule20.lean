module
public import Proofs.MvPolynomial.MvpolyPolySubmodule3

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open MvPolynomial

variable {τ : Type*}

private noncomputable def mvpolyPolyAlgHomDef_14 (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma poly_finsupp_lem_2 (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    mvpolyPolyAlgHomDef_14 W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [mvpolyPolyAlgHomDef_14, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma coeff_eq_of_mvpoly_lem_79 (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (mvpolyPolyAlgHomDef_14 W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [poly_finsupp_lem_2, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma poly_eq_of_mvpoly_lem_17 (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    mvpolyPolyAlgHomDef_14 W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [coeff_eq_of_mvpoly_lem_79, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma eval_eq_of_mvpoly_lem_3 (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (mvpolyPolyAlgHomDef_14 W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (mvpolyPolyAlgHomDef_14 W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [mvpolyPolyAlgHomDef_14]) (fun i => by simp [mvpolyPolyAlgHomDef_14])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev localizationRingHomAlgHomDef_2 :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma iff_of_mvpoly_lem_9 (P : MvPolynomial σ ℚ) : localizationRingHomAlgHomDef_2 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def mvpolyPolyIdealDef_9 :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (localizationRingHomAlgHomDef_2 𝔭)).comp (mvpolyPolyAlgHomDef_14 w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, coeff_eq_of_mvpoly_lem_79,
        (iff_of_mvpoly_lem_9 𝔭 _).mpr (hhom P hP m)]

private lemma ideal_eq_of_mvpoly_lem_6 (P : MvPolynomial σ ℚ) :
    mvpolyPolyIdealDef_9 w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (mvpolyPolyAlgHomDef_14 w P).map (localizationRingHomAlgHomDef_2 𝔭) :=
  rfl

private lemma aux_injective_lem_106 : Function.Injective (mvpolyPolyIdealDef_9 w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [ideal_eq_of_mvpoly_lem_6, Polynomial.eval_map, Polynomial.eval₂_at_one, eval_eq_of_mvpoly_lem_3,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((iff_of_mvpoly_lem_9 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def mvpolyPolyLocalizationDef_2 : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (mvpolyPolyIdealDef_9 w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (aux_injective_lem_106 w 𝔭 hhom))

private lemma alg_hom_eq_of_mvpoly_lem_4 (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    mvpolyPolyLocalizationDef_2 w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (mvpolyPolyIdealDef_9 w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma poly_alg_hom_of_mvpoly_lem_2 {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    mvpolyPolyLocalizationDef_2 w 𝔭 hhom (localizationRingHomAlgHomDef_2 𝔭 F) =
      algebraMap _ _ (Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, alg_hom_eq_of_mvpoly_lem_4, ideal_eq_of_mvpoly_lem_6,
    poly_eq_of_mvpoly_lem_17 w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma le_of_mvpoly_lem_42
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_step_12811 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (localizationRingHomAlgHomDef_2 𝔭 s / localizationRingHomAlgHomDef_2 𝔭 h))
    (h_step_29412 : localizationRingHomAlgHomDef_2 𝔭 s ≠ 0) : d ≤ m := by
  set G := mvpolyPolyLocalizationDef_2 w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (mvpolyPolyIdealDef_9 w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (alg_hom_eq_of_mvpoly_lem_4 w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have aux_sym_8602 : localizationRingHomAlgHomDef_2 𝔭 h ≠ 0 := fun h0 => h_step_12811 ((iff_of_mvpoly_lem_9 𝔭 h).mp h0)
  have aux_sym_6653 : Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr aux_sym_8602) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom hs,
    poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr aux_sym_6653), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact h_step_29412 this

private lemma poly_alg_hom_eq_of_mvpoly_lem_3
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_step_12811 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (localizationRingHomAlgHomDef_2 𝔭 s / localizationRingHomAlgHomDef_2 𝔭 h)) :
    mvpolyPolyLocalizationDef_2 w 𝔭 hhom (localizationRingHomAlgHomDef_2 𝔭 s / localizationRingHomAlgHomDef_2 𝔭 h) = algebraMap _ _
      (Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 s / localizationRingHomAlgHomDef_2 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases h_step_29412 : localizationRingHomAlgHomDef_2 𝔭 s = 0
  · simp [h_step_29412]
  have aux_sym_8602 : localizationRingHomAlgHomDef_2 𝔭 h ≠ 0 := fun h0 => h_step_12811 ((iff_of_mvpoly_lem_9 𝔭 h).mp h0)
  have aux_sym_6653 : Polynomial.C (localizationRingHomAlgHomDef_2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr aux_sym_8602) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom hs,
    poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr aux_sym_6653), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ aux_sym_8602, ← pow_add,
    Nat.sub_add_cancel (le_of_mvpoly_lem_42 hhom hs hh h_step_12811 hint h_step_29412)]

end Weights

private lemma eq_zero_of_mvpoly_poly_lem_3 {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (mvpolyPolyAlgHomDef_14 W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have h_step_15831 := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at h_step_15831
  have : (mvpolyPolyAlgHomDef_14 W P).map f = 0 := hι (by rw [← h_step_15831, map_zero])
  rw [← coeff_eq_of_mvpoly_lem_79, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (aux_sym_2433 : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def aux_decl_393 : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) aux_sym_2433)

private lemma ideal_alg_hom_eq_of_mvpoly_lem_5 (P : MvPolynomial σ ℚ) :
    aux_decl_393 𝔭 aux_sym_2433 (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, aux_decl_393, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [aux_decl_393, eval₂Hom_X', Sum.elim_inl]

private lemma mvpoly_localization_eq_lem_6 (a : ℚ) :
    (aux_decl_393 𝔭 aux_sym_2433 (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = localizationRingHomAlgHomDef_2 𝔭 (C a) := by
  rw [← rename_C Sum.inl, ideal_alg_hom_eq_of_mvpoly_lem_5, Subalgebra.coe_algebraMap]
  rfl

private lemma mvpoly_localization_lem_3 (i : σ) :
    (aux_decl_393 𝔭 aux_sym_2433 (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      localizationRingHomAlgHomDef_2 𝔭 (X i) := by
  rw [← rename_X Sum.inl, ideal_alg_hom_eq_of_mvpoly_lem_5, Subalgebra.coe_algebraMap]
  rfl

private lemma aux_eq_lem_2496 (y : η) : aux_decl_393 𝔭 aux_sym_2433 (X (Sum.inr y)) = aux_sym_2433 y := by
  simp only [aux_decl_393, eval₂Hom_X', Sum.elim_inr]

private lemma ring_hom_comap_eq_lem_3 :
    (RingHom.ker (aux_decl_393 𝔭 aux_sym_2433)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, ideal_alg_hom_eq_of_mvpoly_lem_5, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact iff_of_mvpoly_lem_9 𝔭 P

private lemma mvpoly_poly_mem_lem_14 (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (aux_decl_393 𝔭 aux_sym_2433) := by
  obtain ⟨p, aux_sym_6094, hpe⟩ := (aux_sym_2433 y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) aux_sym_6094
  refine ⟨q, hqm, ?_⟩
  have hcomp : (aux_decl_393 𝔭 aux_sym_2433).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (ideal_alg_hom_eq_of_mvpoly_lem_5 𝔭 aux_sym_2433)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    aux_eq_lem_2496, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma ring_hom_mem_of_mvpoly_localization_lem [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (aux_sym_2433 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = localizationRingHomAlgHomDef_2 𝔭 P / localizationRingHomAlgHomDef_2 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (aux_decl_393 𝔭 aux_sym_2433) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, aux_eq_lem_2496,
    ideal_alg_hom_eq_of_mvpoly_lem_5, ideal_alg_hom_eq_of_mvpoly_lem_5, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((iff_of_mvpoly_lem_9 𝔭 Q).mp h0))

private lemma surjective_of_mvpoly_submodule_lem {aux_sym_1281 : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (h_step_27057 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (aux_sym_1281 : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ aux_sym_1281, g ∈ (aux_decl_393 𝔭 aux_sym_2433).range) :
    Function.Surjective (aux_decl_393 𝔭 aux_sym_2433) := by
  intro x
  have hx := h_step_27057 ▸ Submodule.mem_top (x := x)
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
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, ideal_alg_hom_eq_of_mvpoly_lem_5, Algebra.smul_def]⟩

private lemma ring_hom_mem_of_mvpoly_poly_lem [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (h_step_23765 : ∀ y, mvpolyPolyLocalizationDef_2 w 𝔭 hhom (aux_sym_2433 y) = algebraMap _ _
      (Polynomial.C (aux_sym_2433 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (aux_decl_393 𝔭 aux_sym_2433)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (aux_decl_393 𝔭 aux_sym_2433) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (aux_decl_393 𝔭 aux_sym_2433)
  have hG : (mvpolyPolyLocalizationDef_2 w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (mvpolyPolyAlgHomDef_14 (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        poly_eq_of_mvpoly_lem_17 _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [mvpoly_localization_eq_lem_6,
        poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        poly_eq_of_mvpoly_lem_17 _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [mvpoly_localization_lem_3,
          poly_alg_hom_of_mvpoly_lem_2 w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [aux_eq_lem_2496, h_step_23765, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact eq_zero_of_mvpoly_poly_lem_3 _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem aux_lem_26272 : auxDef_13146 := by
  intro hfin h_step_43002 σ _ w 𝔭 h_step_13091 hhom
  obtain ⟨aux_sym_3024, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨aux_sym_1281, h_step_27057⟩ := aux_sym_3024.fg_top
  choose h d hh h_step_12811 T s hs hsum hint using fun g : aux_sym_1281 => h_step_43002 σ w 𝔭 hhom (g : _) g.1.2
  let aux_sym_2433 (y : Σ g : aux_sym_1281, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨localizationRingHomAlgHomDef_2 𝔭 (s y.1 y.2) / localizationRingHomAlgHomDef_2 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (aux_decl_393 𝔭 aux_sym_2433) := by
    refine surjective_of_mvpoly_submodule_lem 𝔭 aux_sym_2433 h_step_27057 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [aux_eq_lem_2496, aux_sym_2433]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : aux_sym_1281, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (aux_decl_393 𝔭 aux_sym_2433), RingHom.ker_isPrime _, ring_hom_comap_eq_lem_3 𝔭 aux_sym_2433,
    fun P hP m => ring_hom_mem_of_mvpoly_poly_lem 𝔭 aux_sym_2433 w _ hhom
      (fun y => poly_alg_hom_eq_of_mvpoly_lem_3 hhom (hs y.1 y.2) (hh y.1) (h_step_12811 y.1) (hint y.1 y.2 y.2.2)) hP m,
    mvpoly_poly_mem_lem_14 𝔭 aux_sym_2433,
    fun y => ⟨s y.1 y.2, h y.1, h_step_12811 y.1, ring_hom_mem_of_mvpoly_localization_lem 𝔭 aux_sym_2433 (h_step_12811 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end aux_sym_5167.aux_sym_6953.AuxNs109
