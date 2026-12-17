module
public import Proofs.Derivation.DerivationMvpolyMatrix53
public import Proofs.MvPolynomial.MvpolyPolyIdealDefs
public import Proofs.MvPolynomial.MvpolyIdealRingHomMem
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq7
public import Proofs.MvPolynomial.MvpolyPolySubmodule10
public import Proofs.Derivation.DerivationKaehlerMatrixNonempty
public import Proofs.MvPolynomial.MvpolyIdealLocalization7
public import Proofs.Kaehler.KaehlerMvpolySubmoduleEq
public import Proofs.Derivation.DerivationKaehlerMvpolyEqZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

open MvPolynomial

private theorem mvpoly_alg_hom_lt_lem (P : AuxNs3551 g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → aux_sym_765 g) (F' : κ → aux_sym_765 g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ aux_sym_7552 g M ∧ AuxNs6355 d (F i))
    (hF' : ∀ j, F' j ∈ aux_sym_7552 g M ∧ AuxNs6355 d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.AuxNs73 ℤ, (∀ i, (W i).IsWeightedHomogeneous P.aux_sym_257 d) ∧
      (∀ i, aeval P.auxDef_10981 (W i) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.AuxNs73 ℤ, (∀ j, (D j).IsWeightedHomogeneous P.aux_sym_257 d') ∧
        ∀ j, aeval P.auxDef_10981 (D j) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.mvpoly_alg_hom_lt_lem_3 (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.mvpoly_alg_hom_lt_lem_3 (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have h_step_53786 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h_step_53786 j)]

private theorem mvpoly_alg_hom_ne_zero_lem (P : AuxNs3551 g M) (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) (h₂ : sumDef_171 M n₂ ≠ 0)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (h_step_36334 : auxDef_13019 σ₀)
    (h₀ : (prodDef_72 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.AuxNs73 ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g)) ∧
      (∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n)) ∧
      (∀ k, aeval P.auxDef_10981 (ch k) ≠ 0) ∧
      (∀ σ, auxDef_13019 σ → (prodDef_72 M σ).1 ≠ 0 → ∃ k,
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1) ∧
      ∃ k₁ k₂, aeval P.auxDef_10981 (ch k₁) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 ∧
        aeval P.auxDef_10981 (ch k₂) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) := by
  classical
  let h_step_36981 : Option {σ : aux_sym_10374 g 2 → aux_sym_10374 g M //
      auxDef_13019 σ ∧ (prodDef_72 M σ).1 ≠ 0} → (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_step_55492 : ∀ o σ, h_step_36981 o σ ≠ 0 → auxDef_13019 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_step_36981, hs] at h
  have hte : ∀ σ', sumDef_171 M (h_step_36981 (some σ')) = (prodDef_72 M σ'.1).1 := by
    intro σ'
    simp [h_step_36981, sumDef_171]
  have hnz : ∀ o, sumDef_171 M (h_step_36981 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : aux_sym_10374 g 2 → aux_sym_10374 g M //
    auxDef_13019 σ ∧ (prodDef_72 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvpolySumDef_42 (h_step_36981 (e.symm k)), fun k => P.aux_lem_13913 _,
    fun k => ⟨_, h_step_55492 _, P.alg_hom_aeval_eq_lem_17 _⟩, fun k => ?_, fun σ hσ h_step_41279 => ⟨e (some ⟨σ, hσ, h_step_41279⟩), ?_⟩,
    e (some ⟨σ₀, h_step_36334, h₀⟩), e none, ?_, ?_⟩
  · rw [P.alg_hom_aeval_eq_lem_17]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17]
    rfl

private theorem eq_of_mvpoly_ring_hom_lem_35 {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem mem_of_mvpoly_ideal_lem_5 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem ideal_mem_of_mvpoly_lem_10 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem ideal_localization_eq_lem {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem ne_zero_of_ideal_ring_hom_lem {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem mvpoly_localization_lem_5 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := AuxNs5190.mvpoly_localization_of_ideal_lem_2 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => eq_of_mvpoly_ring_hom_lem_35 _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem ideal_localization_nonempty_of_mvpoly_lem (P : AuxNs3551 g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    {Ψ : Type} (U : Ψ → P.aux_decl_310) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310 (Localization.Away (U l))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (fr l i)))) :
        MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {aux_sym_5986 : MvPolynomial P.AuxNs73 ℤ} (h_step_6257 : aux_sym_5986 ∉ P.aux_decl_323)
    (ht : Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))]
    (f : Frame g M) (hf : W f ∉ P.aux_decl_323) {aux_sym_9965 : MvPolynomial P.AuxNs73 ℤ} (h_step_38913 : aux_sym_9965 ∉ P.aux_decl_323)
    (hfu : (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f i)))) :
        MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965)).toRingHom.Etale) :
    Nonempty (AuxNs60.AuxNs1260 ℤ
      (fun s => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f s)))))
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 (W f)))) := by
  classical
  have aux_sym_6822 : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) := inferInstance
  let ι : P.aux_decl_310 →+* aux_sym_10545 g := Ideal.Quotient.lift P.aux_decl_323 (aeval P.auxDef_10981).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.aux_decl_323 G) = aeval P.auxDef_10981 G := fun G => rfl
  have h_step_18950 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have aux_sym_8036 : ∀ G, G ∉ P.aux_decl_323 → aeval P.auxDef_10981 G ≠ 0 := fun G hG h => hG ((P.aeval_iff_of_mvpoly_lem_2 G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) := (aux_sym_8036 aux_sym_5986 h_step_6257).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g)
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_step_18950 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : optionDef_95 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (aux_sym_10545 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((aux_sym_2545 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
  have hd : ∀ a r, d a (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) r) =
      aux_sym_2545 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have aux_sym_6395 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f' j)))))).det =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f') := by
    intro f'
    rw [show auxDef_10476 M f' = cardDef_99 fun s => aux_sym_3115 M (f' s) from rfl, ← matrix_det_lem_38]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have h_step_26873 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
        (algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
          (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl a))))) = ⊤ := by
    have h := AuxNs5190.kaehler_submodule_eq_of_mvpoly_lem (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986) U ht
      (fun l i => Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have h_step_20053 : algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986))
      (Ideal.Quotient.mk P.aux_decl_323 aux_sym_9965) ≠ 0 := fun h => aux_sym_8036 aux_sym_9965 h_step_38913 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f) ≠ 0 := fun h =>
    aux_sym_8036 _ hf (by rw [hW, h, mul_zero])
  refine aux_sym_5167.AuxStruct51.nonempty_of_derivation_kaehler_lem hinj _
    (fun f' => algebraMap P.aux_decl_310 (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 aux_sym_5986)) (Ideal.Quotient.mk P.aux_decl_323 (W f'))) d (c : aux_sym_10545 g) (fun f' => ?_) h_step_26873
    (fun ω hω => @AuxNs5190.eq_zero_of_derivation_mvpoly_lem_5 ℤ _ (aux_sym_10545 g) (optionDef_95 g) _ _ _ _ _ _ _ _
      aux_sym_6822 _ _ hinj _ _ h_step_20053 (mvpoly_localization_lem_5 _ _ _ hfu) d
      (by have h := aux_sym_6395 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, aux_sym_6395]

private theorem poly_aeval_eq_zero_lem_6 (hM : 0 < M) :
    Polynomial.aeval (auxDef_11426 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : auxDef_11426 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [auxDef_11426, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem AuxNs3551.aux_exists_lem_179 (h_step_33053 : AuxNs109.idealAlgHomDef_5) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M) (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M)
    (h_step_3470 : matrixIdealComplexDef g M) (P : AuxNs3551 g M)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (h_step_36334 : auxDef_13019 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ)
    (h₀ : (prodDef_72 M σ₀).1 ≠ 0) (h₂ : sumDef_171 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
      (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : AuxNs4691 g M, T.MvpolyPolyIdealStruct := by
  classical
  obtain ⟨c, hc, W, h_step_21476, hW, D, h_step_39816, hD⟩ := mvpoly_alg_hom_lt_lem P (fun f : Frame g M => auxDef_10476 M f)
    (fun E : Fin g → aux_sym_10374 g M => matrixDetDef_33 M E) (auxDef_4242 g) (g + 2)
    (fun f => ⟨aux_mem_lem_1733 M f, aux_lem_22358 M f⟩)
    (fun E => ⟨aux_mem_lem_2077 M E, aux_lem_27246 M E⟩)
  obtain ⟨r, ch, h_step_54433, hch, h_step_27613, h_step_16211, k₁, k₂, hk₁, hk₂⟩ := mvpoly_alg_hom_ne_zero_lem P n₂ hn₂ h₂ σ₀ h_step_36334 h₀
  obtain ⟨a, m, aux_sym_7565, eqn, Δ, ha, h_step_32307, h_step_33472, h_step_19501, h_step_26873, h_step_206, h_step_3448, het⟩ :=
    P.aux_lem_15981 hfin aux_sym_6778 h_step_3470 hc W h_step_21476 hW D h_step_39816 hD ch h_step_54433 hch
  obtain ⟨N₁, hN₁, h_step_12096⟩ := P.ideal_lt_of_mvpoly_alg_hom_lem_3 h_step_3470 hc W hW D hD ch hch
  have aux_sym_8036 : ∀ G, G ∉ P.aux_decl_323 ↔ aeval P.auxDef_10981 G ≠ 0 := fun G => (P.aeval_iff_of_mvpoly_lem_2 G).not
  have h_step_53468 : Function.Injective (algebraMap (aux_sym_765 g) (aux_sym_10545 g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.aux_decl_323 := (aux_sym_8036 _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ h_step_53468).2 h₀)
  have h_step_19748 : ∀ f : MvPolynomial P.AuxNs73 ℤ, ch k₂ * f ∈ P.aux_decl_323 ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.aux_decl_323 ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.auxDef_10981 a' = 0 := (P.aeval_iff_of_mvpoly_lem_2 a').1 ha'
    let x₁ : P.ring := ⟨aeval P.auxDef_10981 (ch k₁), P.aeval_mem_of_mvpoly_lem _⟩
    let x₂ : P.ring := ⟨aeval P.auxDef_10981 (ch k₂), P.aeval_mem_of_mvpoly_lem _⟩
    let y : P.ring := ⟨aeval P.auxDef_10981 f, P.aeval_mem_of_mvpoly_lem _⟩
    let z : P.ring := ⟨aeval P.auxDef_10981 q, P.aeval_mem_of_mvpoly_lem _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.auxDef_10981 (ch k₂) * aeval P.auxDef_10981 f = aeval P.auxDef_10981 q * aeval P.auxDef_10981 (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.mvpoly_aeval_ne_zero_lem w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.aeval_iff_of_mvpoly_lem_2 _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : aux_sym_10545 g) * aeval P.auxDef_10981 (ch k₁) = aeval P.auxDef_10981 f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, h_step_53245, h_step_23817⟩ := P.aux_lem_28257 h_step_33053 aux_sym_8683
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.aux_decl_323))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, h_step_54433 k₁, h_step_54433 k₂⟩
  obtain ⟨value, h_step_709⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, AuxNs1421 τ →
      ∀ (G : MvPolynomial P.AuxNs73 ℤ) (F : aux_sym_765 g), aeval P.auxDef_10981 G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F →
        ∀ x : aux_sym_1936 g, x.1 none = 1 → matrixDef_67 x.1 = τ →
          aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : AuxNs1421 τ then (P.aux_lem_593 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.aux_lem_593 hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have h_step_38419 : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) h_step_53245
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have h_step_26125 : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have h_step_35410 : Nf ∣ N₀ := dvd_mul_left _ _
  have h_step_19740 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.aux_decl_323 (W f))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_lem_10 _ _ (mem_of_mvpoly_ideal_lem_5 (h_step_26125 N hN) (h_step_12096 k).1)
  have h_step_12228 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (D E))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_lem_10 _ _ (mem_of_mvpoly_ideal_lem_5 (h_step_26125 N hN) (h_step_12096 k).2)
  have h_step_6361 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → aux_sym_10374 g M) =>
        Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.aux_decl_323 (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have h_step_8670 : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [h_step_8670, map_mul (Ideal.Quotient.mk P.aux_decl_323) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.aux_decl_323 (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.aux_decl_323 (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.aux_decl_323 (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_step_19740 N hN k⟩, h_step_12228 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨aux_sym_797, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k))) :=
    fun N hN k => AuxNs5190.localization_of_ideal_lem_5 _ _ (h_step_6361 N hN k) fun p =>
      AuxNs5190.aux_sym_7436 _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ∈ P.aux_decl_323 := by
    intro y
    obtain ⟨q, hq, aux_sym_2439⟩ := P.integral y
    refine ⟨q, hq, (P.aeval_iff_of_mvpoly_lem_2 _).2 ?_⟩
    have hφ : (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) :=
      MvPolynomial.ringHom_ext (fun n => eq_of_mvpoly_ring_hom_lem_35 _ _ n)
        (fun a => by simp [AuxNs3551.auxDef_10981])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans aux_sym_2439
  refine ⟨{
      cone :=
        { θ := aux_sym_10374 g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.aux_decl_323,
          aux_sym_6678 := fun G hG n => P.mem_of_mvpoly_lem_28 hG n, integral := hint,
          k₁ := auxDef_4242 g, W := W, fld_2844 := h_step_21476,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((aux_sym_7565 α).2.1 i) : P.AuxNs73))ᶜ,
          eqn := eqn, aux_sym_4722 := h_step_32307, Δ := Δ, fld_2181 := h_step_33472, matrix_fld_6 := h_step_19501, span := h_step_26873 }
      aux_sym_7857 := Equiv.refl _, aux_sym_3847 := Equiv.refl _, value := value, c := c, aux_sym_5219 := hc, k₁_eq := rfl,
      aux_sym_2615 := ?_, ρ := (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g).toRingHom,
      ring_hom_fld_2 := rfl, alg_hom_fld_23 := fun a => aeval_X _ _, alg_hom_fld_18 := hW, D := D, fld_2192 := h_step_39816, alg_hom_fld_6 := hD,
      root := X (Sum.inr P.root), fld_2856 := ?_, alg_hom_complex_fld_2 := (aeval_X _ _).trans P.aux_sym_1871,
      r := r, ch := ch, fld_1805 := h_step_54433, fld_132 := ?_,
      fld_2481 := fun k => (aux_sym_8036 _).2 (h_step_27613 k),
      mvpoly_fld_3 := fun F hF => P.aeval_lem_21 hF, aux_sym_9397 := ?_,
      mvpoly_fld_8 := fun G d hG => P.aeval_of_mvpoly_lem_45 hG,
      N₀ := N₀, fld_1744 := h_step_38419, smooth := hsmooth,
      aux_sym_2451 := fun N hN k => ideal_localization_eq_lem _ (h_step_19740 N hN k),
      aux_sym_8416 := fun N hN k => ideal_localization_eq_lem _ (h_step_12228 N hN k), aux_sym_9004 := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, poly_fld_11 := Polynomial.cyclotomic.monic _ _,
      poly_aeval_fld := ?_, zmod_prime_fld := fun p hp h_step_13302 => (h_step_23817 p hp fun h => h_step_13302 (h.trans h_step_35410)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, fld_2583 := ?_, aux_sym_3634 := ?_ },
    ⟨rfl, fun σ hσ h_step_41279 => h_step_16211 σ hσ fun h => h_step_41279 (Subtype.ext h), h_step_19748⟩⟩
  · intro τ hτ
    obtain ⟨x₀, h_step_39754, h_step_37370⟩ := eq_of_matrix_complex_lem_290 hτ 1
    have aux_sym_6589 : ∀ (G : MvPolynomial P.AuxNs73 ℤ) (F : aux_sym_765 g),
        aeval P.auxDef_10981 G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F →
        aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ F :=
      fun G F h => h_step_709 τ hτ G F h x₀ h_step_37370 h_step_39754
    have aux_sym_5952 : ∀ f, aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (auxDef_10476 M f) = auxDef_8630 M τ f := fun f => by
      change (auxDef_10476 M f).1 x₀ = _
      rw [aux_eq_lem_10688, h_step_37370, h_step_39754, one_pow, one_mul]
    have hT : ∀ σ, aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (prodDef_72 M σ).1 = matrixComplexProdDef_3 M τ σ := by
      intro σ
      rw [prodDef_72, SubmonoidClass.coe_finsetProd, map_prod, matrixComplexProdDef_3]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (aux_sym_3115 M (σ s)).1 x₀ = _
      rw [aux_eq_lem_710, h_step_37370, h_step_39754, one_mul]
    have h_step_7449 : ∀ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (W f) =
        c * auxDef_8630 M τ f := fun f => by
      rw [aux_sym_6589 (W f) ((c : aux_sym_765 g) * auxDef_10476 M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, aux_sym_5952]
    have h_step_38058 : ∀ E, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (D E) =
        c * aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (matrixDetDef_33 M E) := fun E => by
      rw [aux_sym_6589 (D E) ((c : aux_sym_765 g) * matrixDetDef_33 M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.aux_decl_323, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = 0 := fun G hG =>
      (aux_sym_6589 G 0 (by rw [map_zero]; exact (P.aeval_iff_of_mvpoly_lem_2 G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := h_step_3470.2 τ hτ
    let φ : aux_sym_7552 g M →+* ℂ :=
      (aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀).toRingHom.comp (aux_sym_7552 g M).val.toRingHom
    have h_step_27194 : φ (prodDef_72 M σ) ≠ 0 := by
      change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (prodDef_72 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := ne_zero_of_ideal_ring_hom_lem φ _ (h_step_3470.1 σ hσ).1 h_step_27194
    obtain ⟨E, hE⟩ := ne_zero_of_ideal_ring_hom_lem φ _ (h_step_3470.1 σ hσ).2 h_step_27194
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (auxDef_10476 M f) ≠ 0 at hf
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (matrixDetDef_33 M E) ≠ 0 at hE
    rw [aux_sym_5952] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.aux_decl_323, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (W f) = c * auxDef_8630 M τ f
    refine ⟨hI, ?_, ⟨f, by rw [h_step_7449]; exact mul_ne_zero hc' hf⟩, h_step_7449⟩
    obtain ⟨h_step_49344, h_step_16452⟩ := h_step_16211 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    let ψ : MvPolynomial P.AuxNs73 ℤ →+* ℂ :=
      (aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.aux_decl_323 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact aux_sym_3246 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (h_step_3448 h_step_49344 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (matrixComplexDef_138 M τ) fun y => value y τ) (C a * (ch h_step_49344 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, aux_sym_6589 _ _ h_step_16452, hT, h_step_38058, h_step_7449] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.fld_2542]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.AuxNs73)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [sumDef_171, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.aeval_mem_of_mvpoly_lem_22 G
    obtain ⟨m', hm'⟩ := alg_hom_mem_lem_56 hfin aux_sym_6778 h_step_3470 hn hx hxi
    obtain ⟨F, hF, h_step_46593⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.auxDef_10981 G * aeval P.auxDef_10981 (ch k) ^ m' = _
    rw [e, ← h_step_46593]
    rfl
  · intro N hN k f hf
    change W f ∉ P.aux_decl_323 at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.aux_decl_323
    · have h0 : (0 : P.aux_decl_310) ∈ Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_step_45082 : aeval P.auxDef_10981 (ch k) ≠ 0 := fun h =>
        ht ((P.aeval_iff_of_mvpoly_lem_2 _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.aux_decl_323 := by
        by_contra aux_sym_3246
        push Not at aux_sym_3246
        obtain ⟨n, hn⟩ := h_step_12228 N hN k
        have h_step_49701 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.aux_decl_323 (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (aux_sym_3246 E))
        rw [h_step_49701, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.aeval_iff_of_mvpoly_lem_2, map_pow] at hn
        exact ht ((P.aeval_iff_of_mvpoly_lem_2 _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_step_38913 : C a * (ch k * D E * W f) ∉ P.aux_decl_323 := by
        rw [aux_sym_8036, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_step_45082 ((aux_sym_8036 _).1 hE)) ((aux_sym_8036 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (aux_sym_10545 g) := charZero_of_injective_algebraMap (algebraMap ℚ (aux_sym_10545 g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact ideal_localization_nonempty_of_mvpoly_lem P W hW
        (fun p : Frame g M × (Fin g → aux_sym_10374 g M) => Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (h_step_6361 N hN k) f hf h_step_38913 (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.AuxNs73 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.aux_decl_323
    rw [P.aeval_iff_of_mvpoly_lem_2, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.aux_sym_1871, Polynomial.aeval_algebraMap_apply, poly_aeval_eq_zero_lem_6 hM, map_zero]
  · intro p hp h_step_13302 aux_sym_2730 _ _ ω hω
    obtain ⟨hprime, hnot, h_step_27461⟩ := (h_step_23817 p hp fun h => h_step_13302 (h.trans h_step_35410)).2 aux_sym_2730 ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, h_step_27461⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(aux_sym_7565 α).1, (aux_sym_7565 α).2.1, (aux_sym_7565 α).2.2, (h_step_206 α).1, (h_step_206 α).2.1,
      (dvd_mul_left _ _).trans (h_step_206 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (h_step_3448 k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem AuxNs3551.nonempty_of_ideal_alg_hom_lem (h_step_33053 : AuxNs109.idealAlgHomDef_5) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M) (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M)
    (h_step_3470 : matrixIdealComplexDef g M) (P : AuxNs3551 g M)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (h_step_36334 : auxDef_13019 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ)
    (h₀ : (prodDef_72 M σ₀).1 ≠ 0) (h₂ : sumDef_171 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
      (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (AuxNs4691 g M) :=
  let ⟨T, _⟩ := P.aux_exists_lem_179 h_step_33053 hM h4 hfin aux_sym_6778 aux_sym_8683 h_step_3470 σ₀ n₂ h_step_36334 hn₂ h₀ h₂ hreg
  ⟨T⟩

end aux_sym_5167.aux_sym_6953
