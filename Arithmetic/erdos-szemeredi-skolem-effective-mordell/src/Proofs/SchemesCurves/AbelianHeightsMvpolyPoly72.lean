module
public import Proofs.WittSubspace.AbelianHeightsCoreArithmetic68
public import Proofs.PolynomialRings.AbelianHeightsIdealMvpolyPoly
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsMemPart2
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyNe
public import Proofs.WittSubspace.AbelianHeightsPrimeEq210
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearSubmodule
public import Proofs.SchemesCurves.CoreArithmeticNs3048SchemesCurvesIdeal
public import Proofs.SchemesCurves.CoreArithmeticNs3048IdealEq150
public import Proofs.SchemesCurves.CoreArithmeticNs3048SchemesCurvesEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

open MvPolynomial

private theorem mvpoly_poly_prop_lem_72 (P : PolynomialRingsNs1208 g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → combinatoricsGraphDef_64 g) (F' : κ → combinatoricsGraphDef_64 g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (F i))
    (hF' : ∀ j, F' j ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.WittSubspaceNs16 ℤ, (∀ i, (W i).IsWeightedHomogeneous P.mvpolyPolyIdealDef d) ∧
      (∀ i, aeval P.wittSubspaceDef_824 (W i) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.WittSubspaceNs16 ℤ, (∀ j, (D j).IsWeightedHomogeneous P.mvpolyPolyIdealDef d') ∧
        ∀ j, aeval P.wittSubspaceDef_824 (D j) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.mvpoly_poly_weighted_homog_exists_lem_2 (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.mvpoly_poly_weighted_homog_exists_lem_2 (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have h_prod_dvd_hyp_2 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h_prod_dvd_hyp_2 j)]

private theorem mvpoly_poly_weighted_homog_exists_lem (P : PolynomialRingsNs1208 g M) (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) (h₂ : sumDef_478 M n₂ ≠ 0)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (h_step_hyp_41162 : IsCombinatoricsGraphEqPred32 σ₀)
    (h₀ : (IsProdIffPred4 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g)) ∧
      (∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n)) ∧
      (∀ k, aeval P.wittSubspaceDef_824 (ch k) ≠ 0) ∧
      (∀ σ, IsCombinatoricsGraphEqPred32 σ → (IsProdIffPred4 M σ).1 ≠ 0 → ∃ k,
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1) ∧
      ∃ k₁ k₂, aeval P.wittSubspaceDef_824 (ch k₁) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 ∧
        aeval P.wittSubspaceDef_824 (ch k₂) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) := by
  classical
  let h_step_hyp_41908 : Option {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M //
      IsCombinatoricsGraphEqPred32 σ ∧ (IsProdIffPred4 M σ).1 ≠ 0} → (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_ne_zero_hyp_2056 : ∀ o σ, h_step_hyp_41908 o σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_step_hyp_41908, hs] at h
  have hte : ∀ σ', sumDef_478 M (h_step_hyp_41908 (some σ')) = (IsProdIffPred4 M σ'.1).1 := by
    intro σ'
    simp [h_step_hyp_41908, sumDef_478]
  have hnz : ∀ o, sumDef_478 M (h_step_hyp_41908 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M //
    IsCombinatoricsGraphEqPred32 σ ∧ (IsProdIffPred4 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvpolyPolyDef_1282 (h_step_hyp_41908 (e.symm k)), fun k => P.witt_subspace_prop_lem_420 _,
    fun k => ⟨_, h_ne_zero_hyp_2056 _, P.witt_subspace_prop_lem_818 _⟩, fun k => ?_, fun σ hσ h_le_hyp_11494 => ⟨e (some ⟨σ, hσ, h_le_hyp_11494⟩), ?_⟩,
    e (some ⟨σ₀, h_step_hyp_41162, h₀⟩), e none, ?_, ?_⟩
  · rw [P.witt_subspace_prop_lem_818]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818]
    rfl

private theorem schemes_curves_eq_of_mvpoly_poly_lem_74 {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem schemes_curves_mem_of_mvpoly_poly_lem_4 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem ideal_mem_of_mvpoly_poly_lem_62 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem ideal_eq_lem_430 {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem schemes_curves_exists_of_ideal_lem_38 {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem mvpoly_poly_eq_lem_698 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := CoreArithmeticNs3048.mvpoly_poly_prop_lem_320 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => schemes_curves_eq_of_mvpoly_poly_lem_74 _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem schemes_curves_prop_of_mvpoly_poly_lem_70 (P : PolynomialRingsNs1208 g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    {Ψ : Type} (U : Ψ → P.coreArithmeticDef_68) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : matrixDef_596 g => algebraMap P.coreArithmeticDef_68 (Localization.Away (U l))
      (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (fr l i)))) :
        MvPolynomial (matrixDef_596 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {IsPrimeAbsMemPred : MvPolynomial P.WittSubspaceNs16 ℤ} (h_le_hyp_1668 : IsPrimeAbsMemPred ∉ P.mvpolyPolyIdealDef_2)
    (ht : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))]
    (f : Frame g M) (hf : W f ∉ P.mvpolyPolyIdealDef_2) {IsSubmoduleAbsExistsPred80 : MvPolynomial P.WittSubspaceNs16 ℤ} (h_det_hyp_70 : IsSubmoduleAbsExistsPred80 ∉ P.mvpolyPolyIdealDef_2)
    (hfu : (aeval fun i : matrixDef_596 g => algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsSubmoduleAbsExistsPred80))
      (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (f i)))) :
        MvPolynomial (matrixDef_596 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsSubmoduleAbsExistsPred80)).toRingHom.Etale) :
    Nonempty (MatrixLinearNs24.SchemesCurvesNs160 ℤ
      (fun s => algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
        (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (f s)))))
      (algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (W f)))) := by
  classical
  have matrix_eq_lem_1888 : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) := inferInstance
  let ι : P.coreArithmeticDef_68 →+* WittSubspaceStruct322 g := Ideal.Quotient.lift P.mvpolyPolyIdealDef_2 (aeval P.wittSubspaceDef_824).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) = aeval P.wittSubspaceDef_824 G := fun G => rfl
  have h_inj_hyp_116 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have coeff_ne_zero_of_val_lem : ∀ G, G ∉ P.mvpolyPolyIdealDef_2 → aeval P.wittSubspaceDef_824 G ≠ 0 := fun G hG h => hG ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) := (coeff_ne_zero_of_val_lem IsPrimeAbsMemPred h_le_hyp_1668).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g)
      (algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_inj_hyp_116 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : matrixDef_596 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (WittSubspaceStruct322 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((matrixLinearDef_372 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
  have hd : ∀ a r, d a (algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) r) =
      matrixLinearDef_372 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have diff_det_eq_of_matrix_lem_6 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
        (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (f' j)))))).det =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f') := by
    intro f'
    rw [show combinatoricsGraphDef_520 M f' = cardDef_72 fun s => matrixSumMatrixDef_10 M (f' s) from rfl, ← matrix_det_eq_lem_284]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have h_mem_hyp_2074 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
        (algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
          (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl a))))) = ⊤ := by
    have h := CoreArithmeticNs3048.submodule_eq_of_mvpoly_poly_lem_6 (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred) U ht
      (fun l i => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have h_step_hyp_22676 : algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred))
      (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsSubmoduleAbsExistsPred80) ≠ 0 := fun h => coeff_ne_zero_of_val_lem IsSubmoduleAbsExistsPred80 h_det_hyp_70 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f) ≠ 0 := fun h =>
    coeff_ne_zero_of_val_lem _ hf (by rw [hW, h, mul_zero])
  refine Arithmetic2.PolynomialRingsNs260.matrix_linear_prop_of_submodule_matrix_lem_6 hinj _
    (fun f' => algebraMap P.coreArithmeticDef_68 (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 IsPrimeAbsMemPred)) (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (W f'))) d (c : WittSubspaceStruct322 g) (fun f' => ?_) h_mem_hyp_2074
    (fun ω hω => @CoreArithmeticNs3048.schemes_curves_eq_zero_of_mvpoly_poly_lem_20 ℤ _ (WittSubspaceStruct322 g) (matrixDef_596 g) _ _ _ _ _ _ _ _
      matrix_eq_lem_1888 _ _ hinj _ _ h_step_hyp_22676 (mvpoly_poly_eq_lem_698 _ _ _ hfu) d
      (by have h := diff_det_eq_of_matrix_lem_6 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, diff_det_eq_of_matrix_lem_6]

private theorem poly_eq_zero_lem_20 (hM : 0 < M) :
    Polynomial.aeval (matrixLinearDef_1310 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : matrixLinearDef_1310 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [matrixLinearDef_1310, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem PolynomialRingsNs1208.MvpolyPolyMatrixStruct28 (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) (log_height_finrank_le_lem_62 : LinIndepStruct8 g M)
    (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) (P : PolynomialRingsNs1208 g M)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (h_step_hyp_41162 : IsCombinatoricsGraphEqPred32 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ)
    (h₀ : (IsProdIffPred4 M σ₀).1 ≠ 0) (h₂ : sumDef_478 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
      (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : PolynomialRingsNs1592 g M, T.IdealMvpolyPolyStruct4 := by
  classical
  obtain ⟨c, hc, W, h_step_hyp_24238, hW, D, h_eq_hyp_6942, hD⟩ := mvpoly_poly_prop_lem_72 P (fun f : Frame g M => combinatoricsGraphDef_520 M f)
    (fun E : Fin g → CoreArithmeticNs3768 g M => matrixDetDef_70 M E) (abelianHeightsDef_282 g) (g + 2)
    (fun f => ⟨matrix_linear_mem_lem_1772 M f, witt_subspace_eq_lem_2404 M f⟩)
    (fun E => ⟨matrix_linear_mem_lem_2110 M E, matrix_linear_prop_lem_2076 M E⟩)
  obtain ⟨r, ch, h_step_hyp_61516, hch, h_step_hyp_31294, h_step_hyp_18338, k₁, k₂, hk₁, hk₂⟩ := mvpoly_poly_weighted_homog_exists_lem P n₂ hn₂ h₂ σ₀ h_step_hyp_41162 h₀
  obtain ⟨a, m, artin_galois_eq_lem_7100, eqn, Δ, ha, h_mem_hyp_2504, h_eq_hyp_5818, h_step_hyp_22058, h_mem_hyp_2074, h_step_hyp_260, h_step_hyp_3916, het⟩ :=
    P.schemes_curves_eq_lem_1968 hfin matrix_linear_mem_lem_1702 h_integral_hyp_2 hc W h_step_hyp_24238 hW D h_eq_hyp_6942 hD ch h_step_hyp_61516 hch
  obtain ⟨N₁, hN₁, h_step_hyp_13708⟩ := P.polynomial_rings_prop_of_mvpoly_poly_lem_804 h_integral_hyp_2 hc W hW D hD ch hch
  have coeff_ne_zero_of_val_lem : ∀ G, G ∉ P.mvpolyPolyIdealDef_2 ↔ aeval P.wittSubspaceDef_824 G ≠ 0 := fun G => (P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).not
  have h_inj_hyp_332 : Function.Injective (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.mvpolyPolyIdealDef_2 := (coeff_ne_zero_of_val_lem _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ h_inj_hyp_332).2 h₀)
  have h_step_hyp_22336 : ∀ f : MvPolynomial P.WittSubspaceNs16 ℤ, ch k₂ * f ∈ P.mvpolyPolyIdealDef_2 ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.mvpolyPolyIdealDef_2 ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.wittSubspaceDef_824 a' = 0 := (P.polynomial_rings_iff_of_mvpoly_poly_lem_6 a').1 ha'
    let x₁ : P.ring := ⟨aeval P.wittSubspaceDef_824 (ch k₁), P.mvpoly_poly_abs_mem_lem _⟩
    let x₂ : P.ring := ⟨aeval P.wittSubspaceDef_824 (ch k₂), P.mvpoly_poly_abs_mem_lem _⟩
    let y : P.ring := ⟨aeval P.wittSubspaceDef_824 f, P.mvpoly_poly_abs_mem_lem _⟩
    let z : P.ring := ⟨aeval P.wittSubspaceDef_824 q, P.mvpoly_poly_abs_mem_lem _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.wittSubspaceDef_824 (ch k₂) * aeval P.wittSubspaceDef_824 f = aeval P.wittSubspaceDef_824 q * aeval P.wittSubspaceDef_824 (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.mvpoly_poly_eq_lem_70 w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : WittSubspaceStruct322 g) * aeval P.wittSubspaceDef_824 (ch k₁) = aeval P.wittSubspaceDef_824 f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, h_step_hyp_60142, h_step_hyp_26934⟩ := P.log_eventually_lem_32 h_step_hyp_37434 log_height_finrank_le_lem_62
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.mvpolyPolyIdealDef_2))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, h_step_hyp_61516 k₁, h_step_hyp_61516 k₂⟩
  obtain ⟨value, h_step_hyp_864⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, Siegel τ →
      ∀ (G : MvPolynomial P.WittSubspaceNs16 ℤ) (F : combinatoricsGraphDef_64 g), aeval P.wittSubspaceDef_824 G = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F →
        ∀ x : absDef_104 g, x.1 none = 1 → matrixDef_182 x.1 = τ →
          aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : Siegel τ then (P.mvpoly_poly_ne_zero_lem_8 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.mvpoly_poly_ne_zero_lem_8 hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have h_lt_hyp_1582 : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) h_step_hyp_60142
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have h_step_hyp_29566 : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have h_dvd_hyp_152 : Nf ∣ N₀ := dvd_mul_left _ _
  have h_step_hyp_22324 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (W f))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_poly_lem_62 _ _ (schemes_curves_mem_of_mvpoly_poly_lem_4 (h_step_hyp_29566 N hN) (h_step_hyp_13708 k).1)
  have h_step_hyp_13866 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (D E))).radical := fun N hN k =>
    ideal_mem_of_mvpoly_poly_lem_62 _ _ (schemes_curves_mem_of_mvpoly_poly_lem_4 (h_step_hyp_29566 N hN) (h_step_hyp_13708 k).2)
  have h_step_hyp_7248 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → CoreArithmeticNs3768 g M) =>
        Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have h_step_hyp_9860 : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [h_step_hyp_9860, map_mul (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_step_hyp_22324 N hN k⟩, h_step_hyp_13866 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨idealDef_14, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k))) :=
    fun N hN k => CoreArithmeticNs3048.schemes_curves_prop_of_ideal_lem_82 _ _ (h_step_hyp_7248 N hN k) fun p =>
      CoreArithmeticNs3048.schemes_curves_prop_of_mvpoly_poly_lem_82 _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ∈ P.mvpolyPolyIdealDef_2 := by
    intro y
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := P.integral y
    refine ⟨q, hq, (P.polynomial_rings_iff_of_mvpoly_poly_lem_6 _).2 ?_⟩
    have hφ : (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M) :=
      MvPolynomial.ringHom_ext (fun n => schemes_curves_eq_of_mvpoly_poly_lem_74 _ _ n)
        (fun a => by simp [PolynomialRingsNs1208.wittSubspaceDef_824])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans polynomial_rings_eq_lem_1442
  refine ⟨{
      cone :=
        { θ := CoreArithmeticNs3768 g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.mvpolyPolyIdealDef_2,
          IsMatrixLinearIffPred80 := fun G hG n => P.witt_subspace_mem_of_mvpoly_poly_lem_38 hG n, integral := hint,
          k₁ := abelianHeightsDef_282 g, W := W, weighted_homog_eq_fld := h_step_hyp_24238,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((artin_galois_eq_lem_7100 α).2.1 i) : P.WittSubspaceNs16))ᶜ,
          eqn := eqn, abs_mem_lem_180 := h_mem_hyp_2504, Δ := Δ, weighted_homog_exists_fld := h_eq_hyp_5818, matrix_det_dvd_fld := h_step_hyp_22058, span := h_mem_hyp_2074 }
      val_fld_4770 := Equiv.refl _, val_fld_2292 := Equiv.refl _, value := value, c := c, artin_galois_lt_lem_414 := hc, k₁_eq := rfl,
      core_arithmetic_eq_lem_5708 := ?_, ρ := (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g).toRingHom,
      prop_fld_1078 := rfl, prop_fld_1262 := fun a => aeval_X _ _, prop_fld_1040 := hW, D := D, weighted_homog_fld_2 := h_eq_hyp_6942, prop_fld_230 := hD,
      root := X (Sum.inr P.root), weighted_homog_fld_4 := ?_, prop_fld_2170 := (aeval_X _ _).trans P.polynomial_rings_eq_lem_1064,
      r := r, ch := ch, weighted_homog_fld := h_step_hyp_61516, prop_fld_122 := ?_,
      prop_fld_1976 := fun k => (coeff_ne_zero_of_val_lem _).2 (h_step_hyp_31294 k),
      mvpoly_poly_exists_fld := fun F hF => P.mvpoly_poly_eq_of_matrix_lem_10 hF, artin_galois_mem_of_ideal_prime_lem_22 := ?_,
      mvpoly_poly_fld_14 := fun G d hG => P.witt_subspace_prop_of_mvpoly_poly_lem_148 hG,
      N₀ := N₀, val_fld_3970 := h_lt_hyp_1582, smooth := hsmooth,
      abelian_heights_eq_of_sum_lem_4 := fun N hN k => ideal_eq_lem_430 _ (h_step_hyp_22324 N hN k),
      submodule_eq_lem_356 := fun N hN k => ideal_eq_lem_430 _ (h_step_hyp_13866 N hN k), schemesCurvesDef_726 := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, val_fld_3440 := Polynomial.cyclotomic.monic _ _,
      poly_mem_fld := ?_, prime_separable_dvd_fld := fun p hp h_dvd_hyp_62 => (h_step_hyp_26934 p hp fun h => h_dvd_hyp_62 (h.trans h_dvd_hyp_152)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, prop_fld_2070 := ?_, matrix_linear_iff_of_submodule_lem_22 := ?_ },
    ⟨rfl, fun σ hσ h_le_hyp_11494 => h_step_hyp_18338 σ hσ fun h => h_le_hyp_11494 (Subtype.ext h), h_step_hyp_22336⟩⟩
  · intro τ hτ
    obtain ⟨x₀, h_step_hyp_45024, h_step_hyp_42354⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
    have core_arithmetic_eq_lem_15176 : ∀ (G : MvPolynomial P.WittSubspaceNs16 ℤ) (F : combinatoricsGraphDef_64 g),
        aeval P.wittSubspaceDef_824 G = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F →
        aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) G = Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ F :=
      fun G F h => h_step_hyp_864 τ hτ G F h x₀ h_step_hyp_42354 h_step_hyp_45024
    have matrix_eq_zero_lem_168 : ∀ f, Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (combinatoricsGraphDef_520 M f) = matrixDetMatrixDef_8 M τ f := fun f => by
      change (combinatoricsGraphDef_520 M f).1 x₀ = _
      rw [combinatorics_graph_eq_lem_4014, h_step_hyp_42354, h_step_hyp_45024, one_pow, one_mul]
    have hT : ∀ σ, Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (IsProdIffPred4 M σ).1 = prodMatrixDef_2 M τ σ := by
      intro σ
      rw [IsProdIffPred4, SubmonoidClass.coe_finsetProd, map_prod, prodMatrixDef_2]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (matrixSumMatrixDef_10 M (σ s)).1 x₀ = _
      rw [combinatorics_graph_eq_lem_210, h_step_hyp_42354, h_step_hyp_45024, one_mul]
    have h_step_hyp_8462 : ∀ f, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (W f) =
        c * matrixDetMatrixDef_8 M τ f := fun f => by
      rw [core_arithmetic_eq_lem_15176 (W f) ((c : combinatoricsGraphDef_64 g) * combinatoricsGraphDef_520 M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, matrix_eq_zero_lem_168]
    have h_step_hyp_43102 : ∀ E, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (D E) =
        c * Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (matrixDetDef_70 M E) := fun E => by
      rw [core_arithmetic_eq_lem_15176 (D E) ((c : combinatoricsGraphDef_64 g) * matrixDetDef_70 M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.mvpolyPolyIdealDef_2, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) G = 0 := fun G hG =>
      (core_arithmetic_eq_lem_15176 G 0 (by rw [map_zero]; exact (P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := h_integral_hyp_2.2 τ hτ
    let φ : IsAbsMemPred30 g M →+* ℂ :=
      (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀).toRingHom.comp (IsAbsMemPred30 g M).val.toRingHom
    have h_step_hyp_30808 : φ (IsProdIffPred4 M σ) ≠ 0 := by
      change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (IsProdIffPred4 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := schemes_curves_exists_of_ideal_lem_38 φ _ (h_integral_hyp_2.1 σ hσ).1 h_step_hyp_30808
    obtain ⟨E, hE⟩ := schemes_curves_exists_of_ideal_lem_38 φ _ (h_integral_hyp_2.1 σ hσ).2 h_step_hyp_30808
    change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (combinatoricsGraphDef_520 M f) ≠ 0 at hf
    change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (matrixDetDef_70 M E) ≠ 0 at hE
    rw [matrix_eq_zero_lem_168] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.mvpolyPolyIdealDef_2, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (W f) = c * matrixDetMatrixDef_8 M τ f
    refine ⟨hI, ?_, ⟨f, by rw [h_step_hyp_8462]; exact mul_ne_zero hc' hf⟩, h_step_hyp_8462⟩
    obtain ⟨h_eq_hyp_8642, h_le_hyp_4526⟩ := h_step_hyp_18338 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    let ψ : MvPolynomial P.WittSubspaceNs16 ℤ →+* ℂ :=
      (aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact core_arithmetic_eq_lem_7230 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (h_step_hyp_3916 h_eq_hyp_8642 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (matrixDef_668 M τ) fun y => value y τ) (C a * (ch h_eq_hyp_8642 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, core_arithmetic_eq_lem_15176 _ _ h_le_hyp_4526, hT, h_step_hyp_43102, h_step_hyp_8462] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.prop_fld_2038]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.WittSubspaceNs16)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [sumDef_478, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.witt_subspace_mem_of_mvpoly_poly_lem_42 G
    obtain ⟨m', hm'⟩ := schemes_curves_mem_lem_352 hfin matrix_linear_mem_lem_1702 h_integral_hyp_2 hn hx hxi
    obtain ⟨F, hF, h_eq_hyp_8116⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.wittSubspaceDef_824 G * aeval P.wittSubspaceDef_824 (ch k) ^ m' = _
    rw [e, ← h_eq_hyp_8116]
    rfl
  · intro N hN k f hf
    change W f ∉ P.mvpolyPolyIdealDef_2 at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.mvpolyPolyIdealDef_2
    · have h0 : (0 : P.coreArithmeticDef_68) ∈ Submonoid.powers (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_eq_hyp_7828 : aeval P.wittSubspaceDef_824 (ch k) ≠ 0 := fun h =>
        ht ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.mvpolyPolyIdealDef_2 := by
        by_contra core_arithmetic_eq_lem_7230
        push Not at core_arithmetic_eq_lem_7230
        obtain ⟨n, hn⟩ := h_step_hyp_13866 N hN k
        have h_ideal_hyp_130 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (core_arithmetic_eq_lem_7230 E))
        rw [h_ideal_hyp_130, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.polynomial_rings_iff_of_mvpoly_poly_lem_6, map_pow] at hn
        exact ht ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_det_hyp_70 : C a * (ch k * D E * W f) ∉ P.mvpolyPolyIdealDef_2 := by
        rw [coeff_ne_zero_of_val_lem, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_eq_hyp_7828 ((coeff_ne_zero_of_val_lem _).1 hE)) ((coeff_ne_zero_of_val_lem _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (WittSubspaceStruct322 g) := charZero_of_injective_algebraMap (algebraMap ℚ (WittSubspaceStruct322 g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact schemes_curves_prop_of_mvpoly_poly_lem_70 P W hW
        (fun p : Frame g M × (Fin g → CoreArithmeticNs3768 g M) => Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (h_step_hyp_7248 N hN k) f hf h_det_hyp_70 (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.WittSubspaceNs16 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.mvpolyPolyIdealDef_2
    rw [P.polynomial_rings_iff_of_mvpoly_poly_lem_6, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.polynomial_rings_eq_lem_1064, Polynomial.aeval_algebraMap_apply, poly_eq_zero_lem_20 hM, map_zero]
  · intro p hp h_dvd_hyp_62 IsCoreArithmeticLePred110 _ _ ω hω
    obtain ⟨hprime, hnot, h_eq_hyp_4742⟩ := (h_step_hyp_26934 p hp fun h => h_dvd_hyp_62 (h.trans h_dvd_hyp_152)).2 IsCoreArithmeticLePred110 ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, h_eq_hyp_4742⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(artin_galois_eq_lem_7100 α).1, (artin_galois_eq_lem_7100 α).2.1, (artin_galois_eq_lem_7100 α).2.2, (h_step_hyp_260 α).1, (h_step_hyp_260 α).2.1,
      (dvd_mul_left _ _).trans (h_step_hyp_260 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (h_step_hyp_3916 k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem PolynomialRingsNs1208.schemes_curves_prop_lem_1394 (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) (log_height_finrank_le_lem_62 : LinIndepStruct8 g M)
    (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) (P : PolynomialRingsNs1208 g M)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (h_step_hyp_41162 : IsCombinatoricsGraphEqPred32 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ)
    (h₀ : (IsProdIffPred4 M σ₀).1 ≠ 0) (h₂ : sumDef_478 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
      (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (PolynomialRingsNs1592 g M) :=
  let ⟨T, _⟩ := P.MvpolyPolyMatrixStruct28 h_step_hyp_37434 hM h4 hfin matrix_linear_mem_lem_1702 log_height_finrank_le_lem_62 h_integral_hyp_2 σ₀ n₂ h_step_hyp_41162 hn₂ h₀ h₂ hreg
  ⟨T⟩

end Arithmetic2.AbelianHeights
