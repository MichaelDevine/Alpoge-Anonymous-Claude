module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.CoreArithmetic.LogCotangentInjInjStruct
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1982
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_30 {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem coeff_eq_of_witt_lem_94 {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : PolynomialRingsNs808 E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let IsMvpolyPolySumEqZeroPred : MvPolynomial ι E →ₐ[E] E := aeval x
  let wittWittMvpolyDef : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker IsMvpolyPolySumEqZeroPred.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (IsMvpolyPolySumEqZeroPred s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_le_hyp_8298 : ∀ s : P.primeCompl, IsUnit (wittWittMvpolyDef s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let ideal_mem_lem_64 : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_le_hyp_8298
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_le_hyp_15380 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      ideal_mem_lem_64 (IsLocalization.mk' Lp t s) = v ↔ wittWittMvpolyDef t = wittWittMvpolyDef s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have h_step_hyp_15620 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ IsMvpolyPolySumEqZeroPred t = IsMvpolyPolySumEqZeroPred s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let PolynomialRingsNs1248 : Subalgebra E Ω := ideal_mem_lem_64.range
  let rr : Lp →+* PolynomialRingsNs1248 := (ideal_mem_lem_64.rangeRestrict : Lp →+* PolynomialRingsNs1248)
  have h_eq_hyp_2206 : Function.Surjective rr := ideal_mem_lem_64.rangeRestrict_surjective
  let h_step_hyp_50702 : Lp →+* E := lx
  have det_exists_lem_30 : RingHom.ker rr ≤ RingHom.ker h_step_hyp_50702 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : ideal_mem_lem_64 (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [h_le_hyp_15380, mul_zero] at h0
    exact (h_step_hyp_15620 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let h_step_hyp_50160 : PolynomialRingsNs1248 →+* E := rr.liftOfSurjective h_eq_hyp_2206 ⟨h_step_hyp_50702, det_exists_lem_30⟩
  have h_mem_hyp_384 : ∀ z, h_step_hyp_50160 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_eq_hyp_2206 ⟨h_step_hyp_50702, det_exists_lem_30⟩ z
  have hunit : ∀ z : PolynomialRingsNs1248, h_step_hyp_50160 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := h_eq_hyp_2206 z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [h_mem_hyp_384] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((h_step_hyp_15620 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have h_eq_hyp_2418 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = wittWittMvpolyDef p := fun p => IsLocalization.lift_eq _ _
  have h_step_hyp_31504 : ∀ p, h_step_hyp_50160 (rr (algebraMap _ Lp p)) = IsMvpolyPolySumEqZeroPred p := fun p => (h_mem_hyp_384 _).trans (IsLocalization.lift_eq _ _)
  have h_le_hyp_8214 : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_30 (E := E)]; exact RingHom.mem_ker.1 h)
  let h_step_hyp_61294 : κ → PolynomialRingsNs1248 := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, h_le_hyp_8214 j⟩)
  have h_step_hyp_28538 : ∀ j, (h_step_hyp_61294 j : Ω) = w j := fun j => by
    show ideal_mem_lem_64 _ = w j
    rw [h_le_hyp_15380]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_30, polynomial_rings_eq_of_mvpoly_poly_lem_30]
    exact (hw j).symm
  have h_step_hyp_15568 : ∀ j, h_step_hyp_50160 (h_step_hyp_61294 j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [h_mem_hyp_384, h_step_hyp_15620]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_30, polynomial_rings_eq_of_mvpoly_poly_lem_30]
    field_simp
  let IsWittCoeffIffPred : ι → PolynomialRingsNs1248 := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have val_fld_4384 : ∀ i, (IsWittCoeffIffPred i : Ω) = W i := fun i => (h_eq_hyp_2418 _).trans (by simp [wittWittMvpolyDef])
  have h_step_hyp_27354 : ∀ i, h_step_hyp_50160 (IsWittCoeffIffPred i) = x i := fun i => (h_step_hyp_31504 _).trans (by simp [IsMvpolyPolySumEqZeroPred])
  let ρ : MvPolynomial κ ℤ →+* PolynomialRingsNs1248 := (aeval h_step_hyp_61294 : MvPolynomial κ ℤ →ₐ[ℤ] PolynomialRingsNs1248).toRingHom
  have hρ : (algebraMap PolynomialRingsNs1248 Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_step_hyp_28538])
  have h_step_hyp_8498 : h_step_hyp_50160.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_step_hyp_15568])
  have hint : ∀ l, IsIntegral PolynomialRingsNs1248 (η l) := by
    intro l
    have hu0 : h_step_hyp_50160 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, h_step_hyp_8498]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have coeff_ne_zero_of_val_lem : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ coeff_ne_zero_of_val_lem
    refine ⟨Polynomial.C (↑u⁻¹ : PolynomialRingsNs1248) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra PolynomialRingsNs1248 Ω := Algebra.adjoin PolynomialRingsNs1248 (Set.range η)
  have hS' : ∀ y : S', IsIntegral PolynomialRingsNs1248 (y : Ω) := fun y =>
    (mem_integralClosure_iff PolynomialRingsNs1248 Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff PolynomialRingsNs1248 Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries.LogCotangent.CoreArithmeticNs622.extend_2 (R := PolynomialRingsNs1248) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) h_step_hyp_50160 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap PolynomialRingsNs1248 S' (algebraMap E PolynomialRingsNs1248 e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E PolynomialRingsNs1248 e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_eq_hyp_2418]; simp [wittWittMvpolyDef])
    rw [this, h_step_hyp_31504]
    simp [IsMvpolyPolySumEqZeroPred]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have h_step_hyp_61688 : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap PolynomialRingsNs1248 S' (algebraMap E PolynomialRingsNs1248 e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E PolynomialRingsNs1248 Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := h_step_hyp_61688 }, fun v h => rfl⟩
  have hRS : ∀ r : PolynomialRingsNs1248, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have h_step_hyp_45492 : ∀ i, W i ∈ A := fun i => by rw [← val_fld_4384 i]; exact hRS _
  have h_step_hyp_3576 : ∀ j, w j ∈ A := fun j => by rw [← h_step_hyp_28538 j]; exact hRS _
  have h_step_hyp_22602 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have zmodDef_48 : ∀ (v : Ω) (r : PolynomialRingsNs1248), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = h_step_hyp_50160 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap PolynomialRingsNs1248 S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, h_step_hyp_3576 j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [zmodDef_48 (w j) (h_step_hyp_61294 j) (h_step_hyp_28538 j) (h_step_hyp_3576 j), h_step_hyp_15568 j]
  refine ⟨A, φ, h_step_hyp_45492, h_step_hyp_3576, h_step_hyp_22602, fun i => by rw [zmodDef_48 (W i) (IsWittCoeffIffPred i) (val_fld_4384 i) (h_step_hyp_45492 i), h_step_hyp_27354 i],
    fun j => by rw [zmodDef_48 (w j) (h_step_hyp_61294 j) (h_step_hyp_28538 j) (h_step_hyp_3576 j), h_step_hyp_15568 j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap PolynomialRingsNs1248 S').comp ρ
  have h_mvpoly_poly_hyp_94 : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, h_step_hyp_22602 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, h_step_hyp_22602 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => h_mvpoly_poly_hyp_94 p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, h_step_hyp_22602 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun h_step_hyp_8498 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def polynomialRingsDef_962 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem polynomial_rings_eq_lem_2340 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : polynomialRingsDef_962 d m (Sum.inl j) = m j :=
  rfl

private theorem artin_galois_eq_lem_248 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    polynomialRingsDef_962 d m (Sum.inr j) = d - m j :=
  rfl

private theorem polynomial_rings_prop_lem_416 {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (polynomialRingsDef_962 (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [polynomial_rings_eq_lem_2340] using congrArg (fun s => s (Sum.inl j)) h

private def IsMvpolyPolySuppLePred16 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (polynomialRingsDef_962 d m) (f.coeff m)

private theorem coeff_eq_of_mvpoly_poly_lem_116 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (IsMvpolyPolySuppLePred16 d f).coeff (polynomialRingsDef_962 d m) = f.coeff m := by
  classical
  simp only [IsMvpolyPolySuppLePred16, coeff_sum, coeff_monomial, (polynomial_rings_prop_lem_416 d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem supp_exists_of_mvpoly_poly_lem_16 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (IsMvpolyPolySuppLePred16 d f).support, ∃ m ∈ f.support, polynomialRingsDef_962 d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem supp_coeff_le_of_mvpoly_poly_lem_90 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (IsMvpolyPolySuppLePred16 d f).support, ((IsMvpolyPolySuppLePred16 d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (IsMvpolyPolySuppLePred16 d f).support, ((IsMvpolyPolySuppLePred16 d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (polynomialRingsDef_962 d), ((IsMvpolyPolySuppLePred16 d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := supp_exists_of_mvpoly_poly_lem_16 d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => polynomial_rings_prop_lem_416 d h]
        simp only [coeff_eq_of_mvpoly_poly_lem_116]

private theorem polynomial_rings_le_of_mvpoly_poly_lem_96 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem card_tot_deg_le_of_mvpoly_poly_lem_14 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (IsMvpolyPolySuppLePred16 d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, polynomial_rings_eq_lem_2340, artin_galois_eq_lem_248]
  refine Nat.add_le_add (polynomial_rings_le_of_mvpoly_poly_lem_96 hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_304 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (IsMvpolyPolySuppLePred16 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [IsMvpolyPolySuppLePred16, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_le_hyp_3750 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (polynomial_rings_le_of_mvpoly_poly_lem_96 hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [polynomial_rings_eq_lem_2340, artin_galois_eq_lem_248, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_le_hyp_3750 j)]
  rw [this]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_796 {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (h_eq_hyp_1274 : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, Bounded2 g' (a j) ∧ Bounded2 g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : Bounded2 g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have deriv_coeff_nat_deg_le_lem_6 : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have h_card_le_hyp_130 : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ h_card_le_hyp_130
    rw [deriv_coeff_nat_deg_le_lem_6]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have h_le_hyp_15442 : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_card_le_hyp_130))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    h_eq_hyp_1274 (b j) ((combinatorics_graph_eq_lem_6106 ι ι g' M (b j) (b j)).1 h_le_hyp_15442 (hab j).2) (hb j)
  have hF : Bounded2 (g'' + c * g'') (IsMvpolyPolySuppLePred16 g'' f) :=
    ⟨card_tot_deg_le_of_mvpoly_poly_lem_14 hf.1, (supp_coeff_le_of_mvpoly_poly_lem_90 g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, Bounded2 g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (combinatorics_graph_eq_lem_6106 (κ ⊕ κ) ι (g'' + c * g'') g' (IsMvpolyPolySuppLePred16 g'' f) (IsMvpolyPolySuppLePred16 g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (IsMvpolyPolySuppLePred16 g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have h_log_height_hyp_58 : aeval W (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 g'' f)) ≠ 0 := by
    rw [hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_304 hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := h_eq_hyp_1274 _ ((combinatorics_graph_eq_lem_6106 ι ι _ M (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 g'' f)) (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 g'' f))).1 key hH) h_log_height_hyp_58
  rw [hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_304 hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end Corollaries.LogCotangent.PolynomialRingsNs1982
