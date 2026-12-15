import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open Polynomial
open Arithmetic2.V.MatrixLinearNs768 (MatrixLinearNs82)

private theorem deriv_mem_of_separable_lem_2 {A E L : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field E] [Field L] [Algebra A E] [IsFractionRing A E] [Algebra E L]
    [Algebra A L] [IsScalarTower A E L] [FiniteDimensional E L] [Algebra.IsSeparable E L] {x : L}
    (hx : Algebra.adjoin E {x} = ⊤) (hAx : IsIntegral A x) {y : L} (hy : IsIntegral A y) :
    aeval x (derivative (minpoly A x)) * y ∈ Algebra.adjoin A {x} := by
  have artin_galois_exists_of_submodule_matrix_lem : aeval x (derivative (minpoly E x)) = aeval x (derivative (minpoly A x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' E hAx, derivative_map, aeval_map_algebraMap]
  rw [← artin_galois_exists_of_submodule_matrix_lem]
  have key := traceForm_dualSubmodule_adjoin A E hx hAx
  have hmem : y ∈ (Algebra.traceForm E L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Submodule.mem_one]
    have hai : IsIntegral A a := adjoin_le_integralClosure hAx ha
    have := Algebra.isIntegral_trace (R := A) (L := E) (hy.mul hai)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact ⟨r, by simpa [Algebra.traceForm_apply] using hr⟩
  rw [key] at hmem
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hu : aeval x (derivative (minpoly E x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval E x)
  simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu] using ha

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem polynomial_rings_mem_lem_116 {K : Type} [Field K] [CharZero K] {s : ℕ}
    {T : Fin s → K} (hT : AlgebraicIndependent ℚ T) {y : K}
    (hy : y ∈ IntermediateField.adjoin ℚ (Set.range T))
    (hint : IsIntegral (Algebra.adjoin ℚ (Set.range T)) y) :
    y ∈ Algebra.adjoin ℚ (Set.range T) := by
  classical
  let R := Algebra.adjoin ℚ (Set.range T)
  have h_step_hyp_40936 : UniqueFactorizationMonoid R :=
    hT.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsIntegrallyClosed R := inferInstance
  let E₀ := IntermediateField.adjoin ℚ (Set.range T)
  let f : E₀ →ₐ[R] K := IsScalarTower.toAlgHom R E₀ K
  have hint' : IsIntegral R (⟨y, hy⟩ : E₀) :=
    (isIntegral_algHom_iff f (FaithfulSMul.algebraMap_injective E₀ K)).mp hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have : (r : K) = y := congrArg Subtype.val hr
  exact this ▸ r.2

private theorem polynomial_rings_mem_of_deriv_lem {K F : Type} [Field K] [CharZero K] [Field F]
    (z : CoreArithmeticNs62 K F) (hz : MatrixLinearNs82 z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E : IntermediateField ℚ K) (hRE : R ≤ E.toSubalgebra)
    (hE : ∀ y ∈ E, IsIntegral R y → y ∈ z.A) {x : K} (hx : x ∈ z.A) {M : R[X]} (hM : M.Monic)
    (h_step_hyp_480 : aeval x M = 0) (hM' : z.val (aeval x (derivative M)) ≠ 0) :
    ∀ y ∈ (IntermediateField.adjoin E {x}).restrictScalars ℚ, IsIntegral R y → y ∈ z.A := by
  intro y hy h_step_hyp_7018
  let : Algebra R E := RingHom.toAlgebra
    { toFun := fun r ↦ ⟨(r : K), hRE r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower R E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R E := ⟨fun e ↦ (isAlgebraic_algHom_iff
    (IsScalarTower.toAlgHom R E K) (algebraMap E K).injective).mp
      (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set A := integralClosure R E
  have : IsFractionRing A E := integralClosure.isFractionRing_of_algebraic fun r hr ↦ by
    apply Subtype.ext
    have : ((algebraMap R E r : E) : K) = 0 := by rw [hr]; rfl
    exact this
  have : IsIntegrallyClosed A := (isIntegrallyClosed_iff E).mpr fun {w} hw ↦
    ⟨⟨w, isIntegral_trans w hw⟩, rfl⟩
  have hxR : IsIntegral R x := ⟨M, hM, h_step_hyp_480⟩
  have hxE : IsIntegral E x := hxR.tower_top
  set L := IntermediateField.adjoin E {x}
  have : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hxE
  have : Algebra.IsSeparable E L := Algebra.IsSeparable.of_integral E L
  set g := IntermediateField.AdjoinSimple.gen E x
  have hgen : Algebra.adjoin E {g} = ⊤ :=
    (IntermediateField.adjoin.powerBasis hxE).adjoin_gen_eq_top
  have hcoe : ((RingHom.comp (algebraMap L K) (algebraMap A L)).comp (algebraMap R A)) =
      algebraMap R K := by ext; rfl
  have h_eq_hyp_6600 : (RingHom.comp (algebraMap L K) (algebraMap A L)) =
      (algebraMap E K).comp (algebraMap A E) := by ext; rfl
  have hint : ∀ w : L, ∀ q : R[X], q.Monic → aeval (w : K) q = 0 → IsIntegral A w := by
    intro w q hq hqw
    refine ⟨q.map (algebraMap R A), hq.map _, ?_⟩
    apply (algebraMap L K).injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    simpa [aeval_def] using hqw
  have hyL : y ∈ L := hy
  have h_step_hyp_52054 : IsIntegral A g := hint g M hM h_step_hyp_480
  obtain ⟨q, hq, h_step_hyp_36240⟩ := h_step_hyp_7018
  have h_step_hyp_49166 : IsIntegral A (⟨y, hyL⟩ : L) := hint _ q hq h_step_hyp_36240
  have key := deriv_mem_of_separable_lem_2 hgen h_step_hyp_52054 h_step_hyp_49166
  have hadj : ∀ w ∈ Algebra.adjoin A {g}, (w : K) ∈ z.A := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.mp hw]
      exact hx
    | algebraMap a =>
      have ha : IsIntegral R ((a : E) : K) :=
        a.2.map (IsScalarTower.toAlgHom R E K)
      exact hE _ (a : E).2 ha
    | add w₁ w₂ _ _ h₁ h₂ => exact z.A.add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact z.A.mul_mem h₁ h₂
  set u := aeval g (derivative (minpoly A g))
  have hu : (u : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have h_mem_hyp_444 : aeval g (M.map (algebraMap R A)) = 0 := by
    apply (algebraMap L K).injective
    rw [map_zero, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    exact h_step_hyp_480
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun w : L ↦ (w : K)) hab))
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd h_step_hyp_52054 h_mem_hyp_444
  have diff_deriv_eq_lem_12 : aeval g (derivative (M.map (algebraMap R A))) = u * aeval g h := by
    have h1 : eval₂ (algebraMap A L) g (minpoly A g) = 0 := minpoly.aeval A g
    rw [hh, derivative_mul, aeval_def, eval₂_add, eval₂_mul, eval₂_mul, h1, zero_mul, add_zero]
    rfl
  have h_deriv_eq_hyp_4 : ((aeval g (derivative (M.map (algebraMap R A))) : L) : K) =
      aeval x (derivative M) := by
    rw [derivative_map, aeval_def]
    change algebraMap L K (eval₂ _ g _) = _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    rfl
  have hh' : ((aeval g h : L) : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have zmodDef_48 : z.val (u : K) ≠ 0 := by
    intro h0
    apply hM'
    rw [← h_deriv_eq_hyp_4, diff_deriv_eq_lem_12, IntermediateField.coe_mul, artin_galois_mem_lem_24 z hu hh', h0, zero_mul]
  have hyA : ((u * ⟨y, hyL⟩ : L) : K) ∈ z.A := hadj _ key
  rw [IntermediateField.coe_mul] at hyA
  have hu0 : (u : K) ≠ 0 := by
    intro h0
    rw [h0, artin_galois_eq_zero_lem_6] at zmodDef_48
    exact zmodDef_48 rfl
  have := z.A.mul_mem (hz _ hu zmodDef_48) hyA
  rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this

private theorem polynomial_rings_prop_of_deriv_nat_deg_lem_2 {R K : Type*} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] {p : R[X]} (hp : 1 ≤ p.natDegree) (t : K) :
    aeval (algebraMap R K p.leadingCoeff * t) p.integralNormalization =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t p ∧
      algebraMap R K p.leadingCoeff *
          aeval (algebraMap R K p.leadingCoeff * t) (derivative p.integralNormalization) =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t (derivative p) := by
  set c := algebraMap R K p.leadingCoeff
  have key : ∀ y : K,
      aeval (c * y) p.integralNormalization = c ^ (p.natDegree - 1) * aeval y p := by
    intro y
    rw [aeval_def, aeval_def]
    exact integralNormalization_eval₂_leadingCoeff_mul hp (algebraMap R K) y
  refine ⟨key t, ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : (p.integralNormalization.map (algebraMap R K)).comp (C c * X) =
      C (c ^ (p.natDegree - 1)) * p.map (algebraMap R K) := by
    apply Polynomial.funext
    intro y
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_map]
    rw [← aeval_def, ← aeval_def]
    exact key y
  have hd := congrArg (fun q ↦ eval t (derivative q)) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_mul, eval_C, eval_comp, eval_X, derivative_map, eval_map] at hd
  rw [aeval_def, aeval_def]
  exact hd

private def mvpolyPolyProdDef {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) : (Algebra.adjoin ℚ (Set.range T))[X] :=
  (MvPolynomial.optionEquivLeft ℤ (Fin s) P).map
    (MvPolynomial.aeval fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom

private theorem mvpoly_poly_eq_lem_612 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) (g : K) :
    aeval g (mvpolyPolyProdDef T P) = MvPolynomial.aeval (fun o : Option (Fin s) ↦ o.elim g T) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [mvpolyPolyProdDef]
  | add p q hp hq =>
    simp only [mvpolyPolyProdDef, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [mvpolyPolyProdDef, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    cases o with
    | none => simp
    | some i => simp

private theorem mvpoly_poly_deriv_eq_lem_216 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) :
    derivative (mvpolyPolyProdDef T P) = mvpolyPolyProdDef T (MvPolynomial.pderiv none P) := by
  simp only [mvpolyPolyProdDef, Polynomial.derivative_map]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
    cases o with
    | none => simp; ring
    | some i => simp; ring

private theorem mvpoly_poly_nat_deg_eq_lem_34 {K : Type} [Field K] [CharZero K] {s : ℕ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (P : MvPolynomial (Option (Fin s)) ℤ) :
    (mvpolyPolyProdDef T P).natDegree = (MvPolynomial.optionEquivLeft ℤ (Fin s) P).natDegree ∧
      ((mvpolyPolyProdDef T P).leadingCoeff : K) =
        MvPolynomial.aeval T (MvPolynomial.optionEquivLeft ℤ (Fin s) P).leadingCoeff := by
  set ψ := (MvPolynomial.aeval (R := ℤ) fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom with hψ
  have hcoe : ∀ q : MvPolynomial (Fin s) ℤ, ((ψ q : Algebra.adjoin ℚ (Set.range T)) : K) =
      MvPolynomial.aeval T q := by
    intro q
    rw [hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.comp_aeval_apply _ ((Algebra.adjoin ℚ (Set.range T)).val.restrictScalars ℤ) q
  have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ T := hT.restrictScalars (Int.cast_injective (α := ℚ))
  have hinj : Function.Injective ψ := by
    intro p q hpq
    apply IsConvexMeasureExistsPred82
    rw [← hcoe, ← hcoe, hpq]
  refine ⟨Polynomial.natDegree_map_eq_of_injective hinj _, ?_⟩
  simp only [mvpolyPolyProdDef]
  rw [← hψ, Polynomial.leadingCoeff_map_of_injective hinj, hcoe]

private theorem mvpoly_poly_coeff_prop_lem_10 {X b : ℕ} {σ : Type} {P : MvPolynomial (Option σ) ℤ}
    (hP : WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P) (k : ℕ) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b ((MvPolynomial.optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_coeff_optionEquivLeft_le (R := ℤ) (S₁ := σ) P k).trans hP.1,
    le_trans ?_ hP.2⟩
  unfold WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48
  set Q := (MvPolynomial.optionEquivLeft ℤ σ P).coeff k with hQ
  have hinj : Set.InjOn (fun d : σ →₀ ℕ ↦ d.optionElim k) ↑Q.support := by
    intro d₁ _ d₂ _ h
    ext i
    simpa using congrArg (fun e ↦ e (some i)) h
  calc ∑ d ∈ Q.support, (Q.coeff d).natAbs
      = ∑ d ∈ Q.support, (P.coeff (d.optionElim k)).natAbs := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hQ, MvPolynomial.optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ Q.support.image (fun d ↦ d.optionElim k), (P.coeff e).natAbs :=
        (Finset.sum_image (f := fun e ↦ (P.coeff e).natAbs) hinj).symm
    _ ≤ ∑ e ∈ P.support, (P.coeff e).natAbs := by
        refine Finset.sum_le_sum_of_subset ?_
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        exact (MvPolynomial.mem_support_coeff_optionEquivLeft (R := ℤ)).mp hd

private theorem polynomial_rings_mem_lem_558 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) :
    ∀ r ∈ Algebra.adjoin ℚ (Set.range 𝒢.T), r ∈ 𝒢.z.A := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact 𝒢.mem i
  | algebraMap q =>
    have hnum : ((q.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
    have hden : ((q.den : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem _ _
    have core_arithmetic_eq_lem_15176 : 𝒢.z.val ((q.den : ℕ) : 𝒢.K) ≠ 0 := by
      rw [sum_mem_lem]
      exact_mod_cast q.den_nz
    have hinv := 𝒢.isLocal _ hden core_arithmetic_eq_lem_15176
    rw [show algebraMap ℚ 𝒢.K q = ((q.num : ℤ) : 𝒢.K) * ((q.den : ℕ) : 𝒢.K)⁻¹ by
      rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]]
    exact Subring.mul_mem _ hnum hinv
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {g : 𝒢.K}
    (hg : g ∈ 𝒢.z.A) (p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X]) : aeval g p ∈ 𝒢.z.A := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (polynomial_rings_mem_lem_558 𝒢 _ (p.coeff i).2) (Subring.pow_mem _ hg _)

private theorem mvpoly_poly_deriv_ne_zero_lem_2 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (h_step_hyp_4060 : MvpolyPolySumStruct8)
    (h_step_hyp_33998 : WittSubspaceStruct6) {a X L : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 3) {g : 𝒢.K} (hg : 𝒢.MatrixLinearNs2330 X L g) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 1 ≤ p.natDegree ∧
      𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧ aeval g p = 0 ∧
        𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have h_eq_hyp_9320 := h_step_hyp_4060 F 𝒢 a X L
  have hT : ∀ b, 𝒢.MatrixLinearNs2330 X L (𝒢.T b) := ((h_eq_hyp_9320.2.1 hX).2)
  have hd : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (𝒢.T b) = 0) → d g = 0 := by
    intro d h_step_hyp_60940
    rw [h_eq_hyp_9320.2.2.1 d]
    simp [h_step_hyp_60940]
  obtain ⟨P, hPs, hP0, hP'⟩ := (h_step_hyp_33998 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a X L g (𝒢.matrix_linear_prop_lem_1478 (by norm_num) hr)
    𝒢.basis.1 hT hg hd
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim g 𝒢.T ∈ 𝒢.z.A := by
    intro o
    cases o with
    | none => exact hg.1
    | some i => exact 𝒢.mem i
  set p := mvpolyPolyProdDef 𝒢.T P with hp
  have diff_deriv_eq_lem_12 : 𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
    rw [hp, mvpoly_poly_deriv_eq_lem_216, mvpoly_poly_eq_lem_612, (mvpoly_poly_mem_lem_304 𝒢.z _ hmem _).2]
    exact hP'
  have IsPolyCoeffNatDegLePred6 : 1 ≤ p.natDegree := by
    by_contra h
    have h0 : derivative p = 0 := derivative_of_natDegree_zero (by omega)
    rw [h0, map_zero, artin_galois_eq_zero_lem_6] at diff_deriv_eq_lem_12
    exact diff_deriv_eq_lem_12 rfl
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    have : p = 0 := by rw [hp, mvpolyPolyProdDef, h, Polynomial.map_zero]
    rw [this, natDegree_zero] at IsPolyCoeffNatDegLePred6
    omega
  refine ⟨p, IsPolyCoeffNatDegLePred6, ?_, by rw [hp, mvpoly_poly_eq_lem_612]; exact hP0, diff_deriv_eq_lem_12⟩
  rw [(mvpoly_poly_nat_deg_eq_lem_34 𝒢.basis.1 P).2, (mvpoly_poly_mem_lem_304 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact core_arithmetic_le_lem_6308 (by omega) le_rfl (polynomial_rings_le_lem_1326 (by
      have := abelian_heights_le_lem_308 a (show 2 ≤ 3 by norm_num); omega))
    (mvpoly_poly_coeff_prop_lem_10 hPs _)

private theorem polynomial_rings_ne_zero_lem_2 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
    (hr : 𝒢.SchemesCurvesNs180 a X L 3) {f : 𝒢.K} (hf : Sized2 X L 𝒢.T f) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧
      aeval f p = 0 := by
  obtain ⟨P, hP, hPs, hP0⟩ := hf
  have hX : 2 ≤ X := hr.2.2.1
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s)).injective (h.trans (map_zero _).symm))
  refine ⟨mvpolyPolyProdDef 𝒢.T P, ?_, by rw [mvpoly_poly_eq_lem_612]; exact hP0⟩
  rw [(mvpoly_poly_nat_deg_eq_lem_34 𝒢.basis.1 P).2, (mvpoly_poly_mem_lem_304 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact core_arithmetic_le_lem_6308 (by omega) le_rfl (polynomial_rings_le_lem_1326 (by omega)) (mvpoly_poly_coeff_prop_lem_10 hPs _)

private theorem polynomial_rings_le_lem_1658 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K}
    {E : IntermediateField ℚ K} (hRE : R ≤ E.toSubalgebra) {c : R} (hc : (c : K) ≠ 0) (w : K)
    {S : Set K} (hS : S ⊆ E) :
    IntermediateField.adjoin ℚ (S ∪ {w}) ≤
      (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ := by
  rw [IntermediateField.adjoin_le_iff]
  have hsub : ∀ v ∈ E, v ∈ (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ :=
    fun v core_arithmetic_eq_lem_15176 ↦ (IntermediateField.adjoin E {(c : K) * w}).algebraMap_mem ⟨v, core_arithmetic_eq_lem_15176⟩
  rintro v (core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176)
  · exact hsub v (hS core_arithmetic_eq_lem_15176)
  · rw [Set.mem_singleton_iff] at core_arithmetic_eq_lem_15176
    subst core_arithmetic_eq_lem_15176
    have abs_eq_lem_1044 := hsub _ (hRE c.2)
    have hxm : (c : K) * v ∈ (IntermediateField.adjoin E {(c : K) * v}).restrictScalars ℚ :=
      (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.mem_adjoin_simple_self _ _)
    have heq : v = ((c : K) * v) / (c : K) := by field_simp
    have log_height_le_lem_26 := div_mem hxm abs_eq_lem_1044
    rw [← heq] at log_height_le_lem_26
    exact log_height_le_lem_26

private theorem polynomial_rings_prop_lem_350 {K F ι : Type} [Field K] [CharZero K] [Field F]
    [Finite ι] (z : CoreArithmeticNs62 K F) (hz : MatrixLinearNs82 z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E₀ : IntermediateField ℚ K) (hRE : R ≤ E₀.toSubalgebra)
    (h₀ : ∀ y ∈ E₀, IsIntegral R y → y ∈ z.A) (t : ι → K)
    (htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤) (c : ι → R) (hc : ∀ l, (c l : K) ≠ 0)
    (hx : ∀ l, (c l : K) * t l ∈ z.A) (M : ι → R[X]) (hM : ∀ l, (M l).Monic)
    (h_step_hyp_480 : ∀ l, aeval ((c l : K) * t l) (M l) = 0)
    (hM' : ∀ l, z.val (aeval ((c l : K) * t l) (derivative (M l))) ≠ 0) :
    ∀ y : K, IsIntegral R y → y ∈ z.A := by
  classical
  have := Fintype.ofFinite ι
  have h_step_hyp_40588 : ∀ S : Set K, E₀ ≤ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ S) :=
    fun S y hy ↦ IntermediateField.subset_adjoin ℚ _ (Or.inl hy)
  have key : ∀ S : Finset ι, ∀ y ∈ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S),
      IsIntegral R y → y ∈ z.A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy hint
      refine h₀ y ?_ hint
      have hle : IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (∅ : Finset ι)) ≤ E₀ := by
        rw [IntermediateField.adjoin_le_iff]
        simp
      exact hle hy
    | insert l S hl ih =>
      intro y hy hint
      have hRS : R ≤ (IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S)).toSubalgebra :=
        hRE.trans (h_step_hyp_40588 _)
      refine polynomial_rings_mem_of_deriv_lem z hz R _ hRS ih (hx l) (hM l) (h_step_hyp_480 l) (hM' l) y ?_ hint
      have h_closed_hyp_32 : (E₀ : Set K) ∪ t '' ↑(insert l S) = ((E₀ : Set K) ∪ t '' S) ∪ {t l} := by
        rw [Finset.coe_insert, Set.image_insert_eq]
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [h_closed_hyp_32] at hy
      exact polynomial_rings_le_lem_1658 hRS (hc l) (t l)
        (IntermediateField.subset_adjoin ℚ _) hy
  intro y hint
  refine key Finset.univ y ?_ hint
  have hle : IntermediateField.adjoin ℚ (Set.range t) ≤
      IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (Finset.univ : Finset ι)) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, by simp, rfl⟩)
  rw [htop] at hle
  exact hle trivial

theorem polynomial_rings_eq_lem_5986 : IsArtinGaloisEqPred1944 := by
  intro h_step_hyp_4060 h_step_hyp_33998 F ι _ _ _ 𝒢 a X L t hr ht htop f hf
  refine ⟨?_, hf⟩
  set R := Algebra.adjoin ℚ (Set.range 𝒢.T) with h_eq_hyp_7114
  have : Algebra.IsAlgebraic R 𝒢.K := 𝒢.basis.isAlgebraic
  have h_step_hyp_8582 : 𝒢.z.val (0 : 𝒢.K) = 0 := artin_galois_eq_zero_lem_6 𝒢.z
  have h_step_hyp_3028 : ∀ (y : 𝒢.K) (hy : y ∈ 𝒢.z.A) (n : ℕ), 𝒢.z.val (y ^ n) = 𝒢.z.val y ^ n := by
    intro y hy n
    have h1 := matrix_linear_eq_lem_10 𝒢.z (⟨y, hy⟩ ^ n)
    rw [SubmonoidClass.coe_pow] at h1
    rw [h1, map_pow, ← matrix_linear_eq_lem_10]
  choose p hpdeg h_eq_hyp_2866 h_step_hyp_15690 h_step_hyp_23008 using fun l ↦ mvpoly_poly_deriv_ne_zero_lem_2 𝒢 h_step_hyp_4060 h_step_hyp_33998 hr (ht l)
  have h_step_hyp_61688 : ∀ l, ((p l).leadingCoeff : 𝒢.K) ∈ 𝒢.z.A :=
    fun l ↦ polynomial_rings_mem_lem_558 𝒢 _ (p l).leadingCoeff.2
  have hc : ∀ l, ((p l).leadingCoeff : 𝒢.K) ≠ 0 := fun l h ↦ h_eq_hyp_2866 l (by rw [h, h_step_hyp_8582])
  have hx : ∀ l, ((p l).leadingCoeff : 𝒢.K) * t l ∈ 𝒢.z.A := fun l ↦ mul_mem (h_step_hyp_61688 l) (ht l).1
  have hp0 : ∀ l, p l ≠ 0 := fun l h ↦ by
    have := hpdeg l
    rw [h, natDegree_zero] at this
    omega
  have hnorm : ∀ l, aeval (((p l).leadingCoeff : 𝒢.K) * t l) (p l).integralNormalization =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (p l) ∧
      ((p l).leadingCoeff : 𝒢.K) *
          aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization) =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (derivative (p l)) :=
    fun l ↦ polynomial_rings_prop_of_deriv_nat_deg_lem_2 (hpdeg l) (t l)
  have hint : ∀ y : 𝒢.K, IsIntegral R y → y ∈ 𝒢.z.A := by
    refine polynomial_rings_prop_lem_350 𝒢.z 𝒢.isLocal R (IntermediateField.adjoin ℚ (Set.range 𝒢.T))
      (IntermediateField.algebra_adjoin_le_adjoin ℚ _) ?_ t htop (fun l ↦ (p l).leadingCoeff) hc hx
      (fun l ↦ (p l).integralNormalization) (fun l ↦ monic_integralNormalization (hp0 l)) ?_ ?_
    · intro y hy hyi
      exact polynomial_rings_mem_lem_558 𝒢 _ (polynomial_rings_mem_lem_116 𝒢.basis.1 hy hyi)
    · intro l
      have := (hnorm l).1
      simp only [h_step_hyp_15690 l, mul_zero] at this
      exact this
    · intro l witt_subspace_eq_zero_lem_174
      have h2 := (hnorm l).2
      have h_le_hyp_14552 : aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization)
          ∈ 𝒢.z.A := artin_galois_mem_of_mvpoly_poly_lem_90 𝒢 (hx l) _
      have h_mem_hyp_18 : aeval (t l) (derivative (p l)) ∈ 𝒢.z.A := artin_galois_mem_of_mvpoly_poly_lem_90 𝒢 (ht l).1 _
      have h3 := congrArg 𝒢.z.val h2
      rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_61688 l) h_le_hyp_14552, witt_subspace_eq_zero_lem_174, mul_zero,
        artin_galois_mem_lem_24 𝒢.z (pow_mem (h_step_hyp_61688 l) _) h_mem_hyp_18, h_step_hyp_3028 _ (h_step_hyp_61688 l)] at h3
      exact mul_ne_zero (pow_ne_zero _ (h_eq_hyp_2866 l)) (h_step_hyp_23008 l) h3.symm
  obtain ⟨q, h_step_hyp_58118, hqf⟩ := polynomial_rings_ne_zero_lem_2 𝒢 hr hf
  have h_mem_hyp_18 : (q.leadingCoeff : 𝒢.K) ∈ 𝒢.z.A := polynomial_rings_mem_lem_558 𝒢 _ q.leadingCoeff.2
  have polynomial_rings_eq_lem_1442 : (q.leadingCoeff : 𝒢.K) ≠ 0 := fun h ↦ h_step_hyp_58118 (by rw [h, h_step_hyp_8582])
  have hmul : (q.leadingCoeff : 𝒢.K) * f ∈ 𝒢.z.A := by
    have := hint _ (isIntegral_leadingCoeff_smul q f hqf)
    rwa [Subalgebra.smul_def] at this
  have hinv := 𝒢.isLocal _ h_mem_hyp_18 h_step_hyp_58118
  have : f = (q.leadingCoeff : 𝒢.K)⁻¹ * ((q.leadingCoeff : 𝒢.K) * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ polynomial_rings_eq_lem_1442, one_mul]
  rw [this]
  exact mul_mem hinv hmul

end Arithmetic2.V.SharpForm
