import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEqPart2

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (n : ℕ), IsGeneralType k V.SchemesCurvesStruct8 n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.SchemesCurvesStruct8) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := IsCardAbsSumLePred2 V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : EffectiveForm.Bounded2 g P) : EffectiveForm.Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem witt_subspace_prop_lem_302 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm.AlgOfSize g y x) : EffectiveForm.AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_220 h hB, he⟩

private theorem schemes_curves_prop_lem_1078 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm.QuotOfSize g w x) : EffectiveForm.QuotOfSize g' w x := by
  obtain ⟨a, c, ha, hc, coeff_ne_zero_of_val_lem, he⟩ := hx
  exact ⟨a, c, polynomial_rings_prop_of_mvpoly_poly_lem_220 h ha, polynomial_rings_prop_of_mvpoly_poly_lem_220 h hc, coeff_ne_zero_of_val_lem, he⟩

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_54 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, EffectiveForm.Bounded2 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem schemes_curves_ne_zero_lem_10 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.artinGaloisDef_50 j ≠ 0 := by
  rw [PolynomialRingsNs1224.artinGaloisDef_50, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem schemes_curves_eq_lem_734 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => IsCardAbsSumLePred2 V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => IsCardAbsSumLePred2 V θ hb (some i))
  have hS : V.SchemesCurvesStruct8 ≤ L.map V.SchemesCurvesStruct8.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : IsCardAbsSumLePred2 V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : IsCardAbsSumLePred2 V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨IsCardAbsSumLePred2 V θ hb (some i) / IsCardAbsSumLePred2 V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have polynomial_rings_eq_lem_496 := schemes_curves_ne_zero_lem_10 V hb
    have hj0 := schemes_curves_ne_zero_lem_10 V hj
    simp only [map_div₀]
    change (V.artinGaloisDef_50 i / V.artinGaloisDef_50 b) / (V.artinGaloisDef_50 j / V.artinGaloisDef_50 b) = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem schemes_curves_eq_lem_3848 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : HasTrdeg k V.SchemesCurvesStruct8 n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => IsCardAbsSumLePred2 V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.SchemesCurvesStruct8 := fun i => IsCardAbsSumLePred2 V θ hb (some i)
  have hadj := schemes_curves_eq_lem_734 V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.SchemesCurvesStruct8 :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.SchemesCurvesStruct8 :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.SchemesCurvesStruct8 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, complex_analytic_ne_zero_lem_68, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.SchemesCurvesStruct8) := fun l => complex_analytic_ne_zero_lem_68 (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => IsCardAbsSumLePred2 V θ hb (some (T l))) =
      (Subtype.val : u → V.SchemesCurvesStruct8) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem schemes_curves_mem_lem_138 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem schemes_curves_eq_lem_2296 {k : Type} [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (IsCardAbsSumLePred2 V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (IsCardAbsSumLePred2 V θ hb))
  have h_mem_hyp_1158 : algebraMap k V.SchemesCurvesStruct8 θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.SchemesCurvesStruct8 a ∈ L := fun a =>
    schemes_curves_mem_lem_138 hθ L.toSubalgebra h_mem_hyp_1158 a
  let L' : IntermediateField k V.SchemesCurvesStruct8 := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => IsCardAbsSumLePred2 V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : IsCardAbsSumLePred2 V θ hb (some i) ∈ L)
  rw [schemes_curves_eq_lem_734] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem artin_galois_exists_lem_72 {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, EffectiveForm.QuotOfSize g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_54 a
  obtain ⟨gc, matrix_linear_mem_lem_2216⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_54 c
  exact ⟨ga + gc, a, c, polynomial_rings_prop_of_mvpoly_poly_lem_220 (Nat.le_add_right _ _) hga,
    polynomial_rings_prop_of_mvpoly_poly_lem_220 (Nat.le_add_left _ _) matrix_linear_mem_lem_2216, hc, hy⟩

private theorem polynomial_rings_exists_lem_800 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, EffectiveForm.AlgOfSize g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, matrix_linear_mem_lem_1702⟩
    exact matrix_linear_mem_lem_1702 (ht.isAlgebraic.isAlgebraic _)
  have IsConvexMeasureExistsPred82 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at IsConvexMeasureExistsPred82
  push Not at IsConvexMeasureExistsPred82
  obtain ⟨H, hH, h_ne_zero_hyp_280⟩ := IsConvexMeasureExistsPred82
  obtain ⟨g, hg⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_54 H
  exact ⟨g, H, h_ne_zero_hyp_280, hg, hH⟩

private theorem mvpoly_poly_prop_lem_304 (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem schemes_curves_eq_lem_788 (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [mvpoly_poly_coeff_eq_lem_106, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    mvpoly_poly_prop_lem_304 K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have h_le_hyp_12828 : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, h_le_hyp_12828, KaehlerDifferential.map_D, mvpoly_poly_coeff_eq_lem_106, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem schemes_curves_prop_lem_1670 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → PluriForm k K n m) (hω : IndependentRatios k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), IsDivisorial k n O →
      IsRegularOn k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, BigDivisorial k m t f := by
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := schemes_curves_eq_lem_788 K t ht
  obtain ⟨ev, hinj, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eq_lem_9578 k K n m deriv_sum_eq_of_coeff_lem
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m) = 1 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 (fun _ => t), diff_deriv_eq_lem_12]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have h_step_hyp_25444 : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change IndependentRatios k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)) ∧ _
  rw [h_step_hyp_25444]
  exact ⟨hω, hreg⟩

theorem schemes_curves_eq_lem_3468 : SizedDataExist := by
  intro k _ _ V n hgt
  obtain ⟨h_step_hyp_26526, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := schemes_curves_eq_lem_3848 V θ hb h_step_hyp_26526
  have : IsScalarTower ℚ k V.SchemesCurvesStruct8 :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_step_hyp_5246 : IsTranscendenceBasis ℚ fun l => IsCardAbsSumLePred2 V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := schemes_curves_prop_lem_1670 _ h_step_hyp_5246 ω hω hreg
  have hgen := schemes_curves_eq_lem_2296 V hθ hb
  choose ga hga using fun o => polynomial_rings_exists_lem_800 _ h_step_hyp_5246 (IsCardAbsSumLePred2 V θ hb o)
  choose convexMeasureDef_320 hgf using fun i => artin_galois_exists_lem_72 (IsCardAbsSumLePred2 V θ hb) hgen (f i)
  have h_le_hyp_13370 : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h_sum_le_hyp_120 : ∀ i, convexMeasureDef_320 i ≤ ∑ i, convexMeasureDef_320 i := fun i =>
    Finset.single_le_sum (f := convexMeasureDef_320) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨θ, b, hb, m, T, f, V.M + m + ∑ o, ga o + ∑ i, convexMeasureDef_320 i, fun g hg => ⟨hθ, by omega, h_step_hyp_5246.1,
    fun o => witt_subspace_prop_lem_302 (by have := h_le_hyp_13370 o; omega) (hga o),
    fun i => schemes_curves_prop_lem_1078 (by have := h_sum_le_hyp_120 i; omega) (hgf i), hf⟩⟩

end Arithmetic2.V.SchemeSetting
