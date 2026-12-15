module
public import Proofs.PolynomialRings.TowerBoundsPolynomialRingsEq
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart9
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp
import Proofs.CoreArithmetic.CoreArithmeticNs3608CoreArithmeticLe

@[expose] public section

namespace Arithmetic2.TowerBounds

open Arithmetic2.V.SchemeSetting Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs1842 Arithmetic2.TowerBounds.CoreArithmeticNs3608
open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial Arithmetic2.V.SchemeSetting.SchemesCurvesNs610 AbcStatement

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem schemes_curves_eq_lem_3546 (P : AbcStatement.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.IsPrimeSpectrumIdealNormIdealLtPred4 (c • y) = P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold AbcStatement.Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  congr 1
  refine finsum_congr fun v => ?_
  have core_arithmetic_eq_lem_15176 : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos core_arithmetic_eq_lem_15176 _)
  rw [key]

private theorem schemes_curves_eq_lem_804 {k : Type} [Field k] (V : SchemesCurvesNs610 k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem combinatorics_graph_eq_lem_2268 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

private theorem abelian_heights_prop_lem_648 {g g' : ℕ} {P : AbcStatement.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => artin_galois_prop_lem_3028 h (hP.2.2.1 b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

private theorem schemes_curves_eq_lem_4066 {k : Type} [Field k] [NumberField k]
    (V : SchemesCurvesNs610 k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.schemesCurvesDef_318 θ (schemesCurvesDef_606 i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [schemesCurvesDef_318, schemesCurvesDef_662, schemesCurvesDef_606, e1, e2]

private theorem schemes_curves_eq_lem_3368 {k : Type} [Field k] [NumberField k]
    (V : SchemesCurvesNs610 k) (θ : 𝓞 k) :
    V.schemesCurvesDef_318 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [schemesCurvesDef_318, schemesCurvesDef_662, div_self (V.core_arithmetic_ne_zero_lem_780 0)]


private theorem schemes_curves_eq_lem_3944 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesNs610 k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.CoreArithmeticNs62 F) {y : Fin (V.M + 1) → F}
    (hy : IsSchemesCurvesPropPred26 P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.schemesCurvesDef_318 θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * schemesCurvesDef_662 V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have polynomial_rings_eq_lem_496 : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have h_eq_hyp_4880 : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, schemes_curves_eq_lem_804, schemesCurvesDef_318, schemesCurvesDef_662, h_eq_hyp_4880, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.prop_fld_294, ← hyb, ← hyb, schemesCurvesDef_662]
    ring


private theorem schemes_curves_prop_of_ideal_lem_332 (sumDef_264 : InjStruct16) (hoff : MvpolyPolyIdealStruct194)
    (diff_on_diff_exists_lem_8 : IdealStruct12) (hconst : PolynomialRingsNs896) (witt_subspace_eq_zero_lem_174 : PolynomialRingsNs152) (hgen : IsPolynomialRingsEqPred372)
    (hcomp : IsMvpolyPolyIdealExistsPred186 fun g => g * finrankLogDef_4 g) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : SchemesCurvesNs610 k} {D : V.X.IdealSheafData} (d : V.CoreArithmeticNs244 D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : SchemesCurvesNs636 D) (hω : ∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) (ha : a ≤ g)
    (log_height_finrank_log_le_lem_8 : IsIdealPropPred4 g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : IsSchemesCurvesPropPred26 P V.coord y)
    (hz : IsSchemesCurvesPropPred26 P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      PolynomialRingsNs264.IsWittSubspaceLePred192 (4 * (g + 1) ^ 2) d.idealDef_2 (fun l => schemesCurvesDef_606 (T l)) 1 a f ∧
      (∀ i, d.idealDef_2.IsSumProdExistsPred2 1 a (f i)) ∧ (∀ i, Bounded2 (4 * (g + 1) ^ 2) (p i)) ∧
      (∀ i, q * f i = aeval d.idealDef_2.x (p i)) ∧ Specialises d.idealDef_2.x y' ∧
      (y' ∘ fun l => schemesCurvesDef_606 (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional (tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 y' = d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 (schemesCurvesDef_662 V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (schemesCurvesDef_662 V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 (schemesCurvesDef_662 V.M d.θ y) ≤
        V.idealDef_112 D y + ((g * finrankLogDef_4 g : ℕ) : ℝ) ∧
      Height.logHeight (schemesCurvesDef_662 V.M d.θ y) ≤
        Height.logHeight y + ((g * finrankLogDef_4 g : ℕ) : ℝ) * finrank k F ∧
      finrank ℚ k ≤ g ∧ |discr k| ≤ finrankLogDef_4 g := by
  classical
  have h_ne_zero_hyp_1574 : N + 1 ≤ g := log_height_finrank_log_le_lem_8.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := log_height_finrank_log_le_lem_8.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (log_height_finrank_log_le_lem_8.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.schemesCurvesDef_318 d.θ with hx
  obtain ⟨E, hE, h_inj_hyp_298⟩ := sumDef_264 k V.K V.dim (schemes_curves_eq_lem_3636 k V) d.deriv_sum_eq_of_coeff_lem
  choose h_step_hyp_22294 h_mem_hyp_576 h_step_hyp_16068 using log_height_finrank_log_le_lem_8.2.2
  choose sum_le_lem_288 nb hna hnb h_ne_zero_hyp_1982 hnab using h_mem_hyp_576
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have h_step_hyp_2610 : ∀ i, E (ω i) = h_step_hyp_22294 i * E W := fun i => by rw [h_step_hyp_16068 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, h_step_hyp_15388⟩ := hz
  have h_eq_hyp_6882 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have h_step_hyp_20900 : E (ω i₁) ≠ 0 := fun h => h_eq_hyp_6882 (h_inj_hyp_298 (h.trans (map_zero E).symm))
  have matrix_eq_zero_lem_168 : E W ≠ 0 := fun h => h_step_hyp_20900 (by rw [h_step_hyp_2610, h, mul_zero])
  have hu : ∀ l, x (schemesCurvesDef_606 (T l)) ≠ 0 := fun l => V.schemes_curves_ne_zero_lem_74 d.θ d.val_fld_4352 _
  have h_coeff_eq_hyp_4 : d.idealDef_2.matrixDetDef_90 (d.idealDef_2.x ∘ fun l => schemesCurvesDef_606 (T l)) =
      (∏ l, x (schemesCurvesDef_606 (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.deriv_sum_eq_of_coeff_lem j (x (schemesCurvesDef_606 (T i))) / x (schemesCurvesDef_606 (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, schemes_curves_eq_lem_4066]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with h_step_hyp_4582
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h_ne_zero_hyp_1982 i) matrix_eq_zero_lem_168
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => sum_le_lem_288 i * ∏ j ∈ Finset.univ.erase i, nb j with h_step_hyp_13888
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (h_step_hyp_22294 i * E W) = (∏ j, aeval x (nb j)) * h_step_hyp_22294 i := by
      rw [h_step_hyp_4582]; field_simp
    rw [h_step_hyp_2610, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h_step_hyp_13888]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, Bounded2 (4 * (g + 1) ^ 2) (p i) := by
    intro i
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hna i) (prod_mem_of_mvpoly_poly_lem_12 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_step_hyp_48964 : PolynomialRingsNs264.IsWittSubspaceLePred192 (4 * (g + 1) ^ 2) d.idealDef_2 (fun l => schemesCurvesDef_606 (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨abelian_heights_prop_lem_648 (by nlinarith) log_height_finrank_log_le_lem_8.1, by nlinarith, fun i => ?_⟩
    refine ⟨sum_le_lem_288 i * ∏ l, X (schemesCurvesDef_606 (T l)), nb i,
      witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hna i) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun l _ => mvpoly_poly_inj_le_lem_8 _)),
      witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (hnb i), h_ne_zero_hyp_1982 i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (schemesCurvesDef_606 (T l)))⁻¹ * E W)) =
          aeval x (sum_le_lem_288 i * ∏ l, X (schemesCurvesDef_606 (T l))) := by
        rw [h_step_hyp_2610, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, x (schemesCurvesDef_606 (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, h_coeff_eq_hyp_4]
      exact key
  have h_step_hyp_39358 : ∀ i, d.idealDef_2.IsSumProdExistsPred2 1 a (E (ω i)) := fun i =>
    diff_on_diff_exists_lem_8 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, h_mem_hyp_3336⟩ := schemes_curves_eq_lem_3944 d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with h_step_hyp_8376
  have hy' : y' = (y 0)⁻¹ • schemesCurvesDef_662 V.M d.θ y := funext fun j => h_mem_hyp_3336 j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← combinatorics_graph_eq_lem_2268, hcx]
  have h_step_hyp_30448 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_zero]; exact hf)
    rw [h_step_hyp_8376, combinatorics_graph_eq_lem_2268, h0, map_zero]
  have hspec : Specialises d.idealDef_2.x y' := h_step_hyp_30448
  have hyT : (y' ∘ fun l => schemesCurvesDef_606 (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, schemesCurvesDef_662, schemesCurvesDef_606, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with h_step_hyp_2560
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [h_step_hyp_2560, map_mul, map_units_inv, IsUnit.unit_spec, matrix_linear_eq_of_mvpoly_poly_lem_12, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [h_step_hyp_8376, combinatorics_graph_eq_lem_2268, hps, map_mul, Pi.smul_apply, smul_eq_mul, h_step_hyp_15388 i, mul_comm]
    rfl
  have h_mem_hyp_3830 : Exceptional (tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases h_ne_zero_hyp_608 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero polynomial_rings_eq_lem_1442 h_step_hyp_20900
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, h_ne_zero_hyp_608, zero_smul] at this
        exact this
      rw [← hyT]
      exact witt_subspace_eq_zero_lem_174 (4 * (g + 1) ^ 2) V.K F V.dim (2 * V.M + 1 + 1) x (fun l => schemesCurvesDef_606 (T l)) (p i₁) y'
        (by nlinarith) d.idealDef_2.adjoin_x log_height_finrank_log_le_lem_8.1.2.1 (fun l => artin_galois_prop_lem_3028 (by nlinarith) (log_height_finrank_log_le_lem_8.1.2.2.1 l))
        (hp i₁) hp1 hspec h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ h_ne_zero_hyp_608]
  have h_step_hyp_9248 : Exceptional g (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hconst g V.K (Fin V.dim) (fun l => x (schemesCurvesDef_606 (T l))) (algebraMap k V.K (d.θ : k)) log_height_finrank_log_le_lem_8.1.2.1
      (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap ?_
    rw [← schemes_curves_eq_lem_3368 V d.θ]
    exact log_height_finrank_log_le_lem_8.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩
  have h_le_hyp_12946 : Exceptional g (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, h_step_hyp_21172⟩ := h_step_hyp_9248
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← combinatorics_graph_eq_lem_2268]
    exact h_step_hyp_21172
  obtain ⟨hκ, hdisc, -⟩ := hgen g k d.θ d.val_fld_4352 d.prop_fld_1784 h_le_hyp_12946
  obtain ⟨hc1, norm_le_lem_26⟩ := hcomp g k V D d h_le_hyp_12946 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_step_hyp_48964, h_step_hyp_39358, hp, hq, hspec, hyT, h_mem_hyp_3830, ?_, ?_, hc1, norm_le_lem_26,
    hκ, hdisc⟩
  · rw [hy']
    exact schemes_curves_eq_lem_3546 d.idealDef_2 (schemesCurvesDef_662 V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem schemes_curves_le_lem_266 {CombinatoricsGraphNs186 CoreArithmeticNs1650 PolynomialRingsNs2228 prod_eq_of_matrix_sum_lem coreArithmeticDef_2268 c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (h_step_hyp_15482 : ε' ≤ ε) (prop_fld_734 : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (h_matrix_mem_hyp_2 : 0 ≤ PolynomialRingsNs2228) (hc : 0 ≤ c)
    (htop : CombinatoricsGraphNs186 / (κ * r) ≤ ((1 : ℕ) : ℝ) * prod_eq_of_matrix_sum_lem + (a + ε') * (CoreArithmeticNs1650 / (κ * r)) + X)
    (htc : κ * prod_eq_of_matrix_sum_lem ≤ coreArithmeticDef_2268 + c) (hHs : CoreArithmeticNs1650 ≤ PolynomialRingsNs2228 + c * r) :
    CombinatoricsGraphNs186 / r ≤ coreArithmeticDef_2268 + (a + ε) * (PolynomialRingsNs2228 / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : CombinatoricsGraphNs186 / r = κ * (CombinatoricsGraphNs186 / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * prod_eq_of_matrix_sum_lem + (a + ε') * (CoreArithmeticNs1650 / (κ * r)) + X) =
      κ * prod_eq_of_matrix_sum_lem + (a + ε') * (CoreArithmeticNs1650 / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : CoreArithmeticNs1650 / r ≤ PolynomialRingsNs2228 / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have h_eq_hyp_9622 : (a + ε') * (CoreArithmeticNs1650 / r) ≤ (a + ε') * (PolynomialRingsNs2228 / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (PolynomialRingsNs2228 / r) ≤ (a + ε) * (PolynomialRingsNs2228 / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h_matrix_mem_hyp_2 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem finrank_sum_le_of_prime_spectrum_ideal_lem_2 {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem schemes_curves_le_lem_58 (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have h' : (g : ℝ) ≤ ((4 * (g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  gcongr

private theorem schemes_curves_le_lem_222 (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (4 * (g + 1) ^ 2) : (0 : ℝ) ≤ _)]

private theorem log_le_lem_612 {κ g r B B' : ℕ} (hκ : 0 < κ) (h_eq_hyp_3734 : κ ≤ g) (hr : 1 ≤ r) (hB : B ≤ B') :
    (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := by
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_le_hyp_4424 : (κ : ℝ) ≤ g := by exact_mod_cast h_eq_hyp_3734
  have h1 : (1 : ℝ) ≤ κ * r := by nlinarith
  have h2 : (κ : ℝ) * r ≤ g * r := by nlinarith
  have h0 : 0 ≤ Real.log ((κ : ℝ) * r) := Real.log_nonneg h1
  have h3 : Real.log ((κ : ℝ) * r) ≤ Real.log ((g : ℝ) * r) := Real.log_le_log (by linarith) h2
  calc (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B :=
        pow_le_pow_left₀ (by linarith) (by linarith) B
    _ ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := pow_le_pow_right₀ (by linarith) hB

private theorem schemes_curves_prop_lem_1104 (sumDef_264 : InjStruct16) (hoff : MvpolyPolyIdealStruct194) (diff_on_diff_exists_lem_8 : IdealStruct12)
    (log_height_le_lem_26 : ∀ (P : Pair) (k : ℕ) (f : P.K), P.IsSumProdExistsPred2 1 k f → IsValExistsPred36 P 1 k f) (hconst : PolynomialRingsNs896)
    (witt_subspace_eq_zero_lem_174 : PolynomialRingsNs152) (hgen : IsPolynomialRingsEqPred372) (hcomp : IsMvpolyPolyIdealExistsPred186 fun g => g * finrankLogDef_4 g)
    {S E : ℕ → ℕ} (hSE : ∀ {g κ r : ℕ}, κ ≤ g → S (4 * (g + 1) ^ 2 + κ * r) ≤ E (g + r))
    (h_step_hyp_38548 : ∀ g, S (4 * (g + 1) ^ 2) ≤ E g)
    (hC : ∀ {g a κ r : ℕ}, a ≤ g → κ ≤ g → κ * S (4 * (g + 1) ^ 2 + κ * r) +
      (g * finrankLogDef_4 g + (a + 1) * (g * finrankLogDef_4 g)) + finrankLogDef_4 g ≤ E (g + r))
    (val_fld_5594 : ∀ {g a κ : ℕ}, a ≤ g → κ ≤ g →
      κ * S (4 * (g + 1) ^ 2) + (g * finrankLogDef_4 g + (a + 1) * (g * finrankLogDef_4 g)) ≤ E g)
    (IsConvexMeasureExistsPred82 : ∀ g r, tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E (g + r))
    (h_diff_hyp : ∀ g, tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E g) :
    (DivisorialModels.IsMvpolyPolyLogHeightLePred6 S → IsSchemesCurvesEqPred344 E) ∧
      (DivisorialModels.WittSubspaceNs612 (fun g _ => S g) (fun g _ d L => logDef_40 (S g) d L) →
        IsIdealSuppLePred2 (fun g _ => E g) fun g r L _ => E g * (L / r + (1 + Real.log (g * r)) ^ E g)) := by
  refine ⟨fun h_step_hyp_49114 => ?_, fun h_eq_hyp_418 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha log_height_finrank_log_le_lem_8 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_hyp_48964, h_step_hyp_39358, hp, hq, hspec, hyT, h_mem_hyp_3830, htc, hHs, hc1, norm_le_lem_26, hκ, hdisc⟩ :=
      schemes_curves_prop_of_ideal_lem_332 sumDef_264 hoff diff_on_diff_exists_lem_8 hconst witt_subspace_eq_zero_lem_174 hgen hcomp g d T hD hω ha log_height_finrank_log_le_lem_8 P hP hy hz hy0
    have IsPolyCoeffNatDegLePred6 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_hyp_1132 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_step_hyp_49114 (4 * (g + 1) ^ 2) d.idealDef_2 _ 1 a (N + 1) f p q h_step_hyp_48964 (fun i => log_height_le_lem_26 _ _ _ (h_step_hyp_39358 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional (S (4 * (g + 1) ^ 2 + finrank ℚ F))
          (fun l => y' (schemesCurvesDef_606 (T l))) := hex
      rw [show (fun l => y' (schemesCurvesDef_606 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine abelian_heights_prop_lem_178 ?_ hex'
      change S _ ≤ E (g + finrank k F)
      rw [← IsPolyCoeffNatDegLePred6]
      exact hSE hκ
    rcases h_mem_hyp_3830 with hex | hH
    · exact Or.inl (abelian_heights_prop_lem_178 (IsConvexMeasureExistsPred82 g _) hex)
    right
    have h_log_height_hyp_76 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_log_height_hyp_76
    have h_tot_deg_le_hyp_84 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast IsPolyCoeffNatDegLePred6.symm
    rw [h_tot_deg_le_hyp_84] at h_log_height_hyp_76
    have h_eq_hyp_1326 := schemes_curves_le_lem_266 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_hyp_1132)
      (by exact_mod_cast hr) (schemes_curves_le_lem_58 g) (schemes_curves_le_lem_222 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_log_height_hyp_76 hc1 norm_le_lem_26
    refine h_eq_hyp_1326.trans ?_
    have h_le_hyp_4022 := finrank_sum_le_of_prime_spectrum_ideal_lem_2 hdisc
    have h_step_hyp_7548 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) +
        (((g * finrankLogDef_4 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * finrankLogDef_4 g : ℕ) : ℝ)) +
        ((finrankLogDef_4 g : ℕ) : ℝ) ≤ ((E (g + finrank k F) : ℕ) : ℝ) := by
      exact_mod_cast hC ha hκ
    have h_finrank_lt_hyp_16 : (finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast h_lt_hyp_1132.ne'
    have hrR : (finrank k F : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank k F ≠ 0)
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) := by rw [IsPolyCoeffNatDegLePred6]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha log_height_finrank_log_le_lem_8 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_step_hyp_48964, h_step_hyp_39358, hp, hq, hspec, hyT, h_mem_hyp_3830, htc, hHs, hc1, norm_le_lem_26, hκ, -⟩ :=
      schemes_curves_prop_of_ideal_lem_332 sumDef_264 hoff diff_on_diff_exists_lem_8 hconst witt_subspace_eq_zero_lem_174 hgen hcomp g d T hD hω ha log_height_finrank_log_le_lem_8 P hP hy hz hy0
    have IsPolyCoeffNatDegLePred6 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_hyp_1132 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_eq_hyp_418 (4 * (g + 1) ^ 2) d.idealDef_2 _ 1 a (N + 1) f p q h_step_hyp_48964 (fun i => log_height_le_lem_26 _ _ _ (h_step_hyp_39358 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional (S (4 * (g + 1) ^ 2)) (fun l => y' (schemesCurvesDef_606 (T l))) := hex
      rw [show (fun l => y' (schemesCurvesDef_606 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact abelian_heights_prop_lem_178 (h_step_hyp_38548 g) hex'
    rcases h_mem_hyp_3830 with hex | hH
    · exact Or.inl (abelian_heights_prop_lem_178 (h_diff_hyp g) hex)
    right
    have h_log_height_hyp_76 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F +
            (1 + Real.log (finrank ℚ F)) ^ S (4 * (g + 1) ^ 2)) := hineq
    rw [hH, htc, hHs] at h_log_height_hyp_76
    have h_tot_deg_le_hyp_84 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast IsPolyCoeffNatDegLePred6.symm
    rw [h_tot_deg_le_hyp_84] at h_log_height_hyp_76
    have h_eq_hyp_1326 := schemes_curves_le_lem_266 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_hyp_1132)
      (by exact_mod_cast hr) (schemes_curves_le_lem_58 g) (schemes_curves_le_lem_222 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_log_height_hyp_76 hc1 norm_le_lem_26
    refine h_eq_hyp_1326.trans ?_
    beta_reduce
    have hL := discr_log_abs_le_lem_36 F
    have h_step_hyp_35208 : ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) ≤ ((E g : ℕ) : ℝ) := by
      exact_mod_cast h_step_hyp_38548 g
    have h_step_hyp_39136 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) +
        (((g * finrankLogDef_4 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * finrankLogDef_4 g : ℕ) : ℝ)) ≤
        ((E g : ℕ) : ℝ) := by
      exact_mod_cast val_fld_5594 ha hκ
    have hP := log_le_lem_612 h_lt_hyp_1132 hκ hr (h_step_hyp_38548 g)
    have h_log_hyp_282 : (1 : ℝ) ≤ 1 + Real.log ((g : ℝ) * finrank k F) := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast h_lt_hyp_1132.trans_le hκ
      have hr1 : (1 : ℝ) ≤ finrank k F := by exact_mod_cast hr
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (g : ℝ) * finrank k F)]
    have hP2 : (1 : ℝ) ≤ (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g := one_le_pow₀ h_log_hyp_282
    have h_finrank_lt_hyp_16 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast h_lt_hyp_1132
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have hc0 : (0 : ℝ) ≤ ((g * finrankLogDef_4 g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h_step_hyp_18804 : (finrank ℚ k : ℝ) ≠ 0 := h_finrank_lt_hyp_16.ne'
    have h_eq_hyp_4180 : (finrank k F : ℝ) ≠ 0 := hrR.ne'
    have e0 : (finrank ℚ k : ℝ) * (Real.log |(discr F : ℝ)| / ((finrank ℚ k : ℝ) * finrank k F)) =
        Real.log |(discr F : ℝ)| / finrank k F := by field_simp
    have e : (finrank ℚ k : ℝ) * (((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F) + (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^
          S (4 * (g + 1) ^ 2))) =
        ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank k F) +
        (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) *
          (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^ S (4 * (g + 1) ^ 2) := by
      rw [← e0]; ring
    rw [e]
    have hLr : 0 ≤ Real.log |(discr F : ℝ)| / finrank k F := div_nonneg hL hrR.le
    have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg h_finrank_lt_hyp_16.le hB0)
    have h2 := mul_le_mul_of_nonneg_right h_step_hyp_35208 hLr
    have h3 := mul_le_mul_of_nonneg_right h_step_hyp_39136 (zero_le_one.trans hP2)
    have h4 : ((g * finrankLogDef_4 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * finrankLogDef_4 g : ℕ) : ℝ) ≤
        (((g * finrankLogDef_4 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * finrankLogDef_4 g : ℕ) : ℝ)) *
          (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g :=
      le_mul_of_one_le_right (add_nonneg hc0 (mul_nonneg (by linarith) hc0)) hP2
    nlinarith

theorem schemes_curves_eq_lem_3072 : CoreArithmeticNs3608 := fun sumDef_264 hoff diff_on_diff_exists_lem_8 log_height_le_lem_26 hconst witt_subspace_eq_zero_lem_174 hgen hcomp =>
  schemes_curves_prop_lem_1104 sumDef_264 hoff diff_on_diff_exists_lem_8 log_height_le_lem_26 hconst witt_subspace_eq_zero_lem_174 hgen hcomp (fun hκ => core_arithmetic_le_lem_4886 hκ) core_arithmetic_le_lem_4794
    (fun ha hκ => abelian_heights_le_lem_6 ha hκ) (fun ha hκ => core_arithmetic_le_lem_2692 ha hκ)
    (fun g r => (core_arithmetic_le_lem_1826 g).trans (core_arithmetic_le_lem_1696 (Nat.le_add_right g r))) core_arithmetic_le_lem_1826

end Arithmetic2.TowerBounds
