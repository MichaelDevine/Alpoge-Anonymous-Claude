module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open Polynomial

private noncomputable def natDegDef_6 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma deg_nat_deg_eq_lem_6 : natDegDef_6.natDegree = 2 := by
  unfold natDegDef_6; compute_degree!

private lemma schemes_curves_ne_lem_38 : natDegDef_6.Monic := by
  unfold natDegDef_6; monicity!

private lemma schemes_curves_ne_lem_70 (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have coeff_ne_zero_of_val_lem : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma irred_deg_eq_lem : Irreducible natDegDef_6 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg_nat_deg_eq_lem_6])
    (by rw [deg_nat_deg_eq_lem_6]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots schemes_curves_ne_lem_38.ne_zero, IsRoot, natDegDef_6] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact schemes_curves_ne_lem_70 r (sub_eq_zero.mp hr)

private theorem irred_eq_lem_22 : Fact (Irreducible natDegDef_6) :=
  ⟨irred_deg_eq_lem⟩

attribute [local instance] irred_eq_lem_22

private abbrev ArtinGaloisNs1676 : Type := AdjoinRoot natDegDef_6

private theorem schemes_curves_eq_lem_986 : CharZero ArtinGaloisNs1676 :=
  charZero_of_injective_algebraMap (algebraMap ℚ ArtinGaloisNs1676).injective

attribute [local instance] schemes_curves_eq_lem_986

private noncomputable def schemesCurvesDef_372 : ArtinGaloisNs1676 := algebraMap (RatFunc ℚ) ArtinGaloisNs1676 RatFunc.X

private noncomputable def schemesCurvesDef_414 : ArtinGaloisNs1676 := AdjoinRoot.root natDegDef_6

private lemma matrix_linear_eq_lem_9992 : schemesCurvesDef_414 ^ 2 = schemesCurvesDef_372 ^ 5 + 1 := by
  have h : AdjoinRoot.mk natDegDef_6 (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [schemesCurvesDef_414, schemesCurvesDef_372, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem schemes_curves_eq_lem_2766 : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] schemes_curves_eq_lem_2766

private theorem schemes_curves_eq_lem_3778 : Module.Finite (RatFunc ℚ) ArtinGaloisNs1676 :=
  (AdjoinRoot.powerBasis irred_deg_eq_lem.ne_zero).finite

attribute [local instance] schemes_curves_eq_lem_3778

private theorem schemes_curves_eq_lem_230 : Algebra.IsAlgebraic ℚ[X] ArtinGaloisNs1676 :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) ArtinGaloisNs1676

attribute [local instance] schemes_curves_eq_lem_230

private theorem schemes_curves_eq_lem_3042 : FaithfulSMul ℚ[X] ArtinGaloisNs1676 := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) ArtinGaloisNs1676]
  exact (algebraMap (RatFunc ℚ) ArtinGaloisNs1676).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] schemes_curves_eq_lem_3042

private lemma schemes_curves_eq_lem_4034 : schemesCurvesDef_372 = algebraMap ℚ[X] ArtinGaloisNs1676 X := by
  rw [schemesCurvesDef_372, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) ArtinGaloisNs1676, RatFunc.algebraMap_X]

private lemma schemes_curves_eq_lem_1116 : IsTranscendenceBasis ℚ fun _ : Fin 1 => schemesCurvesDef_372 := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := ArtinGaloisNs1676)
  convert h using 1
  funext i
  simp [schemes_curves_eq_lem_4034]

private lemma artin_galois_eq_lem_7170 : Transcendental ℚ schemesCurvesDef_372 :=
  (algebraicIndependent_unique_type_iff.mp schemes_curves_eq_lem_1116.1 :)

private theorem schemes_curves_eq_lem_2068 : Algebra.FormallyEtale ℚ[X] ArtinGaloisNs1676 :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) ArtinGaloisNs1676 :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) ArtinGaloisNs1676

attribute [local instance] schemes_curves_eq_lem_2068

private noncomputable def matrixLinearDef_196 : Ω[ArtinGaloisNs1676⁄ℚ] →ₗ[ArtinGaloisNs1676] ArtinGaloisNs1676 :=
  LinearMap.liftBaseChange ArtinGaloisNs1676
      ((Algebra.linearMap ℚ[X] ArtinGaloisNs1676) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] ArtinGaloisNs1676).symm.toLinearMap

private lemma schemes_curves_eq_lem_4024 : matrixLinearDef_196 (KaehlerDifferential.D ℚ ArtinGaloisNs1676 schemesCurvesDef_372) = 1 := by
  rw [matrixLinearDef_196, LinearMap.comp_apply, LinearEquiv.coe_coe, schemes_curves_eq_lem_4034,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev abelianHeightsDef_568 (z : ArtinGaloisNs1676) : Ω[ArtinGaloisNs1676⁄ℚ] :=
  KaehlerDifferential.D ℚ ArtinGaloisNs1676 z

private noncomputable def schemesCurvesDef_202 (z : ArtinGaloisNs1676) : PluriForm ℚ ArtinGaloisNs1676 1 1 :=
  PiTensorProduct.tprod ArtinGaloisNs1676 fun _ => wedgeD ℚ 1 fun _ => z

private lemma schemes_curves_eq_lem_3864 {M N : Type} [AddCommGroup M] [Module ArtinGaloisNs1676 M]
    [AddCommGroup N] [Module ArtinGaloisNs1676 N] (f : MultilinearMap ArtinGaloisNs1676 (fun _ : Fin 1 => M) N)
    (a : ArtinGaloisNs1676) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma schemes_curves_eq_lem_3840 {a b z₁ z₂ : ArtinGaloisNs1676} (h : a • abelianHeightsDef_568 z₁ = b • abelianHeightsDef_568 z₂) :
    a • schemesCurvesDef_202 z₁ = b • schemesCurvesDef_202 z₂ := by
  have key : ∀ (c : ArtinGaloisNs1676) (z : ArtinGaloisNs1676), c • schemesCurvesDef_202 z =
      PiTensorProduct.tprod ArtinGaloisNs1676 fun _ : Fin 1 =>
        exteriorPower.ιMulti ArtinGaloisNs1676 1 fun _ : Fin 1 => c • abelianHeightsDef_568 z := by
    intro c z
    have e1 := schemes_curves_eq_lem_3864
      (exteriorPower.ιMulti ArtinGaloisNs1676 1 (M := Ω[ArtinGaloisNs1676⁄ℚ])).toMultilinearMap c (abelianHeightsDef_568 z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, schemes_curves_eq_lem_3864 (PiTensorProduct.tprod ArtinGaloisNs1676)]
    rfl
  rw [key, key, h]

private noncomputable def schemesCurvesDef_590 : PluriForm ℚ ArtinGaloisNs1676 1 1 →ₗ[ArtinGaloisNs1676] ArtinGaloisNs1676 :=
  matrixLinearDef_196 ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton ArtinGaloisNs1676 Ω[ArtinGaloisNs1676⁄ℚ] Ω[ArtinGaloisNs1676⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma schemes_curves_ne_zero_lem_166 (z : ArtinGaloisNs1676) : schemesCurvesDef_590 (schemesCurvesDef_202 z) = matrixLinearDef_196 (abelianHeightsDef_568 z) := by
  simp [schemesCurvesDef_590, schemesCurvesDef_202, wedgeD, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma schemes_curves_ne_zero_lem_50 {p : ℚ[X]} (hp : p ≠ 0) : aeval schemesCurvesDef_372 p ≠ 0 :=
  fun h => artin_galois_eq_lem_7170 ⟨p, hp, h⟩

private lemma schemes_curves_ne_zero_lem_122 : schemesCurvesDef_372 ≠ 0 := by
  simpa using schemes_curves_ne_zero_lem_50 (X_ne_zero (R := ℚ))

private lemma schemes_curves_ne_zero_lem_54 : schemesCurvesDef_414 ≠ 0 := by
  intro h
  have h' := matrix_linear_eq_lem_9992
  rw [h] at h'
  exact schemes_curves_ne_zero_lem_50 (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma schemes_curves_ne_zero_lem_110 : schemesCurvesDef_414 ^ 2 - 5 ≠ 0 := by
  intro h
  exact schemes_curves_ne_zero_lem_50 (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - matrix_linear_eq_lem_9992)

private lemma schemes_curves_eq_lem_3804 : (2 * schemesCurvesDef_414) • abelianHeightsDef_568 schemesCurvesDef_414 = (5 * schemesCurvesDef_372 ^ 4) • abelianHeightsDef_568 schemesCurvesDef_372 := by
  have h := congrArg (KaehlerDifferential.D ℚ ArtinGaloisNs1676) matrix_linear_eq_lem_9992
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul ArtinGaloisNs1676] using h

private lemma schemes_curves_ne_zero_lem_106 : abelianHeightsDef_568 schemesCurvesDef_414 = (5 * schemesCurvesDef_372 ^ 4 / (2 * schemesCurvesDef_414)) • abelianHeightsDef_568 schemesCurvesDef_372 := by
  have h2 : (2 * schemesCurvesDef_414) ≠ 0 := mul_ne_zero two_ne_zero schemes_curves_ne_zero_lem_54
  calc abelianHeightsDef_568 schemesCurvesDef_414 = (2 * schemesCurvesDef_414)⁻¹ • ((2 * schemesCurvesDef_414) • abelianHeightsDef_568 schemesCurvesDef_414) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [schemes_curves_eq_lem_3804, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def schemesCurvesDef_850 : ArtinGaloisNs1676 := schemesCurvesDef_372 ^ 2 * schemesCurvesDef_414⁻¹

private lemma schemes_curves_eq_lem_608 : abelianHeightsDef_568 schemesCurvesDef_850 = (schemesCurvesDef_372 * (4 - schemesCurvesDef_372 ^ 5) / (2 * schemesCurvesDef_414 ^ 3)) • abelianHeightsDef_568 schemesCurvesDef_372 := by
  have h_step_hyp_46168 : schemesCurvesDef_850 * schemesCurvesDef_414 = schemesCurvesDef_372 ^ 2 := by rw [schemesCurvesDef_850, mul_assoc, inv_mul_cancel₀ schemes_curves_ne_zero_lem_54, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ ArtinGaloisNs1676) h_step_hyp_46168
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc abelianHeightsDef_568 schemesCurvesDef_850 = schemesCurvesDef_414⁻¹ • (schemesCurvesDef_414 • abelianHeightsDef_568 schemesCurvesDef_850) := by rw [smul_smul, inv_mul_cancel₀ schemes_curves_ne_zero_lem_54, one_smul]
    _ = schemesCurvesDef_414⁻¹ • ((2 * schemesCurvesDef_372) • abelianHeightsDef_568 schemesCurvesDef_372 - schemesCurvesDef_850 • abelianHeightsDef_568 schemesCurvesDef_414) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    ArtinGaloisNs1676]
    _ = _ := by
        rw [schemes_curves_ne_zero_lem_106, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [schemesCurvesDef_850]
        field_simp [schemes_curves_ne_zero_lem_54]
        linear_combination (4 * schemesCurvesDef_372) * matrix_linear_eq_lem_9992

private noncomputable def schemesCurvesDef_222 : Fin 2 → PluriForm ℚ ArtinGaloisNs1676 1 1 :=
  ![schemesCurvesDef_414⁻¹ • schemesCurvesDef_202 schemesCurvesDef_372, (schemesCurvesDef_372 * schemesCurvesDef_414⁻¹) • schemesCurvesDef_202 schemesCurvesDef_372]

private lemma schemes_curves_prop_lem_946 {S : Set ArtinGaloisNs1676} {ω : PluriForm ℚ ArtinGaloisNs1676 1 1}
    (c z : ArtinGaloisNs1676) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • schemesCurvesDef_202 z) :
    IsRegularOn ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma schemes_curves_prop_lem_1416 (S : Subalgebra ℚ ArtinGaloisNs1676) (hx : schemesCurvesDef_372 ∈ S) (core_arithmetic_eq_lem_15176 : schemesCurvesDef_414⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set ArtinGaloisNs1676) (schemesCurvesDef_222 i) := by
  fin_cases i
  · exact schemes_curves_prop_lem_946 _ _ core_arithmetic_eq_lem_15176 hx rfl
  · exact schemes_curves_prop_lem_946 _ _ (S.mul_mem hx core_arithmetic_eq_lem_15176) hx rfl

private lemma schemes_curves_prop_lem_1390 (S : Subalgebra ℚ ArtinGaloisNs1676) (hy : schemesCurvesDef_414 ∈ S) (hu : schemesCurvesDef_372⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set ArtinGaloisNs1676) (schemesCurvesDef_222 i) := by
  fin_cases i
  · refine schemes_curves_prop_lem_946 ((2 / 5 : ℚ) • schemesCurvesDef_372⁻¹ ^ 4) schemesCurvesDef_414 (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply schemes_curves_eq_lem_3840
    rw [schemes_curves_ne_zero_lem_106, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [schemes_curves_ne_zero_lem_122, schemes_curves_ne_zero_lem_54]
  · refine schemes_curves_prop_lem_946 ((2 / 5 : ℚ) • schemesCurvesDef_372⁻¹ ^ 3) schemesCurvesDef_414 (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply schemes_curves_eq_lem_3840
    rw [schemes_curves_ne_zero_lem_106, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [schemes_curves_ne_zero_lem_122, schemes_curves_ne_zero_lem_54]

private lemma schemes_curves_eq_lem_2638 : (1 + -schemesCurvesDef_414⁻¹ * schemesCurvesDef_414⁻¹ : ArtinGaloisNs1676) = (schemesCurvesDef_414 ^ 2 - 1) / schemesCurvesDef_414 ^ 2 := by
  field_simp [schemes_curves_ne_zero_lem_54]
  ring

private lemma schemes_curves_eq_lem_342 :
    (1 + ((-5 : ℚ) • schemesCurvesDef_414⁻¹) * schemesCurvesDef_414⁻¹ : ArtinGaloisNs1676) = (schemesCurvesDef_414 ^ 2 - 5) / schemesCurvesDef_414 ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [schemes_curves_ne_zero_lem_54]
  ring

private lemma schemes_curves_ne_zero_lem_94 : schemesCurvesDef_414 ^ 2 - 1 ≠ 0 := by
  rw [matrix_linear_eq_lem_9992, add_sub_cancel_right]
  exact pow_ne_zero _ schemes_curves_ne_zero_lem_122

private lemma schemes_curves_prop_lem_164 (S : Subalgebra ℚ ArtinGaloisNs1676) (ht : schemesCurvesDef_850 ∈ S)
    (ha : (1 + -schemesCurvesDef_414⁻¹ * schemesCurvesDef_414⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • schemesCurvesDef_414⁻¹) * schemesCurvesDef_414⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set ArtinGaloisNs1676) (schemesCurvesDef_222 i) := by
  fin_cases i
  · refine schemes_curves_prop_lem_946
      ((-2 : ℚ) • (schemesCurvesDef_850 ^ 2 * (1 + -schemesCurvesDef_414⁻¹ * schemesCurvesDef_414⁻¹)⁻¹ * (1 + ((-5 : ℚ) • schemesCurvesDef_414⁻¹) * schemesCurvesDef_414⁻¹)⁻¹)) schemesCurvesDef_850
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply schemes_curves_eq_lem_3840
    rw [schemes_curves_eq_lem_608, smul_smul]
    congr 1
    rw [schemes_curves_eq_lem_2638, schemes_curves_eq_lem_342, inv_div, inv_div, Algebra.smul_def, schemesCurvesDef_850]
    simp only [map_neg, map_ofNat]
    field_simp [schemes_curves_ne_zero_lem_122, schemes_curves_ne_zero_lem_54, schemes_curves_ne_zero_lem_94, schemes_curves_ne_zero_lem_110]
    linear_combination (schemesCurvesDef_414 ^ 2 + schemesCurvesDef_372 ^ 5 - 5) * matrix_linear_eq_lem_9992
  · refine schemes_curves_prop_lem_946 ((-2 : ℚ) • (1 + ((-5 : ℚ) • schemesCurvesDef_414⁻¹) * schemesCurvesDef_414⁻¹)⁻¹) schemesCurvesDef_850
      (S.smul_mem hb _) ht ?_
    apply schemes_curves_eq_lem_3840
    rw [schemes_curves_eq_lem_608, smul_smul]
    congr 1
    rw [schemes_curves_eq_lem_342, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [schemes_curves_ne_zero_lem_122, schemes_curves_ne_zero_lem_54, schemes_curves_ne_zero_lem_110]
    linear_combination matrix_linear_eq_lem_9992

private lemma schemes_curves_prop_lem_706 (S : Subalgebra ℚ ArtinGaloisNs1676)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : schemesCurvesDef_372 ∈ S) (hy : schemesCurvesDef_414 ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set ArtinGaloisNs1676) (schemesCurvesDef_222 i) := by
  rcases hloc schemesCurvesDef_414 hy with h | h
  · exact schemes_curves_prop_lem_1416 S hx h i
  · refine schemes_curves_prop_lem_1390 S hy ?_ i
    have e : schemesCurvesDef_372⁻¹ = -schemesCurvesDef_372 ^ 4 * (1 + -schemesCurvesDef_414 * schemesCurvesDef_414)⁻¹ := by
      rw [show (1 + -schemesCurvesDef_414 * schemesCurvesDef_414) = -schemesCurvesDef_372 ^ 5 by linear_combination -matrix_linear_eq_lem_9992]
      field_simp [schemes_curves_ne_zero_lem_122]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : ArtinGaloisNs80 ℚ K)

private def primeDef_108 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)) :
    Subalgebra ℚ K where
  carrier := Y.localRing b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.artin_galois_eq_lem_7100 b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.artin_galois_eq_lem_7100 b).add_mem ((Y.artin_galois_eq_lem_7100 b).mul_mem s₂.2 h₁) ((Y.artin_galois_eq_lem_7100 b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.artin_galois_eq_lem_7100 b).algebraMap_mem r

private lemma schemes_curves_mem_of_prime_lem_16 {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {z : K} (hz : z ∈ Y.artin_galois_eq_lem_7100 b) : z ∈ primeDef_108 Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma schemes_curves_mem_of_prime_lem_10 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ primeDef_108 Y b q :=
  schemes_curves_mem_of_prime_lem_16 Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma schemes_curves_mem_of_prime_lem_14 {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {a : K}
    (ha : a ∈ primeDef_108 Y b q) : a⁻¹ ∈ primeDef_108 Y b q ∨
      ∀ c ∈ primeDef_108 Y b q, (1 + c * a)⁻¹ ∈ primeDef_108 Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.artin_galois_eq_lem_7100 b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', mvpoly_poly_supp_mem_lem_114⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, mvpoly_poly_supp_mem_lem_114⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, mvpoly_poly_supp_mem_lem_114⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.artin_galois_eq_lem_7100 b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.artin_galois_eq_lem_7100 b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.artin_galois_eq_lem_7100 b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma schemes_curves_mem_lem_276 (E : IntermediateField ℚ ArtinGaloisNs1676) (hx : schemesCurvesDef_372 ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) ArtinGaloisNs1676 r ∈ E := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) ArtinGaloisNs1676 (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] ArtinGaloisNs1676]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← schemes_curves_eq_lem_4034, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] ArtinGaloisNs1676]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (matrix_linear_eq_of_mvpoly_poly_lem_444 _)

private lemma matrix_linear_eq_lem_1924 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : ArtinGaloisNs1676), schemesCurvesDef_372, schemesCurvesDef_372 ^ 2, schemesCurvesDef_414]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : ArtinGaloisNs1676), schemesCurvesDef_372, schemesCurvesDef_372 ^ 2, schemesCurvesDef_414])
  have hx : schemesCurvesDef_372 ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : schemesCurvesDef_414 ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact schemes_curves_mem_lem_276 E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def schemesCurvesDef_826 : ArtinGaloisNs80 ℚ ArtinGaloisNs1676 where
  M := 3
  x := ![1, schemesCurvesDef_372, schemesCurvesDef_372 ^ 2, schemesCurvesDef_414]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [schemes_curves_ne_zero_lem_122, schemes_curves_ne_zero_lem_54]
  adjoin_x := matrix_linear_eq_lem_1924

private lemma schemes_curves_prop_of_prime_lem (i : Fin 2) (b : Fin (schemesCurvesDef_826.M + 1))
    (q : PrimeSpectrum (schemesCurvesDef_826.artin_galois_eq_lem_7100 b)) :
    IsRegularOn ℚ 1 1 (schemesCurvesDef_826.localRing b q) (schemesCurvesDef_222 i) := by
  have hloc : ∀ a ∈ primeDef_108 schemesCurvesDef_826 b q, a⁻¹ ∈ primeDef_108 schemesCurvesDef_826 b q ∨
      ∀ c ∈ primeDef_108 schemesCurvesDef_826 b q, (1 + c * a)⁻¹ ∈ primeDef_108 schemesCurvesDef_826 b q :=
    fun a ha => schemes_curves_mem_of_prime_lem_14 schemesCurvesDef_826 ha
  have hg := schemes_curves_mem_of_prime_lem_10 schemesCurvesDef_826 b q
  show IsRegularOn ℚ 1 1 (primeDef_108 schemesCurvesDef_826 b q : Set ArtinGaloisNs1676) _
  set S := primeDef_108 schemesCurvesDef_826 b q
  fin_cases b
  · have h1 : schemesCurvesDef_372 / 1 ∈ S := hg 1
    have h3 : schemesCurvesDef_414 / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact schemes_curves_prop_lem_706 S hloc h1 h3 i
  · have h2 : schemesCurvesDef_372 ^ 2 / schemesCurvesDef_372 ∈ S := hg 2
    have h3 : schemesCurvesDef_414 / schemesCurvesDef_372 ∈ S := hg 3
    have hx : schemesCurvesDef_372 ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ schemes_curves_ne_zero_lem_122] at h2
    have hy : schemesCurvesDef_414 ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ schemes_curves_ne_zero_lem_122] at this
    exact schemes_curves_prop_lem_706 S hloc hx hy i
  · have h0 : 1 / schemesCurvesDef_372 ^ 2 ∈ S := hg 0
    have h3 : schemesCurvesDef_414 / schemesCurvesDef_372 ^ 2 ∈ S := hg 3
    have hx : schemesCurvesDef_372 ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [schemes_curves_ne_zero_lem_122]
      linear_combination -matrix_linear_eq_lem_9992
    have hy : schemesCurvesDef_414 ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 schemes_curves_ne_zero_lem_122)] at this
    exact schemes_curves_prop_lem_706 S hloc hx hy i
  · have h0 : 1 / schemesCurvesDef_414 ∈ S := hg 0
    have h1 : schemesCurvesDef_372 / schemesCurvesDef_414 ∈ S := hg 1
    have h2 : schemesCurvesDef_372 ^ 2 / schemesCurvesDef_414 ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : schemesCurvesDef_372 ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ schemes_curves_ne_zero_lem_54] at this
      exact schemes_curves_prop_lem_706 S hloc hx h i
    · refine schemes_curves_prop_lem_164 S (by rwa [schemesCurvesDef_850, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem schemes_curves_eq_lem_184 : SchemesCurvesStruct288 := by
  refine ⟨ArtinGaloisNs1676, inferInstance, inferInstance, schemesCurvesDef_826,
    ⟨fun _ => schemesCurvesDef_372, schemes_curves_eq_lem_1116⟩, 1, schemesCurvesDef_222, ⟨?_, fun _ => schemesCurvesDef_372,
      schemes_curves_eq_lem_1116.1, ?_⟩, fun i b q => schemes_curves_prop_of_prime_lem i b q⟩
  · intro h
    have h' := congrArg schemesCurvesDef_590 h
    rw [map_zero] at h'
    change schemesCurvesDef_590 (schemesCurvesDef_414⁻¹ • schemesCurvesDef_202 schemesCurvesDef_372) = 0 at h'
    rw [LinearMap.map_smul, schemes_curves_ne_zero_lem_166, schemes_curves_eq_lem_4024, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero schemes_curves_ne_zero_lem_54 h'
  · intro i
    fin_cases i
    show (schemesCurvesDef_372 * schemesCurvesDef_414⁻¹) • schemesCurvesDef_202 schemesCurvesDef_372 = schemesCurvesDef_372 • schemesCurvesDef_414⁻¹ • schemesCurvesDef_202 schemesCurvesDef_372
    rw [smul_smul]

end Arithmetic2.V.SchemeSetting
