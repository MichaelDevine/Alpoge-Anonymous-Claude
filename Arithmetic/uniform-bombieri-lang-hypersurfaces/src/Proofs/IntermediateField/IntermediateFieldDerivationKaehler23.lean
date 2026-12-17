module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open Polynomial

private noncomputable def auxDef_3538 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma poly_eq_lem_55 : auxDef_3538.natDegree = 2 := by
  unfold auxDef_3538; compute_degree!

private lemma poly_lem_96 : auxDef_3538.Monic := by
  unfold auxDef_3538; monicity!

private lemma aux_ne_lem_229 (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have aux_sym_8036 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact aux_sym_8036 (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma aux_lem_2864 : Irreducible auxDef_3538 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [poly_eq_lem_55])
    (by rw [poly_eq_lem_55]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots poly_lem_96.ne_zero, IsRoot, auxDef_3538] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact aux_ne_lem_229 r (sub_eq_zero.mp hr)

private theorem aux_lem_32617 : Fact (Irreducible auxDef_3538) :=
  ⟨aux_lem_2864⟩

attribute [local instance] aux_lem_32617

private abbrev AuxNs3721 : Type := AdjoinRoot auxDef_3538

private theorem aux_lem_8182 : CharZero AuxNs3721 :=
  charZero_of_injective_algebraMap (algebraMap ℚ AuxNs3721).injective

attribute [local instance] aux_lem_8182

private noncomputable def aux_sym_4435 : AuxNs3721 := algebraMap (RatFunc ℚ) AuxNs3721 RatFunc.X

private noncomputable def aux_sym_5154 : AuxNs3721 := AdjoinRoot.root auxDef_3538

private lemma aux_lem_23674 : aux_sym_5154 ^ 2 = aux_sym_4435 ^ 5 + 1 := by
  have h : AdjoinRoot.mk auxDef_3538 (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [aux_sym_5154, aux_sym_4435, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem poly_lem_122 : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] poly_lem_122

private theorem aux_lem_30794 : Module.Finite (RatFunc ℚ) AuxNs3721 :=
  (AdjoinRoot.powerBasis aux_lem_2864.ne_zero).finite

attribute [local instance] aux_lem_30794

private theorem poly_lem_12 : Algebra.IsAlgebraic ℚ[X] AuxNs3721 :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) AuxNs3721

attribute [local instance] poly_lem_12

private theorem poly_lem_132 : FaithfulSMul ℚ[X] AuxNs3721 := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) AuxNs3721]
  exact (algebraMap (RatFunc ℚ) AuxNs3721).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] poly_lem_132

private lemma poly_alg_hom_eq_lem_65 : aux_sym_4435 = algebraMap ℚ[X] AuxNs3721 X := by
  rw [aux_sym_4435, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) AuxNs3721, RatFunc.algebraMap_X]

private lemma aux_lem_9214 : IsTranscendenceBasis ℚ fun _ : Fin 1 => aux_sym_4435 := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := AuxNs3721)
  convert h using 1
  funext i
  simp [poly_alg_hom_eq_lem_65]

private lemma aux_lem_22938 : Transcendental ℚ aux_sym_4435 :=
  (algebraicIndependent_unique_type_iff.mp aux_lem_9214.1 :)

private theorem poly_lem_84 : Algebra.FormallyEtale ℚ[X] AuxNs3721 :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) AuxNs3721 :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) AuxNs3721

attribute [local instance] poly_lem_84

private noncomputable def aux_sym_1376 : Ω[AuxNs3721⁄ℚ] →ₗ[AuxNs3721] AuxNs3721 :=
  LinearMap.liftBaseChange AuxNs3721
      ((Algebra.linearMap ℚ[X] AuxNs3721) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] AuxNs3721).symm.toLinearMap

private lemma kaehler_eq_lem_17 : aux_sym_1376 (KaehlerDifferential.D ℚ AuxNs3721 aux_sym_4435) = 1 := by
  rw [aux_sym_1376, LinearMap.comp_apply, LinearEquiv.coe_coe, poly_alg_hom_eq_lem_65,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev aux_sym_7216 (z : AuxNs3721) : Ω[AuxNs3721⁄ℚ] :=
  KaehlerDifferential.D ℚ AuxNs3721 z

private noncomputable def auxDef_3085 (z : AuxNs3721) : PluriFormInternal ℚ AuxNs3721 1 1 :=
  PiTensorProduct.tprod AuxNs3721 fun _ => wedgeD_2 ℚ 1 fun _ => z

private lemma aux_eq_lem_15714 {M N : Type} [AddCommGroup M] [Module AuxNs3721 M]
    [AddCommGroup N] [Module AuxNs3721 N] (f : MultilinearMap AuxNs3721 (fun _ : Fin 1 => M) N)
    (a : AuxNs3721) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma aux_eq_lem_15591 {a b z₁ z₂ : AuxNs3721} (h : a • aux_sym_7216 z₁ = b • aux_sym_7216 z₂) :
    a • auxDef_3085 z₁ = b • auxDef_3085 z₂ := by
  have key : ∀ (c : AuxNs3721) (z : AuxNs3721), c • auxDef_3085 z =
      PiTensorProduct.tprod AuxNs3721 fun _ : Fin 1 =>
        exteriorPower.ιMulti AuxNs3721 1 fun _ : Fin 1 => c • aux_sym_7216 z := by
    intro c z
    have e1 := aux_eq_lem_15714
      (exteriorPower.ιMulti AuxNs3721 1 (M := Ω[AuxNs3721⁄ℚ])).toMultilinearMap c (aux_sym_7216 z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, aux_eq_lem_15714 (PiTensorProduct.tprod AuxNs3721)]
    rfl
  rw [key, key, h]

private noncomputable def linearMapDef_90 : PluriFormInternal ℚ AuxNs3721 1 1 →ₗ[AuxNs3721] AuxNs3721 :=
  aux_sym_1376 ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton AuxNs3721 Ω[AuxNs3721⁄ℚ] Ω[AuxNs3721⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma aux_eq_lem_14486 (z : AuxNs3721) : linearMapDef_90 (auxDef_3085 z) = aux_sym_1376 (aux_sym_7216 z) := by
  simp [linearMapDef_90, auxDef_3085, wedgeD_2, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma aeval_ne_zero_of_poly_lem {p : ℚ[X]} (hp : p ≠ 0) : aeval aux_sym_4435 p ≠ 0 :=
  fun h => aux_lem_22938 ⟨p, hp, h⟩

private lemma aux_ne_zero_lem_747 : aux_sym_4435 ≠ 0 := by
  simpa using aeval_ne_zero_of_poly_lem (X_ne_zero (R := ℚ))

private lemma aux_ne_zero_lem_271 : aux_sym_5154 ≠ 0 := by
  intro h
  have h' := aux_lem_23674
  rw [h] at h'
  exact aeval_ne_zero_of_poly_lem (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma aux_ne_zero_lem_660 : aux_sym_5154 ^ 2 - 5 ≠ 0 := by
  intro h
  exact aeval_ne_zero_of_poly_lem (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - aux_lem_23674)

private lemma aux_eq_lem_15488 : (2 * aux_sym_5154) • aux_sym_7216 aux_sym_5154 = (5 * aux_sym_4435 ^ 4) • aux_sym_7216 aux_sym_4435 := by
  have h := congrArg (KaehlerDifferential.D ℚ AuxNs3721) aux_lem_23674
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul AuxNs3721] using h

private lemma aux_eq_lem_8284 : aux_sym_7216 aux_sym_5154 = (5 * aux_sym_4435 ^ 4 / (2 * aux_sym_5154)) • aux_sym_7216 aux_sym_4435 := by
  have h2 : (2 * aux_sym_5154) ≠ 0 := mul_ne_zero two_ne_zero aux_ne_zero_lem_271
  calc aux_sym_7216 aux_sym_5154 = (2 * aux_sym_5154)⁻¹ • ((2 * aux_sym_5154) • aux_sym_7216 aux_sym_5154) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [aux_eq_lem_15488, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def aux_sym_10772 : AuxNs3721 := aux_sym_4435 ^ 2 * aux_sym_5154⁻¹

private lemma aux_eq_lem_2698 : aux_sym_7216 aux_sym_10772 = (aux_sym_4435 * (4 - aux_sym_4435 ^ 5) / (2 * aux_sym_5154 ^ 3)) • aux_sym_7216 aux_sym_4435 := by
  have h_step_40749 : aux_sym_10772 * aux_sym_5154 = aux_sym_4435 ^ 2 := by rw [aux_sym_10772, mul_assoc, inv_mul_cancel₀ aux_ne_zero_lem_271, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ AuxNs3721) h_step_40749
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc aux_sym_7216 aux_sym_10772 = aux_sym_5154⁻¹ • (aux_sym_5154 • aux_sym_7216 aux_sym_10772) := by rw [smul_smul, inv_mul_cancel₀ aux_ne_zero_lem_271, one_smul]
    _ = aux_sym_5154⁻¹ • ((2 * aux_sym_4435) • aux_sym_7216 aux_sym_4435 - aux_sym_10772 • aux_sym_7216 aux_sym_5154) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    AuxNs3721]
    _ = _ := by
        rw [aux_eq_lem_8284, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [aux_sym_10772]
        field_simp [aux_ne_zero_lem_271]
        linear_combination (4 * aux_sym_4435) * aux_lem_23674

private noncomputable def auxDef_3534 : Fin 2 → PluriFormInternal ℚ AuxNs3721 1 1 :=
  ![aux_sym_5154⁻¹ • auxDef_3085 aux_sym_4435, (aux_sym_4435 * aux_sym_5154⁻¹) • auxDef_3085 aux_sym_4435]

private lemma aux_lem_19250 {S : Set AuxNs3721} {ω : PluriFormInternal ℚ AuxNs3721 1 1}
    (c z : AuxNs3721) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • auxDef_3085 z) :
    auxDef_11757 ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma of_subalgebra_lem_48 (S : Subalgebra ℚ AuxNs3721) (hx : aux_sym_4435 ∈ S) (aux_sym_6589 : aux_sym_5154⁻¹ ∈ S)
    (i : Fin 2) : auxDef_11757 ℚ 1 1 (S : Set AuxNs3721) (auxDef_3534 i) := by
  fin_cases i
  · exact aux_lem_19250 _ _ aux_sym_6589 hx rfl
  · exact aux_lem_19250 _ _ (S.mul_mem hx aux_sym_6589) hx rfl

private lemma of_subalgebra_lem_47 (S : Subalgebra ℚ AuxNs3721) (hy : aux_sym_5154 ∈ S) (hu : aux_sym_4435⁻¹ ∈ S)
    (i : Fin 2) : auxDef_11757 ℚ 1 1 (S : Set AuxNs3721) (auxDef_3534 i) := by
  fin_cases i
  · refine aux_lem_19250 ((2 / 5 : ℚ) • aux_sym_4435⁻¹ ^ 4) aux_sym_5154 (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply aux_eq_lem_15591
    rw [aux_eq_lem_8284, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [aux_ne_zero_lem_747, aux_ne_zero_lem_271]
  · refine aux_lem_19250 ((2 / 5 : ℚ) • aux_sym_4435⁻¹ ^ 3) aux_sym_5154 (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply aux_eq_lem_15591
    rw [aux_eq_lem_8284, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [aux_ne_zero_lem_747, aux_ne_zero_lem_271]

private lemma aux_eq_lem_10741 : (1 + -aux_sym_5154⁻¹ * aux_sym_5154⁻¹ : AuxNs3721) = (aux_sym_5154 ^ 2 - 1) / aux_sym_5154 ^ 2 := by
  field_simp [aux_ne_zero_lem_271]
  ring

private lemma aux_eq_lem_1445 :
    (1 + ((-5 : ℚ) • aux_sym_5154⁻¹) * aux_sym_5154⁻¹ : AuxNs3721) = (aux_sym_5154 ^ 2 - 5) / aux_sym_5154 ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [aux_ne_zero_lem_271]
  ring

private lemma aux_ne_zero_lem_552 : aux_sym_5154 ^ 2 - 1 ≠ 0 := by
  rw [aux_lem_23674, add_sub_cancel_right]
  exact pow_ne_zero _ aux_ne_zero_lem_747

private lemma of_subalgebra_lem_9 (S : Subalgebra ℚ AuxNs3721) (ht : aux_sym_10772 ∈ S)
    (ha : (1 + -aux_sym_5154⁻¹ * aux_sym_5154⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • aux_sym_5154⁻¹) * aux_sym_5154⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : auxDef_11757 ℚ 1 1 (S : Set AuxNs3721) (auxDef_3534 i) := by
  fin_cases i
  · refine aux_lem_19250
      ((-2 : ℚ) • (aux_sym_10772 ^ 2 * (1 + -aux_sym_5154⁻¹ * aux_sym_5154⁻¹)⁻¹ * (1 + ((-5 : ℚ) • aux_sym_5154⁻¹) * aux_sym_5154⁻¹)⁻¹)) aux_sym_10772
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply aux_eq_lem_15591
    rw [aux_eq_lem_2698, smul_smul]
    congr 1
    rw [aux_eq_lem_10741, aux_eq_lem_1445, inv_div, inv_div, Algebra.smul_def, aux_sym_10772]
    simp only [map_neg, map_ofNat]
    field_simp [aux_ne_zero_lem_747, aux_ne_zero_lem_271, aux_ne_zero_lem_552, aux_ne_zero_lem_660]
    linear_combination (aux_sym_5154 ^ 2 + aux_sym_4435 ^ 5 - 5) * aux_lem_23674
  · refine aux_lem_19250 ((-2 : ℚ) • (1 + ((-5 : ℚ) • aux_sym_5154⁻¹) * aux_sym_5154⁻¹)⁻¹) aux_sym_10772
      (S.smul_mem hb _) ht ?_
    apply aux_eq_lem_15591
    rw [aux_eq_lem_2698, smul_smul]
    congr 1
    rw [aux_eq_lem_1445, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [aux_ne_zero_lem_747, aux_ne_zero_lem_271, aux_ne_zero_lem_660]
    linear_combination aux_lem_23674

private lemma of_subalgebra_lem_35 (S : Subalgebra ℚ AuxNs3721)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : aux_sym_4435 ∈ S) (hy : aux_sym_5154 ∈ S)
    (i : Fin 2) : auxDef_11757 ℚ 1 1 (S : Set AuxNs3721) (auxDef_3534 i) := by
  rcases hloc aux_sym_5154 hy with h | h
  · exact of_subalgebra_lem_48 S hx h i
  · refine of_subalgebra_lem_47 S hy ?_ i
    have e : aux_sym_4435⁻¹ = -aux_sym_4435 ^ 4 * (1 + -aux_sym_5154 * aux_sym_5154)⁻¹ := by
      rw [show (1 + -aux_sym_5154 * aux_sym_5154) = -aux_sym_4435 ^ 5 by linear_combination -aux_lem_23674]
      field_simp [aux_ne_zero_lem_747]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : AuxNs400 ℚ K)

private def idealSubalgebraDef_3 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b)) :
    Subalgebra ℚ K where
  carrier := Y.aux_sym_5398 b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.aux_sym_7565 b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.aux_sym_7565 b).add_mem ((Y.aux_sym_7565 b).mul_mem s₂.2 h₁) ((Y.aux_sym_7565 b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.aux_sym_7565 b).algebraMap_mem r

private lemma aux_mem_lem_2000 {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.aux_sym_7565 b)} {z : K} (hz : z ∈ Y.aux_sym_7565 b) : z ∈ idealSubalgebraDef_3 Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma aux_mem_lem_1502 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ idealSubalgebraDef_3 Y b q :=
  aux_mem_lem_2000 Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma aux_mem_lem_1579 {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.aux_sym_7565 b)} {a : K}
    (ha : a ∈ idealSubalgebraDef_3 Y b q) : a⁻¹ ∈ idealSubalgebraDef_3 Y b q ∨
      ∀ c ∈ idealSubalgebraDef_3 Y b q, (1 + c * a)⁻¹ ∈ idealSubalgebraDef_3 Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.aux_sym_7565 b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', aux_sym_9897⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, aux_sym_9897⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, aux_sym_9897⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.aux_sym_7565 b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.aux_sym_7565 b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.aux_sym_7565 b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma alg_hom_mem_of_intermediate_field_lem (E : IntermediateField ℚ AuxNs3721) (hx : aux_sym_4435 ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) AuxNs3721 r ∈ E := by
  have aux_sym_8159 : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) AuxNs3721 (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] AuxNs3721]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← poly_alg_hom_eq_lem_65, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] AuxNs3721]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (aux_sym_8159 _) (aux_sym_8159 _)

private lemma intermediate_field_eq_lem_6 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : AuxNs3721), aux_sym_4435, aux_sym_4435 ^ 2, aux_sym_5154]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : AuxNs3721), aux_sym_4435, aux_sym_4435 ^ 2, aux_sym_5154])
  have hx : aux_sym_4435 ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : aux_sym_5154 ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact alg_hom_mem_of_intermediate_field_lem E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def aux_decl_997 : AuxNs400 ℚ AuxNs3721 where
  M := 3
  x := ![1, aux_sym_4435, aux_sym_4435 ^ 2, aux_sym_5154]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [aux_ne_zero_lem_747, aux_ne_zero_lem_271]
  intermediate_field_fld_3 := intermediate_field_eq_lem_6

private lemma aux_lem_17784 (i : Fin 2) (b : Fin (aux_decl_997.M + 1))
    (q : PrimeSpectrum (aux_decl_997.aux_sym_7565 b)) :
    auxDef_11757 ℚ 1 1 (aux_decl_997.aux_sym_5398 b q) (auxDef_3534 i) := by
  have hloc : ∀ a ∈ idealSubalgebraDef_3 aux_decl_997 b q, a⁻¹ ∈ idealSubalgebraDef_3 aux_decl_997 b q ∨
      ∀ c ∈ idealSubalgebraDef_3 aux_decl_997 b q, (1 + c * a)⁻¹ ∈ idealSubalgebraDef_3 aux_decl_997 b q :=
    fun a ha => aux_mem_lem_1579 aux_decl_997 ha
  have hg := aux_mem_lem_1502 aux_decl_997 b q
  show auxDef_11757 ℚ 1 1 (idealSubalgebraDef_3 aux_decl_997 b q : Set AuxNs3721) _
  set S := idealSubalgebraDef_3 aux_decl_997 b q
  fin_cases b
  · have h1 : aux_sym_4435 / 1 ∈ S := hg 1
    have h3 : aux_sym_5154 / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact of_subalgebra_lem_35 S hloc h1 h3 i
  · have h2 : aux_sym_4435 ^ 2 / aux_sym_4435 ∈ S := hg 2
    have h3 : aux_sym_5154 / aux_sym_4435 ∈ S := hg 3
    have hx : aux_sym_4435 ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ aux_ne_zero_lem_747] at h2
    have hy : aux_sym_5154 ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ aux_ne_zero_lem_747] at this
    exact of_subalgebra_lem_35 S hloc hx hy i
  · have h0 : 1 / aux_sym_4435 ^ 2 ∈ S := hg 0
    have h3 : aux_sym_5154 / aux_sym_4435 ^ 2 ∈ S := hg 3
    have hx : aux_sym_4435 ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [aux_ne_zero_lem_747]
      linear_combination -aux_lem_23674
    have hy : aux_sym_5154 ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 aux_ne_zero_lem_747)] at this
    exact of_subalgebra_lem_35 S hloc hx hy i
  · have h0 : 1 / aux_sym_5154 ∈ S := hg 0
    have h1 : aux_sym_4435 / aux_sym_5154 ∈ S := hg 1
    have h2 : aux_sym_4435 ^ 2 / aux_sym_5154 ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : aux_sym_4435 ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ aux_ne_zero_lem_271] at this
      exact of_subalgebra_lem_35 S hloc hx h i
    · refine of_subalgebra_lem_9 S (by rwa [aux_sym_10772, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem aux_lem_1729 : auxDef_13801 := by
  refine ⟨AuxNs3721, inferInstance, inferInstance, aux_decl_997,
    ⟨fun _ => aux_sym_4435, aux_lem_9214⟩, 1, auxDef_3534, ⟨?_, fun _ => aux_sym_4435,
      aux_lem_9214.1, ?_⟩, fun i b q => aux_lem_17784 i b q⟩
  · intro h
    have h' := congrArg linearMapDef_90 h
    rw [map_zero] at h'
    change linearMapDef_90 (aux_sym_5154⁻¹ • auxDef_3085 aux_sym_4435) = 0 at h'
    rw [LinearMap.map_smul, aux_eq_lem_14486, kaehler_eq_lem_17, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero aux_ne_zero_lem_271 h'
  · intro i
    fin_cases i
    show (aux_sym_4435 * aux_sym_5154⁻¹) • auxDef_3085 aux_sym_4435 = aux_sym_4435 • aux_sym_5154⁻¹ • auxDef_3085 aux_sym_4435
    rw [smul_smul]

end aux_sym_5167.V.aux_sym_956
