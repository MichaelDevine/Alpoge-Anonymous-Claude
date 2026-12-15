import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2110

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem submodule_mem_lem_6 {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem artin_galois_eq_lem_3922 (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem artin_galois_eq_lem_6874 (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem deriv_eq_zero_of_mvpoly_poly_lem {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := submodule_mem_lem_6 ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have coeff_ne_zero_of_val_lem : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd coeff_ne_zero_of_val_lem
  rw [artin_galois_eq_lem_6874]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ coeff_ne_zero_of_val_lem]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ coeff_ne_zero_of_val_lem]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem abs_mem_lem {t f : K} : f ∈ convex_measure_eq_lem_122 k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem artin_galois_mem_lem_464 (t : K) : t ∈ convex_measure_eq_lem_122 k t :=
  abs_mem_lem.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def polyDef_2 {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem poly_eq_lem {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem poly_eq_lem_170 {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [artin_galois_eq_lem_3922, eval₂_map, poly_eq_lem, aeval_def]

theorem val_iff_lem_128 (submodule_eq_lem_354 : IsFinrankSubmoduleValIffPred) (matrix_linear_mem_lem_1994 : ValAbsStruct8) (gen : AbelianHeightsNs20) (jac : IsFinrankDerivNatDegIffPred)
    [PerfectField k] (hK : IsArtinGaloisExistsPred16 k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : IsDerivCoeffExistsPred2 k t)
    (W : ValuationSubring K) (hW : Over k W) (h_step_hyp_30354 : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ convex_measure_eq_lem_122 k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ convex_measure_eq_lem_122 k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ formsOn k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have h_eq_hyp_1170 := submodule_eq_lem_354 k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_eq_hyp_1170.1
  have hsep := ht.2
  have h_mem_hyp_3230 : (convex_measure_eq_lem_122 k t : Set K) ⊆ W := (h_eq_hyp_1170.2.1 W hW).2 h_step_hyp_30354
  have h_eq_hyp_9384 := matrix_linear_mem_lem_1994 K (convex_measure_eq_lem_122 k t).toSubring hB.val_fld_3698 hB.fraction
  obtain ⟨x, hxB, u, hu, core_arithmetic_eq_lem_15176, combinatoricsGraphDef_132⟩ := gen k K hK t W ht hW h_step_hyp_30354
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := abs_mem_lem.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ convex_measure_eq_lem_122 k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact artin_galois_mem_lem_464 z
    · exact hxB
  have h_eq_hyp_1800 : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic h_eq_hyp_1800]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have h_step_hyp_18522 : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := convex_measure_eq_lem_122 k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
    have e : (algebraMap (convex_measure_eq_lem_122 k t) K a) / (algebraMap (convex_measure_eq_lem_122 k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (combinatoricsGraphDef_132 _ a.2)) (hsub _ (combinatoricsGraphDef_132 _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_eq_hyp_1800, h_step_hyp_18522, top_toSubalgebra]
  have := submodule_mem_lem_6 ht.1
  have IsPolyCoeffNatDegLePred6 : (polyDef_2 ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [polyDef_2, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← h_step_hyp_18522,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, h_eq_hyp_5226, h_exp_le_hyp_16, h_mem_hyp_4048⟩ := (h_eq_hyp_9384.2.2 W h_mem_hyp_3230).1 y hy
    refine ⟨u * (u * c), mul_mem hu (combinatoricsGraphDef_132 c h_eq_hyp_5226), by simp [core_arithmetic_eq_lem_15176, h_exp_le_hyp_16], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (combinatoricsGraphDef_132 _ h_mem_hyp_4048)
  have hj := jac k K hK t x W (polyDef_2 ht.1 x) ht hW h_step_hyp_30354 (h_mem_hyp_3230 hxB) ((minpoly.monic hxi).map _) IsPolyCoeffNatDegLePred6
    (by rw [polyDef_2, poly_eq_lem_170, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, core_arithmetic_eq_lem_15176, combinatoricsGraphDef_132, hle,
    fun s => ?_, deriv_eq_zero_of_mvpoly_poly_lem ht.1 hxi htop⟩
  rw [hj, polyDef_2, derivative_map, poly_eq_lem_170]

theorem matrix_linear_prop_lem_2282 (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at core_arithmetic_eq_lem_15176
  have matrix_eq_zero_lem_168 : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact coeff_ne_zero_of_val_lem (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, h_step_hyp_26212, hf1⟩ := SetLike.not_le_iff_exists.1 matrix_eq_zero_lem_168
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 h_step_hyp_26212 _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have h_step_hyp_42952 : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at h_step_hyp_42952 ⊢
  rwa [map_mul, core_arithmetic_eq_lem_15176, mul_one] at h_step_hyp_42952

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2320 := by
  intro _ sep submodule_eq_lem_354 matrix_linear_mem_lem_1994 gen jac k K _ _ _ _ hK t s ht
  have h_eq_hyp_1170 := submodule_eq_lem_354 k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_eq_hyp_1170.1
  have := hB.val_fld_3698
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have h_eq_hyp_9384 := matrix_linear_mem_lem_1994 K (convex_measure_eq_lem_122 k t).toSubring hB.val_fld_3698 hB.fraction
  have h_mem_hyp_3230 : ∀ W : ValuationSubring K, (convex_measure_eq_lem_122 k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (artin_galois_mem_lem_464 t)⟩
  constructor
  · intro hs W hW h_step_hyp_30354
    obtain ⟨x, d, u, -, -, -, hle, sumDef_264, h_deriv_eq_hyp_6⟩ := val_iff_lem_128 submodule_eq_lem_354 matrix_linear_mem_lem_1994 gen jac hK ht W hW h_step_hyp_30354
    rw [sumDef_264]
    exact (h_eq_hyp_1170.2.1 W hW).2 h_step_hyp_30354 (hle ((h_deriv_eq_hyp_6 s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (convex_measure_eq_lem_122 k t) :=
      { carrier := {b | ∀ f ∈ convex_measure_eq_lem_122 k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine matrix_linear_prop_lem_2282 (convex_measure_eq_lem_122 k t) (fun f hf => h_eq_hyp_9384.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨h_mem_hyp_1310, h_step_hyp_30354⟩ := h_mem_hyp_3230 W hW
      obtain ⟨x, d, u, hu, core_arithmetic_eq_lem_15176, combinatoricsGraphDef_132, hle, sumDef_264, h_deriv_eq_hyp_6⟩ := val_iff_lem_128 submodule_eq_lem_354 matrix_linear_mem_lem_1994 gen jac hK ht W h_mem_hyp_1310 h_step_hyp_30354
      obtain ⟨c, h_eq_hyp_5226, h_exp_le_hyp_16, hc⟩ := (h_eq_hyp_9384.2.2 W hW).1 _ ((sumDef_264 s).1 (h W h_mem_hyp_1310 h_step_hyp_30354))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact combinatoricsGraphDef_132 _ hc
      have h2 := (h_deriv_eq_hyp_6 (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) h_eq_hyp_5226⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (combinatoricsGraphDef_132 f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [core_arithmetic_eq_lem_15176, h_exp_le_hyp_16]
    intro f hf
    have h1 : (1 : convex_measure_eq_lem_122 k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end ArtinGaloisNs2110

theorem ArtinGaloisNs2110 : IsCoreArithmeticEqPred2320 := ArtinGaloisNs2110.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve
