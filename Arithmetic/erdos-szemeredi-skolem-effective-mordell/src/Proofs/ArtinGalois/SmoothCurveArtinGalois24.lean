import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs1384

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_lem_24 {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem prime_spectrum_abs_mem_lem {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem conductor_2 {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (h_mem_hyp_3230 : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, h_step_hyp_59588, hN⟩ := prime_spectrum_abs_mem_lem hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (h_step_hyp_59588.map _) hle
  have val_fld_3716 : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (h_mem_hyp_3230 _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_fld_3716 c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_fld_3716 d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem witt_subspace_prop_lem_2 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem val_iff_lem_102 {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem val_iff_lem_52 {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem val_exists_lem_96 {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem ideal_exists_of_prime_lem (h_step_hyp_3012 : IsFinrankSubmoduleValIffPred) (h_step_hyp_27448 : ValAbsStruct8) (hPa : CoreArithmeticNs2976) (hPl : WittSubspaceNs360)
    (h_step_hyp_31830 : IsArtinGaloisExistsPred16 k K) (t : K) (W : ValuationSubring K) (ht : IsDerivCoeffExistsPred2 k t)
    (hW : Over k W) (h_step_hyp_30354 : t ∈ W) (h_ne_hyp_326 : W ≠ ⊤) :
    ∃ x ∈ convex_measure_eq_lem_122 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ convex_measure_eq_lem_122 k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := convex_measure_eq_lem_122 k t with h_step_hyp_21066
  obtain ⟨⟨h_step_hyp_49488, -, -⟩, polynomial_rings_eq_lem_148, -⟩ := h_step_hyp_3012 k K h_step_hyp_31830 t ht.1
  have h_mem_hyp_3230 : ∀ b ∈ B, b ∈ W := fun b hb => (polynomial_rings_eq_lem_148 W hW).2 h_step_hyp_30354 hb
  have : Algebra.FiniteType k B := h_step_hyp_49488.finiteType
  have : IsDedekindDomain B := h_step_hyp_49488.val_fld_3698
  obtain ⟨h_step_hyp_4650, h_step_hyp_53014, h_step_hyp_4478⟩ := h_step_hyp_27448 K B.toSubring h_step_hyp_49488.val_fld_3698 h_step_hyp_49488.fraction
  have h_step_hyp_6864 : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => h_step_hyp_4650 B.toSubring le_rfl f h
  have h_subset_hyp_154 : (B.toSubring : Set K) ⊆ W := fun b hb => h_mem_hyp_3230 b hb
  have : IsDiscreteValuationRing W := (((hPl k K h_step_hyp_31830).2.2.2 W hW).1 h_ne_hyp_326).1
  obtain ⟨ϖ, h_mem_hyp_1002, h_ne_zero_hyp_1776, h_step_hyp_49914, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨h_eq_hyp_8246, nat_deg_lt_fld_2⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer h_eq_hyp_8246).1 nat_deg_lt_fld_2
    obtain ⟨s, hs, artin_galois_eq_lem_4258, h_val_hyp_226⟩ := (h_step_hyp_4478 W h_subset_hyp_154).1 (h_eq_hyp_8246 : K) h_eq_hyp_8246.2
    have hs0 : s ≠ 0 := val_exists_lem_96 artin_galois_eq_lem_4258
    have h_ne_zero_hyp_1608 : (h_eq_hyp_8246 : K) ≠ 0 := fun h => nat_deg_lt_fld_2.ne_zero (Subtype.ext h)
    refine ⟨s * h_eq_hyp_8246, h_val_hyp_226, mul_ne_zero hs0 h_ne_zero_hyp_1608, ?_, fun f hf => ?_⟩
    · rw [map_mul, artin_galois_eq_lem_4258, one_mul]
      exact (W.valuation_lt_one_iff h_eq_hyp_8246).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have h_mem_hyp_3396 : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, h_mem_hyp_3396⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, artin_galois_eq_lem_4258, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * h_eq_hyp_8246 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have h_step_hyp_4876 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => h_mem_hyp_3230 b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have h_step_hyp_6564 : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have h_step_hyp_44898 : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, h_mem_hyp_1002⟩ : B) ∈ Q := (h_step_hyp_6564 _).2 h_step_hyp_49914
    rw [h, Ideal.mem_bot] at this
    exact h_ne_zero_hyp_1776 (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have artin_galois_eq_lem_782 : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, h_step_hyp_39860, h_ne_zero_hyp_1460⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [h_step_hyp_39860]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with h_step_hyp_50890
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) h_ne_zero_hyp_1460
  have h_step_hyp_10508 : aeval α g = 0 := minpoly.aeval k α
  have h_step_hyp_23630 : t ∈ B := by
    rw [h_step_hyp_21066, convex_measure_eq_lem_122, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set matrix_linear_le_lem_412 : B := ⟨t, h_step_hyp_23630⟩
  set h_step_hyp_11246 := minpoly k (Ideal.Quotient.mk Q matrix_linear_le_lem_412)
  set h_step_hyp_58620 : K := aeval t h_step_hyp_11246 with h_step_hyp_27942
  have h_mem_hyp_4272 : h_step_hyp_58620 ∈ B := by
    rw [h_step_hyp_27942, show t = (matrix_linear_le_lem_412 : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval matrix_linear_le_lem_412 h_step_hyp_11246).2
  have h_val_lt_hyp_42 : W.valuation h_step_hyp_58620 < 1 := by
    have : aeval matrix_linear_le_lem_412 h_step_hyp_11246 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, artin_galois_eq_lem_782]
      exact minpoly.aeval k _
    rw [h_step_hyp_6564, aeval_subalgebra_coe] at this
    exact this
  have h_ne_zero_hyp_758 : h_step_hyp_58620 ≠ 0 := fun h0 =>
    ht.1 ⟨h_step_hyp_11246, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have h_step_hyp_38166 : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (h_mem_hyp_3230 b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, h_step_hyp_37464, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set h_step_hyp_19444 : B := ⟨ϖ, h_mem_hyp_1002⟩
    have h_mem_hyp_584 : h_step_hyp_19444 ∈ Q := (h_step_hyp_6564 _).2 h_step_hyp_49914
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + h_step_hyp_19444) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 h_mem_hyp_584, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 h_step_hyp_19444
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (h_step_hyp_38166 _ c.2)
    have diff_deriv_eq_lem_12 : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (witt_subspace_prop_lem_2 (by simpa using h_ne_zero_hyp_1776) hle) h_step_hyp_49914
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((h_step_hyp_6564 _).2 (by rwa [hcoe]))
    rw [artin_galois_eq_lem_782, hx0] at this
    exact hsep.aeval_derivative_ne_zero h_step_hyp_10508 this

  have h_ideal_norm_ideal_eq_hyp_4 : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → h_step_hyp_58620 ∈ P := fun P hP => hP h_mem_hyp_4272
  set S : Finset (ValuationSubring K) := (h_step_hyp_53014 h_step_hyp_58620⁻¹).toFinset with h_step_hyp_43226
  have h_iff_hyp_16 : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation h_step_hyp_58620 < 1 := by
    intro P
    rw [h_step_hyp_43226, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, val_iff_lem_52 h_ne_zero_hyp_758]
  have h_step_hyp_20798 : W ∈ S := (h_iff_hyp_16 W).2 ⟨h_subset_hyp_154, h_val_lt_hyp_42⟩
  have h_ne_zero_hyp_1992 : h_step_hyp_58620 ^ 2 ≠ 0 := pow_ne_zero 2 h_ne_zero_hyp_758
  obtain ⟨x, hxS, h_eq_hyp_5250⟩ := hPa K B.toSubring h_step_hyp_49488.val_fld_3698 h_step_hyp_49488.fraction S
    (fun P => if P = W then (x1 : K) else 0) (h_step_hyp_58620 ^ 2)⁻¹ (fun P hP => ((h_iff_hyp_16 P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = h_step_hyp_58620 ^ 2 * ((h_step_hyp_58620 ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := h_step_hyp_6864 x fun P hP => by
    by_cases h_step_hyp_36616 : P ∈ S
    · have h_supp_mem_hyp_66 : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem h_supp_mem_hyp_66 (mul_mem (pow_mem (h_ideal_norm_ideal_eq_hyp_4 P hP) 2) (hxS P h_step_hyp_36616))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact h_eq_hyp_5250 P h_step_hyp_36616 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W h_step_hyp_20798
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (h_step_hyp_4876 _ h_val_lt_hyp_42) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P h_step_hyp_36616 h_step_hyp_48220
    have h1 := hxS P h_step_hyp_36616
    rw [if_neg h_step_hyp_48220, sub_zero] at h1
    have : x = h_step_hyp_58620 ^ 2 * ((h_step_hyp_58620 ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((h_iff_hyp_16 P).1 h_step_hyp_36616).2 two_ne_zero)
  set h_mem_hyp_2718 : B := ⟨x, hxB⟩
  have h_val_lt_hyp : W.valuation ϖ ^ 2 < 1 := pow_lt_one' h_step_hyp_49914 two_ne_zero
  have h_analytic_hyp : Ideal.Quotient.mk Q h_mem_hyp_2718 = α := by
    rw [← h_step_hyp_37464, Ideal.Quotient.eq, h_step_hyp_6564]
    exact lt_of_le_of_lt hxW h_val_lt_hyp

  have h_eq_hyp_5226 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (h_mem_hyp_2718 : K) from rfl, ← hcoe]
    exact (aeval h_mem_hyp_2718 p).2
  obtain ⟨hx, h_step_hyp_6264⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have h_mem_hyp_602 : hx ∈ B := h_step_hyp_6264 ▸ h_eq_hyp_5226 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub h_mem_hyp_2718 x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [h_step_hyp_6264, show x = (h_mem_hyp_2718 : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (h_step_hyp_38166 _ d.2)) hxW
  have h_val_lt_hyp_8 : W.valuation hx < 1 := by
    have : aeval h_mem_hyp_2718 g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, artin_galois_eq_lem_782, h_analytic_hyp, h_step_hyp_10508]
    rw [h_step_hyp_6564, hcoe] at this
    rwa [h_step_hyp_6264]
  have h_val_le_hyp_30 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have h_ne_zero_hyp_1458 : hx ≠ 0 := fun h0 => h_val_le_hyp_30 (by rw [h0, map_zero]; exact zero_le')
  have h_step_hyp_23862 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx h_val_lt_hyp_8
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => h_val_le_hyp_30 ?_)
      obtain ⟨w', hw', h_mem_hyp_3690⟩ := hϖ w hlt
      rw [hwe, h_mem_hyp_3690, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact h_step_hyp_4876 f hf
  have h_step_hyp_41714 : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P h_step_hyp_36616 h_step_hyp_48220
    have hP := ((h_iff_hyp_16 P).1 h_step_hyp_36616).1
    have h_mem_hyp_1110 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [h_step_hyp_6264, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (val_iff_lem_102 h_mem_hyp_1110 hg0)
    rw [val_iff_lem_102 h_mem_hyp_1110 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (h_eq_hyp_5226 _))))
      (hxP P h_step_hyp_36616 h_step_hyp_48220)

  have h_eventually_hyp_88 : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = h_step_hyp_58620 * β + hx * γ := by
    intro q h_step_hyp_45578 polynomial_rings_eq_lem_774
    have h_ideal_hyp_104 : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases h_step_hyp_48220 : P = W
      · subst h_step_hyp_48220
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using h_ne_zero_hyp_1458))).2 (h_step_hyp_23862 q polynomial_rings_eq_lem_774)
      · rw [h_step_hyp_41714 P hP h_step_hyp_48220, div_one, P.valuation_le_one_iff]
        exact ((h_iff_hyp_16 P).1 hP).1 h_step_hyp_45578
    obtain ⟨γ, h_step_hyp_36822, h_step_hyp_32802⟩ := hPa K B.toSubring h_step_hyp_49488.val_fld_3698 h_step_hyp_49488.fraction S
      (fun _ => q / hx) h_step_hyp_58620⁻¹ (fun P hP => ((h_iff_hyp_16 P).1 hP).1)
    have h_mem_hyp_3356 : γ ∈ B := h_step_hyp_6864 γ fun P hP => by
      by_cases h_step_hyp_36616 : P ∈ S
      · have e : γ = q / hx + h_step_hyp_58620 * (h_step_hyp_58620⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (h_ideal_hyp_104 P h_step_hyp_36616) (mul_mem (h_ideal_norm_ideal_eq_hyp_4 P hP) (h_step_hyp_36822 P h_step_hyp_36616))
      · exact h_step_hyp_32802 P h_step_hyp_36616 hP
    refine ⟨(q - hx * γ) / h_step_hyp_58620, h_step_hyp_6864 _ fun P hP => ?_, γ, h_mem_hyp_3356, by field_simp; ring⟩
    by_cases h_step_hyp_36616 : P ∈ S
    · have e : (q - hx * γ) / h_step_hyp_58620 = -hx * (h_step_hyp_58620⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP h_mem_hyp_602)) (h_step_hyp_36822 P h_step_hyp_36616)
    · have hinv : h_step_hyp_58620⁻¹ ∈ P := by
        by_contra hc
        exact h_step_hyp_36616 ((h_iff_hyp_16 P).2 ⟨hP, (val_iff_lem_52 h_ne_zero_hyp_758).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP h_step_hyp_45578) (mul_mem (hP h_mem_hyp_602) (hP h_mem_hyp_3356))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [h_step_hyp_23630, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [h_step_hyp_21066, convex_measure_eq_lem_122, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact artin_galois_prop_lem_24 (Algebra.adjoin_mono hst) hb
  have hA1 : h_step_hyp_58620 ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    h_step_hyp_6264 ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, h_abs_le_hyp_170, hu1, combinatoricsGraphDef_132⟩ := conductor_2 W hAB h_mem_hyp_3230 hint ⟨h_step_hyp_58620, hA1⟩ ⟨hx, hA2⟩ h_val_lt_hyp_42 h_val_lt_hyp_8 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval h_mem_hyp_2718 p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, artin_galois_eq_lem_782, h_analytic_hyp, hp, sub_self]
      have := (h_step_hyp_6564 _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, h_step_hyp_14030⟩ := h_eventually_hyp_88 _ (B.sub_mem hb (h_eq_hyp_5226 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + h_step_hyp_58620 * β + hx * γ
    linear_combination h_step_hyp_14030)
  exact ⟨x, hxB, u, h_abs_le_hyp_170, hu1, combinatoricsGraphDef_132⟩

end ArtinGaloisNs1384

theorem ArtinGaloisNs1384 : PolynomialRingsNs626 := by
  intro _ _ h_step_hyp_3012 h_step_hyp_27448 hPa hPl k K _ _ _ _ h_step_hyp_31830 t W ht hW h_step_hyp_30354
  by_cases h_ne_hyp_326 : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K h_step_hyp_31830).2.1 t⁻¹).1 hcon))
    have h_mem_hyp_448 : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have h_ne_hyp_370 : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, combinatoricsGraphDef_132⟩ :=
      ArtinGaloisNs1384.ideal_exists_of_prime_lem h_step_hyp_3012 h_step_hyp_27448 hPa hPl h_step_hyp_31830 t W' ht hW' h_mem_hyp_448 h_ne_hyp_370
    refine ⟨x, hx, u, hu, ?_, combinatoricsGraphDef_132⟩
    subst h_ne_hyp_326
    have hu0 : u ≠ 0 := ArtinGaloisNs1384.val_exists_lem_96 hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact ArtinGaloisNs1384.ideal_exists_of_prime_lem h_step_hyp_3012 h_step_hyp_27448 hPa hPl h_step_hyp_31830 t W ht hW h_step_hyp_30354 h_ne_hyp_326

end Arithmetic2.SmoothCurve
