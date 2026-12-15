import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Metric Set

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (matrixNormSumDef)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : MatrixLinearNs52 k y n) {R : Subalgebra k K}

private lemma core_arithmetic_le_lem_5608 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma artin_galois_mem_lem_880 (hR : A.MatrixLinearNs364 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma core_arithmetic_lt_lem_728 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma polynomial_rings_eq_lem_4206 {s : K} (hs : s ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [PolynomialRingsNs1702.val, hs, dite_true]

private lemma tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  rw [polynomial_rings_eq_lem_4206 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma artin_galois_mem_lem_24 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : PolynomialRingsNs1702 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [polynomial_rings_eq_lem_4206 (R.mul_mem hs ht), polynomial_rings_eq_lem_4206 hs, polynomial_rings_eq_lem_4206 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma artin_galois_eq_zero_lem_8 {s : K} (hs : s ∈ R) (m : ℕ) (φ : PolynomialRingsNs1702 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [polynomial_rings_eq_lem_4206 (R.pow_mem hs m), polynomial_rings_eq_lem_4206 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma polynomial_rings_ne_zero_lem_4 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : PolynomialRingsNs1702 R) : φ.val s ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 hs hs' φ
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

private lemma convex_measure_eq_of_cont_lem_2 (s : K) : Continuous fun φ : PolynomialRingsNs1702 R => φ.val s := by
  have : Continuous fun φ : PolynomialRingsNs1702 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section IsIdealFinrankExistsPred
variable {y : Fin d → K} (A : MatrixLinearNs52 k y n) {R : Subalgebra k K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}

private lemma norm_le_lem_330 {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_step_hyp_42676⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((convex_measure_eq_of_cont_lem_2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_step_hyp_42676 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma norm_exists_lem_16 (φ : PolynomialRingsNs1702 R) : matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) = 1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44) := by
  simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Function.comp_apply, Fin.sum_univ_succ, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow, MatrixLinearNs52.polynomialRingsDef_44]

private lemma norm_le_lem_638 (hR : A.MatrixLinearNs364 R) (hB : CoreArithmeticNs190 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [norm_exists_lem_16 A φ])⟩

private lemma core_arithmetic_prop_lem_886 (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n}
    (hT : A.IsDisc b T) : T.SchemesCurvesNs26 U.α (PolynomialRingsNs1702.val (A.σ b) ∘ T.ι) := by
  have h_step_hyp_18358 : A.σ b ∈ R := hR.1 (A.s b)
  have h_le_hyp_11494 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => norm_le_lem_330 A hT (core_arithmetic_le_lem_5608 A b (A.o i))
  obtain ⟨B, hB⟩ := norm_le_lem_638 A hR hU.polynomial_rings_prop_of_finrank_lem b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have core_arithmetic_eq_lem_15176 : x.val (A.σ b) ≠ 0 := polynomial_rings_ne_zero_lem_4 h_step_hyp_18358 (hR.2.2 b).1 h_le_hyp_11494 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44) := by unfold matrixNormSumDef; positivity
  have mvpoly_poly_ideal_exists_lem_42 : 1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← norm_exists_lem_16 A x]
    calc ∑ i, ‖x.suppCoeffDef (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.suppCoeffDef (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← artin_galois_mem_lem_24 h_step_hyp_18358 (artin_galois_mem_lem_880 A hR b (core_arithmetic_le_lem_5608 A b (A.o i))), mul_div_cancel₀ _ h_le_hyp_11494]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have h_step_hyp_8128 : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44)) := by simp only [MatrixLinearNs626.α, hU.proj]
  refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs h_step_hyp_8128
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma diff_on_diff_prop_lem_10 {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : PolynomialRingsStruct86 U ξ D)
    {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hon : T.ConvexMeasureNs1992 U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (PolynomialRingsNs1702.val s ∘ T.ι) T.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
  (hon.1.2.2.2.1 _ (hU.matrix_linear_prop_of_norm_lem_16 s hs)).1 T.matrix_linear_prop_of_mvpoly_poly_lem_2 T.ι hon.2.2

private lemma log_eq_lem_118 (hR : A.MatrixLinearNs364 R) {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (h_lt_hyp_96 : s ∈ R) (h_mem_hyp_3138 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.SchemesCurvesNs26 (fun φ => Real.log (matrixNormSumDef (φ.suppCoeffDef w))) (PolynomialRingsNs1702.val s ∘ T.ι) := by
  choose M hM using fun i => norm_le_lem_330 A hT (hw i)
  obtain ⟨M₀, h_step_hyp_8892⟩ := norm_le_lem_330 A hT hj
  have h_mem_hyp_638 : ∀ i, w i / s ∈ R := fun i => artin_galois_mem_lem_880 A hR b (hw i)
  have h_step_hyp_28538 : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (h_mem_hyp_638 i) h_lt_hyp_96
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have core_arithmetic_eq_lem_15176 : x.val s ≠ 0 := polynomial_rings_ne_zero_lem_4 h_lt_hyp_96 h_mem_hyp_3138 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← artin_galois_mem_lem_24 (h_mem_hyp_638 i) h_lt_hyp_96, div_mul_cancel₀ _ hs0]
  have mvpoly_poly_ideal_exists_lem_42 : matrixNormSumDef (x.suppCoeffDef w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc matrixNormSumDef (x.suppCoeffDef w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have h_step_hyp_8128 : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * matrixNormSumDef (x.suppCoeffDef w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← artin_galois_mem_lem_24 (artin_galois_mem_lem_880 A hR b hj) (h_step_hyp_28538 j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ matrixNormSumDef (x.suppCoeffDef w) :=
      Finset.single_le_sum (f := fun i => ‖x.suppCoeffDef w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (h_step_hyp_8892 ζ hζ).trans (le_max_left _ _)
  have hn : 0 < matrixNormSumDef (x.suppCoeffDef w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs h_step_hyp_8128
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end IsIdealFinrankExistsPred

section CoreArithmeticStruct202
variable (A : WittSubspaceSystemNs k K n) {R : Subalgebra k K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}

private lemma core_arithmetic_prop_lem_3700 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D)
    {ω : Fin A.N → K} (hω : IsCoreArithmeticNeZeroPred26 A c ω) (h_abs_mem_hyp_8 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.MatrixLinearNs220 (logDef A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (h_abs_mem_hyp_8 b).1
  refine ⟨A.N, fun b => PolynomialRingsNs1702.val (A.σ b ^ c * ω b), fun b => hU.matrix_linear_prop_of_norm_lem_16 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have coeff_ne_zero_of_val_lem : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine polynomial_rings_ne_zero_lem_4 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (h_abs_mem_hyp_8 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, core_arithmetic_lt_lem_728 A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (coeff_ne_zero_of_val_lem _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, logDef, sub_add_cancel]
    rfl

private lemma core_arithmetic_prop_lem_1210 {c : ℕ} (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {ω : Fin A.N → K}
    (hω : IsCoreArithmeticNeZeroPred26 A c ω) (h_abs_mem_hyp_8 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n}
    (hT : A.IsDisc b T) : T.SchemesCurvesNs26 (logDef A U c ω) (PolynomialRingsNs1702.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (h_abs_mem_hyp_8 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => norm_le_lem_330 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := core_arithmetic_prop_lem_886 A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_le_hyp_11494, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_le_hyp_11494 hα ⊢
  set x := T.ι ζ
  have h_le_hyp_4022 : x.val (ω b) ≠ 0 := polynomial_rings_ne_zero_lem_4 (h_abs_mem_hyp_8 b).1 (h_abs_mem_hyp_8 b).2 (hω b).1 x
  refine ⟨h_le_hyp_4022, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : matrixNormSumDef (x.suppCoeffDef fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have val_prod_le_lem_4 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, artin_galois_mem_lem_24 (R.pow_mem (hσ b) c) (h_abs_mem_hyp_8 b).1, artin_galois_eq_zero_lem_8 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_le_hyp_4824 : 0 < t b := by rw [val_prod_le_lem_4]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have core_arithmetic_eq_lem_15176 : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, artin_galois_mem_lem_24 (artin_galois_mem_lem_880 A hR b (hg b')) (hF b)]
    simp only [ht, core_arithmetic_eq_lem_15176, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have h_le_hyp_13786 : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have h_sum_le_hyp_30 : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have prop_fld_1538 : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h_log_hyp_282 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log h_le_hyp_4824 h_sum_le_hyp_30
  have h_log_eq_hyp_6 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul prop_fld_1538.ne' h_le_hyp_4824.ne']; exact Real.log_le_log (h_le_hyp_4824.trans_le h_sum_le_hyp_30) h_le_hyp_13786
  have h_log_hyp_156 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [val_prod_le_lem_4, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold logDef
  rw [hS, abs_le]
  constructor <;> nlinarith

end CoreArithmeticStruct202

theorem core_arithmetic_eq_lem_15388 : IsCoreArithmeticEqPred1120 := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω h_abs_mem_hyp_8 => ⟨core_arithmetic_prop_lem_3700 A hc hR hU hω h_abs_mem_hyp_8,
    fun b T hT _ => core_arithmetic_prop_lem_1210 A hR hU hω h_abs_mem_hyp_8 hT⟩, fun b T hT hon => ⟨fun s hs =>
    diff_on_diff_prop_lem_10 hU hon hs, fun r w s hs0 h_lt_hyp_96 h_mem_hyp_3138 hw ⟨j, hj, hj0⟩ =>
    log_eq_lem_118 A hR hT w hs0 h_lt_hyp_96 h_mem_hyp_3138 hw hj hj0⟩⟩

end Arithmetic2.MilnorWood.Cone
