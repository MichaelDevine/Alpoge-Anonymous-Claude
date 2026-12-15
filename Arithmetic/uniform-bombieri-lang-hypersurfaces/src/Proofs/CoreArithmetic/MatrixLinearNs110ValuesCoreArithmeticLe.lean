import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Metric Set

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace MatrixLinearNs52
variable {y : Fin d → K} (A : MatrixLinearNs52 k y n) {R : Subalgebra k K}

private lemma core_arithmetic_le_lem_5608 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma artin_galois_mem_lem_880 (hR : A.MatrixLinearNs364 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma core_arithmetic_ne_zero_lem_514 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.artin_galois_eq_lem_7100 b).2.mem i).1

private lemma core_arithmetic_ne_zero_lem_92 (b : Fin A.N) : MatrixLinearNs72 (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.core_arithmetic_ne_zero_lem_514 b i

private lemma core_arithmetic_ne_zero_lem_764 (b : Fin A.N) : MatrixLinearNs72 (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.artin_galois_eq_lem_7100 b).2.mem i).2

private lemma core_arithmetic_mem_lem_336 (hR : A.MatrixLinearNs364 R) (b : Fin A.N) : A.coreArithmeticDef_1754 b ∈ R := by
  have : (MatrixLinearNs72 (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [MatrixLinearNs72, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [coreArithmeticDef_1754, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma core_arithmetic_ne_zero_lem_374 (hR : A.MatrixLinearNs364 R) (b : Fin A.N) : (A.coreArithmeticDef_1754 b)⁻¹ ∈ R := by
  rw [coreArithmeticDef_1754, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.artin_galois_mem_lem_880 hR b (A.core_arithmetic_ne_zero_lem_92 b)) (hR.2.2 b).2.2.1

private lemma core_arithmetic_ne_zero_lem_390 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (b : Fin A.N) : A.coreArithmeticDef_1754 b ≠ 0 := div_ne_zero (hc.2 b).1 (A.core_arithmetic_ne_zero_lem_764 b)

private lemma core_arithmetic_lt_lem_728 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end MatrixLinearNs52

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma polynomial_rings_eq_lem_4206 {s : K} (hs : s ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [PolynomialRingsNs1702.val, hs, dite_true]

private lemma tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  rw [polynomial_rings_eq_lem_4206 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma artin_galois_eq_zero_lem_6 (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  rw [polynomial_rings_eq_lem_4206 R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma artin_galois_mem_lem_24 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : PolynomialRingsNs1702 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [polynomial_rings_eq_lem_4206 (R.mul_mem hs ht), polynomial_rings_eq_lem_4206 hs, polynomial_rings_eq_lem_4206 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma artin_galois_mem_lem_14 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : PolynomialRingsNs1702 R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [polynomial_rings_eq_lem_4206 (R.sub_mem hs ht), polynomial_rings_eq_lem_4206 hs, polynomial_rings_eq_lem_4206 ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma artin_galois_eq_zero_lem_8 {s : K} (hs : s ∈ R) (m : ℕ) (φ : PolynomialRingsNs1702 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [polynomial_rings_eq_lem_4206 (R.pow_mem hs m), polynomial_rings_eq_lem_4206 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma prod_mem_lem_162 {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tensor_liouville_eq_zero_lem_2]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      artin_galois_mem_lem_24 (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma polynomial_rings_ne_zero_lem_4 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : PolynomialRingsNs1702 R) : φ.val s ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 hs hs' φ
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

private lemma convex_measure_eq_of_cont_lem_2 (s : K) : Continuous fun φ : PolynomialRingsNs1702 R => φ.val s := by
  have : Continuous fun φ : PolynomialRingsNs1702 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace MatrixLinearNs52
variable {y : Fin d → K} (A : MatrixLinearNs52 k y n) {R : Subalgebra k K}

private lemma norm_exists_lem_16 (φ : PolynomialRingsNs1702 R) : matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) = 1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44) := by
  simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Function.comp_apply, Fin.sum_univ_succ, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow, MatrixLinearNs52.polynomialRingsDef_44]

private lemma norm_le_lem_638 (hR : A.MatrixLinearNs364 R) (hB : CoreArithmeticNs190 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.norm_exists_lem_16 φ])⟩

omit [Algebra k ℂ] in
private lemma core_arithmetic_eq_lem_25620 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : Dominates k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have coeff_ne_zero_of_val_lem : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c coeff_ne_zero_of_val_lem)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma norm_le_lem_768 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hB : CoreArithmeticNs190 R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + matrixNormSumDef (φ.suppCoeffDef (A.z b))) ≤ C * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.artin_galois_mem_lem_880 hR b (A.core_arithmetic_ne_zero_lem_514 b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.core_arithmetic_eq_lem_25620 hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.core_arithmetic_le_lem_5608 b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.core_arithmetic_eq_lem_25620 hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : PolynomialRingsNs1702 R, matrixNormSumDef (φ.suppCoeffDef fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ^ c := by
    intro φ
    rw [← A.norm_exists_lem_16 φ]
    have h1 : ∀ j, ‖φ.suppCoeffDef (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.suppCoeffDef (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [PolynomialRingsNs1702.suppCoeffDef, Function.comp_apply] at this ⊢
      rw [artin_galois_eq_zero_lem_8 (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc matrixNormSumDef _ ≤ ∑ _j : Fin (n + 1), matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have h_ne_zero_hyp_1506 : 0 ≤ matrixNormSumDef (φ.suppCoeffDef fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [artin_galois_eq_zero_lem_8 hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.suppCoeffDef (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [artin_galois_mem_lem_24 (pow_mem hσ c) (hz i), artin_galois_eq_zero_lem_8 hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + matrixNormSumDef (φ.suppCoeffDef (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, matrixNormSumDef, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * matrixNormSumDef (φ.suppCoeffDef fun j => A.w (A.o j) ^ c) + ∑ i, B i * matrixNormSumDef (φ.suppCoeffDef fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * matrixNormSumDef (φ.suppCoeffDef fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_1506)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_1506)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma IsDisc.core_arithmetic_eq_lem_270 {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n}
    (hT : A.IsDisc b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_step_hyp_42676⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((convex_measure_eq_of_cont_lem_2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_step_hyp_42676 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}

private lemma core_arithmetic_prop_lem_1330 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) :
    U.MatrixLinearNs220 (A.mvpolyPolyIdealDef U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.coreArithmeticDef_1754 b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.core_arithmetic_mem_lem_336 hR b)
  refine ⟨A.N, fun b => PolynomialRingsNs1702.val (A.σ b ^ c * A.coreArithmeticDef_1754 b), fun b => hU.matrix_linear_prop_of_norm_lem_16 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have coeff_ne_zero_of_val_lem : ∀ b, x.val (A.σ b ^ c * A.coreArithmeticDef_1754 b) ≠ 0 := fun b => by
      refine polynomial_rings_ne_zero_lem_4 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.core_arithmetic_ne_zero_lem_390 hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.core_arithmetic_ne_zero_lem_374 hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.coreArithmeticDef_1754 b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.core_arithmetic_lt_lem_728 hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (coeff_ne_zero_of_val_lem _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MatrixLinearNs52.mvpolyPolyIdealDef, sub_add_cancel]
    rfl

private lemma core_arithmetic_prop_lem_886 (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n}
    (hT : A.IsDisc b T) : T.SchemesCurvesNs26 U.α (PolynomialRingsNs1702.val (A.σ b) ∘ T.ι) := by
  have h_step_hyp_18358 : A.σ b ∈ R := hR.1 (A.s b)
  have h_le_hyp_11494 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => IsDisc.core_arithmetic_eq_lem_270 A hT (A.core_arithmetic_le_lem_5608 b (A.o i))
  obtain ⟨B, hB⟩ := A.norm_le_lem_638 hR hU.polynomial_rings_prop_of_finrank_lem b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have core_arithmetic_eq_lem_15176 : x.val (A.σ b) ≠ 0 := polynomial_rings_ne_zero_lem_4 h_step_hyp_18358 (hR.2.2 b).1 h_le_hyp_11494 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44) := by unfold matrixNormSumDef; positivity
  have mvpoly_poly_ideal_exists_lem_42 : 1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.norm_exists_lem_16 x]
    calc ∑ i, ‖x.suppCoeffDef (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.suppCoeffDef (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← artin_galois_mem_lem_24 h_step_hyp_18358 (A.artin_galois_mem_lem_880 hR b (A.core_arithmetic_le_lem_5608 b (A.o i))), mul_div_cancel₀ _ h_le_hyp_11494]; rfl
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

private lemma core_arithmetic_prop_of_inj_lem_22 (hy : Function.Injective y) (hR : A.MatrixLinearNs364 R) {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T) :
    T.CombinatoricsGraphNs832 (PolynomialRingsNs1702.suppCoeffDef y) (A.a b) := by
  obtain ⟨Φ, hΦ, h_eq_hyp_240, h_step_hyp_42676⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.artin_galois_eq_lem_7100 b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have h_step_hyp_16228 : ∀ j, q j ∈ A.ring b := hq
  have hgm : abelian_heights_eq_lem_3072 q / m ∈ A.ring b := hg
  have h_le_hyp_4164 : m / abelian_heights_eq_lem_3072 q ∈ A.ring b := hg'
  have h_abs_hyp_162 : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.core_arithmetic_ne_zero_lem_514 b i) _
  have h_eq_hyp_9244 : abelian_heights_eq_lem_3072 q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (h_step_hyp_16228 i) (h_step_hyp_16228 j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.artin_galois_eq_lem_7100 b).2.mem i).2
  have hg0 : abelian_heights_eq_lem_3072 q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (convex_measure_eq_of_cont_lem_2 s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).suppCoeffDef q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (abelian_heights_eq_lem_3072 q / m))
  obtain ⟨C₃, h_lt_hyp_1176⟩ := hK.exists_bound_of_continuousOn (hcont (m / abelian_heights_eq_lem_3072 q))
  refine ⟨l, fun ζ => (Φ ζ).suppCoeffDef q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← h_step_hyp_42676 ζ hζ (q j) (h_step_hyp_16228 j), ← artin_galois_mem_lem_24 (hR.2.1 l).1 (A.artin_galois_mem_lem_880 hR b (h_step_hyp_16228 j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [prod_mem_lem_162 _ _ fun i _ => pow_mem (A.core_arithmetic_ne_zero_lem_514 b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [artin_galois_eq_zero_lem_8 (A.core_arithmetic_ne_zero_lem_514 b i), ← congrFun (h_eq_hyp_240 ζ hζ') i]; rfl
  have val_fld_2332 : abelian_heights_eq_lem_3072 ((Φ ζ).suppCoeffDef q) = (Φ ζ).val (abelian_heights_eq_lem_3072 q) := by
    unfold abelian_heights_eq_lem_3072
    rw [prod_mem_lem_162 _ _ fun i _ => prod_mem fun j _ => sub_mem (h_step_hyp_16228 i) (h_step_hyp_16228 j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_mem_lem_162 _ _ fun j _ => sub_mem (h_step_hyp_16228 i) (h_step_hyp_16228 j)]
    exact Finset.prod_congr rfl fun j _ => (artin_galois_mem_lem_14 (h_step_hyp_16228 i) (h_step_hyp_16228 j) _).symm
  have e₁ : (Φ ζ).val (abelian_heights_eq_lem_3072 q) = (Φ ζ).val (abelian_heights_eq_lem_3072 q / m) * (Φ ζ).val m := by
    rw [← artin_galois_mem_lem_24 hgm h_abs_hyp_162, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / abelian_heights_eq_lem_3072 q) * (Φ ζ).val (abelian_heights_eq_lem_3072 q) := by
    rw [← artin_galois_mem_lem_24 h_le_hyp_4164 h_eq_hyp_9244, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, val_fld_2332, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((h_lt_hyp_1176 ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, val_fld_2332, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma core_arithmetic_eq_lem_1164 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {b : Fin A.N}
    {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T) (hon : T.ConvexMeasureNs1992 U) :
    T.SchemesCurvesNs26 (A.mvpolyPolyIdealDef U c) fun ζ => T.J (T.ι ζ) / MatrixLinearNs72 (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.coreArithmeticDef_1754 b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.core_arithmetic_mem_lem_336 hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.coreArithmeticDef_1754 b' / A.coreArithmeticDef_1754 b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => IsDisc.core_arithmetic_eq_lem_270 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.core_arithmetic_prop_lem_886 hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_mem_hyp_2324, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨h_le_hyp_11494, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_le_hyp_11494 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, matrix_eq_zero_lem_168⟩ := hT.1 x h_mem_hyp_2324
  have h_step_hyp_8784 : MatrixLinearNs72 (A.a b) ζ = x.val (MatrixLinearNs72 (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold MatrixLinearNs72
    rw [prod_mem_lem_162 _ _ fun i _ => A.artin_galois_mem_lem_880 hR b (A.core_arithmetic_ne_zero_lem_514 b i)]; rfl
  have hvol : x.val (A.convex_measure_eq_lem_7024 b) = x.val (A.coreArithmeticDef_1754 b) * x.val (MatrixLinearNs72 (A.a b) (A.z b)) := by
    rw [← artin_galois_mem_lem_24 (A.core_arithmetic_mem_lem_336 hR b) (A.artin_galois_mem_lem_880 hR b (A.core_arithmetic_ne_zero_lem_92 b))]
    congr 1; unfold coreArithmeticDef_1754; field_simp [A.core_arithmetic_ne_zero_lem_764 b]
  have h_step_hyp_2206 : x.val (A.convex_measure_eq_lem_7024 b) ≠ 0 := polynomial_rings_ne_zero_lem_4 (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have h_le_hyp_4022 : x.val (A.coreArithmeticDef_1754 b) ≠ 0 :=
    polynomial_rings_ne_zero_lem_4 (A.core_arithmetic_mem_lem_336 hR b) (A.core_arithmetic_ne_zero_lem_374 hR b) (A.core_arithmetic_ne_zero_lem_390 hc b) x
  have hw0 : x.val (MatrixLinearNs72 (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ h_step_hyp_2206)
  have hq : T.J x / MatrixLinearNs72 (A.a b) ζ = x.val (A.coreArithmeticDef_1754 b) := by
    rw [matrix_eq_zero_lem_168, h_step_hyp_8784, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨h_le_hyp_4022, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b')‖ ^ 2 with ht
  have hS : matrixNormSumDef (x.suppCoeffDef fun b' => A.σ b' ^ c * A.coreArithmeticDef_1754 b') = ∑ b', t b' := rfl
  have val_prod_le_lem_4 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.coreArithmeticDef_1754 b)‖ ^ 2 := by
    simp only [ht, artin_galois_mem_lem_24 (R.pow_mem (hσ b) c) (A.core_arithmetic_mem_lem_336 hR b), artin_galois_eq_zero_lem_8 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_le_hyp_4824 : 0 < t b := by rw [val_prod_le_lem_4]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.coreArithmeticDef_1754 b' = ((A.σ b' / A.σ b) ^ c * (A.coreArithmeticDef_1754 b' / A.coreArithmeticDef_1754 b)) * (A.σ b ^ c * A.coreArithmeticDef_1754 b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.core_arithmetic_ne_zero_lem_390 hc b
      rw [div_pow]; field_simp
    have core_arithmetic_eq_lem_15176 : x.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.coreArithmeticDef_1754 b' / A.coreArithmeticDef_1754 b)) * x.val (A.σ b ^ c * A.coreArithmeticDef_1754 b) := by
      rw [hK, artin_galois_mem_lem_24 (A.artin_galois_mem_lem_880 hR b (hg b')) (hF b)]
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
  have h_log_hyp_156 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.coreArithmeticDef_1754 b)‖ ^ 2) := by
    rw [val_prod_le_lem_4, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold MatrixLinearNs52.mvpolyPolyIdealDef
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma exp_eq_lem_60 {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n} (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) (c : ℕ) (x : PolynomialRingsNs1702 R) :
    Real.exp (c * U.α x) = (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44)) ^ c := by
  rw [Real.exp_nat_mul, MatrixLinearNs626.α, hU.proj, Real.exp_log (by linarith [polynomial_rings_le_lem_1180 (x.suppCoeffDef A.polynomialRingsDef_44)])]

private lemma exp_norm_le_lem_64 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {b : Fin A.N}
    {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + matrixNormSumDef (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.norm_le_lem_768 hc hR hU.polynomial_rings_prop_of_finrank_lem b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.exp_eq_lem_60 hU]
  exact hC x

private lemma exp_norm_le_lem_102 {c : ℕ} (hc : A.IsPolynomialRingsExistsPred340 c) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) {b b' : Fin A.N}
    {T T' : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n} (hT : A.IsDisc b T) (hT' : A.IsDisc b' T') (h_step_hyp_27716 : T'.ConvexMeasureNs1992 U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := IsDisc.core_arithmetic_eq_lem_270 A hT' hmem
  obtain ⟨B, hB⟩ := A.norm_le_lem_638 hR hU.polynomial_rings_prop_of_finrank_lem b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx h_step_hyp_54612 => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [h_step_hyp_54612]; exact (h_step_hyp_27716.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.exp_eq_lem_60 hU]
  set g := (A.σ b / A.σ b') ^ c * (A.convex_measure_eq_lem_7024 b' / A.convex_measure_eq_lem_7024 b)
  have hg : g ∈ R := A.artin_galois_mem_lem_880 hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have core_arithmetic_eq_lem_15176 : ∀ b, A.convex_measure_eq_lem_7024 b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.convex_measure_eq_lem_7024 b' = g * A.σ b' ^ c * A.convex_measure_eq_lem_7024 b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.convex_measure_eq_lem_7024 b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have zmodDef_48 : x.val (A.σ b) ^ c * x.val (A.convex_measure_eq_lem_7024 b') = x.val g * x.val (A.σ b') ^ c * x.val (A.convex_measure_eq_lem_7024 b) := by
    rw [← artin_galois_eq_zero_lem_8 (hσ b), ← artin_galois_mem_lem_24 (R.pow_mem (hσ b) c) (core_arithmetic_eq_lem_15176 b'), hK,
      artin_galois_mem_lem_24 (R.mul_mem hg (R.pow_mem (hσ b') c)) (core_arithmetic_eq_lem_15176 b), artin_galois_mem_lem_24 hg (R.pow_mem (hσ b') c), artin_galois_eq_zero_lem_8 (hσ b')]
  have h_poly_hyp_80 : ‖x.val g‖ ≤ C := by rw [h_step_hyp_54612]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) zmodDef_48
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [polynomial_rings_le_lem_1180 (x.suppCoeffDef A.polynomialRingsDef_44)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.convex_measure_eq_lem_7024 b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.convex_measure_eq_lem_7024 b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44))) ^ c * ‖x.val (A.convex_measure_eq_lem_7024 b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + matrixNormSumDef (x.suppCoeffDef A.polynomialRingsDef_44)) ^ c * ‖x.val (A.convex_measure_eq_lem_7024 b)‖ ^ 2 := by rw [mul_pow]; ring

end MatrixLinearNs52

private lemma core_arithmetic_prop_of_inj_lem_54 {y : Fin (d + 2) → K} (A : MatrixLinearNs52 k y n) {R : Subalgebra k K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.MatrixLinearNs364 R) (hU : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) :
    U.IsContInjEqZeroPred (PolynomialRingsNs1702.suppCoeffDef y) := by
  refine ⟨continuous_pi fun i => convex_measure_eq_of_cont_lem_2 (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.matrix_linear_prop_of_norm_lem_16 _ (hR.2.1 i).1⟩
  · by_contra h
    refine polynomial_rings_ne_zero_lem_4 (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [artin_galois_mem_lem_14 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, artin_galois_eq_zero_lem_6]
  · show φ.val (y 1) = 1
    rw [h1, tensor_liouville_eq_zero_lem_2]

theorem core_arithmetic_eq_lem_25520 : IsPolynomialRingsEqPred1566 := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨core_arithmetic_prop_of_inj_lem_54 A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.core_arithmetic_prop_lem_1330 hc hR hU,
    fun γ => (hU.matrix_linear_prop_of_norm_lem_16 _ (hR.1 (A.s (b γ)))).1, fun γ => A.core_arithmetic_prop_lem_886 hR hU (hT γ),
    fun γ => A.core_arithmetic_prop_of_inj_lem_22 hy hR (hT γ), fun γ => A.core_arithmetic_eq_lem_1164 hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.exp_norm_le_lem_64 hc hR hU (hT γ), fun γ γ' => A.exp_norm_le_lem_102 hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
