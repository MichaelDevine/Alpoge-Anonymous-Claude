import Proofs.CoreArithmetic.PolynomialRingsNs966ContExistsPred2

noncomputable section

open Metric Set

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma polynomial_rings_eq_lem_4206 {s : K} (hs : s ∈ R) (φ : PolynomialRingsNs1702 R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [PolynomialRingsNs1702.val, hs]

private lemma artin_galois_mem_lem_24 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [polynomial_rings_eq_lem_4206 hs, polynomial_rings_eq_lem_4206 ht, polynomial_rings_eq_lem_4206 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma artin_galois_eq_zero_lem_8 {s : K} (hs : s ∈ R) (e : ℕ) (φ : PolynomialRingsNs1702 R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [polynomial_rings_eq_lem_4206 hs, polynomial_rings_eq_lem_4206 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  rw [polynomial_rings_eq_lem_4206 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma polynomial_rings_ne_zero_lem_4 {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (coeff_ne_zero_of_val_lem : s ≠ 0) (φ : PolynomialRingsNs1702 R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := artin_galois_mem_lem_24 hs hi φ
  rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma mvpoly_poly_tot_deg_exists_lem_24 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mvpoly_poly_tot_deg_le_lem_186 (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + matrixNormSumDef ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + matrixNormSumDef ξ := le_add_of_nonneg_right (mvpoly_poly_tot_deg_exists_lem_24 ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + matrixNormSumDef ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + matrixNormSumDef ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + matrixNormSumDef ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma polynomial_rings_prop_of_norm_lem_8 {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : MatrixLinearNs626 X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.MatrixLinearNs1264 (g i)) (hf : U.ComplexAnalyticNs154 f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * matrixNormSumDef (fun i => g i x) ^ m) : U.MatrixLinearNs1264 f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := mvpoly_poly_tot_deg_le_lem_186 U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + matrixNormSumDef (U.p x) := fun x => le_add_of_nonneg_right (mvpoly_poly_tot_deg_exists_lem_24 _)
  have h_step_hyp_12932 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + matrixNormSumDef (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + matrixNormSumDef (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + matrixNormSumDef (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + matrixNormSumDef (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + matrixNormSumDef (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + matrixNormSumDef (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + matrixNormSumDef (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + matrixNormSumDef (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * matrixNormSumDef (fun i => g i x) ≤
      S * (1 + matrixNormSumDef (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show matrixNormSumDef (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + matrixNormSumDef (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h_step_hyp_12932 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + matrixNormSumDef (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * matrixNormSumDef (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (mvpoly_poly_tot_deg_exists_lem_24 _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * matrixNormSumDef (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + matrixNormSumDef (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (mvpoly_poly_tot_deg_exists_lem_24 _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma card_sum_le_lem_68 {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases m with _ | j
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

theorem polynomial_rings_eq_lem_324 : IsCoreArithmeticEqPred2314 := by
  intro _ _ _ _ k K _ _ _ _ n d c y A R U _ _ hy1 h_step_hyp_4224 h_step_hyp_20162 h_eq_hyp_6764 m j hh
  obtain ⟨h, ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩, coeff_ne_zero_of_val_lem⟩ := hh
  have hw : ∀ i, A.w i ∈ R := h_step_hyp_20162.1
  have hyR : ∀ a, y a ∈ R := fun a => (h_step_hyp_20162.2.1 a).1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_eq_hyp_6194 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_step_hyp_20162.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R ∧ A.z b i ≠ 0 := fun b i =>
    ⟨h_eq_hyp_6194 b ((A.artin_galois_eq_lem_7100 b).2.mem i).1, ((A.artin_galois_eq_lem_7100 b).2.mem i).2⟩
  have h_step_hyp_8784 : ∀ b, MatrixLinearNs72 (A.a b) (A.z b) ∈ R ∧ (MatrixLinearNs72 (A.a b) (A.z b))⁻¹ ∈ R ∧
      MatrixLinearNs72 (A.a b) (A.z b) ≠ 0 := by
    intro b
    refine ⟨R.prod_mem fun i _ => (hz b i).1, ?_, Finset.prod_ne_zero_iff.2 fun i _ => (hz b i).2⟩
    rw [MatrixLinearNs72, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_step_hyp_20162.2.2 b).2.2.2 i
  have hL : ∀ b, A.coreArithmeticDef_1754 b ∈ R ∧ (A.coreArithmeticDef_1754 b)⁻¹ ∈ R ∧ A.coreArithmeticDef_1754 b ≠ 0 := by
    intro b
    have h1 := h_step_hyp_20162.2.2 b
    refine ⟨?_, ?_, div_ne_zero (h_step_hyp_4224.2 b).1 (h_step_hyp_8784 b).2.2⟩
    · show A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (A.a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_step_hyp_8784 b).2.1
    · show (A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (A.a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_step_hyp_8784 b).1 h1.2.2.1
  have hS : ∀ b, A.σ b ^ c * A.coreArithmeticDef_1754 b ∈ R ∧ (A.σ b ^ c * A.coreArithmeticDef_1754 b)⁻¹ ∈ R ∧
      A.σ b ^ c * A.coreArithmeticDef_1754 b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hL b).2.2⟩
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_hyp_20162.2.2 b).1 c) (hL b).2.1
  have hN : 0 < A.N := by
    obtain ⟨b, -⟩ := h_step_hyp_4224.1 ⊤ (fun _ => ValuationSubring.mem_top _)
    exact Fin.pos b
  have : Nonempty (Fin A.N) := ⟨⟨0, hN⟩⟩
  have hu : ∀ φ : PolynomialRingsNs1702 R, matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) = 1 + matrixNormSumDef (U.p φ) := by
    intro φ
    rw [h_eq_hyp_6764.proj]
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Fin.sum_univ_succ, Function.comp_apply, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
    rfl
  have hP : ∀ φ : PolynomialRingsNs1702 R, 1 ≤ 1 + matrixNormSumDef (U.p φ) := fun φ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : ∀ φ : PolynomialRingsNs1702 R, 1 ≤ matrixNormSumDef (φ.suppCoeffDef y) := by
    intro φ
    have := Finset.single_le_sum (f := fun j => ‖φ.suppCoeffDef y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 1)
    unfold matrixNormSumDef
    simpa [PolynomialRingsNs1702.suppCoeffDef, hy1, tensor_liouville_eq_zero_lem_2] using this
  have hV : ∀ φ : PolynomialRingsNs1702 R, 0 < matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) := by
    intro φ
    have := Finset.single_le_sum (f := fun b => ‖φ.suppCoeffDef (fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) b‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    refine lt_of_lt_of_le ?_ this
    have := polynomial_rings_ne_zero_lem_4 (hS ⟨0, hN⟩).1 (hS ⟨0, hN⟩).2.1 (hS ⟨0, hN⟩).2.2 φ
    simp only [PolynomialRingsNs1702.suppCoeffDef]
    positivity
  obtain ⟨h_step_hyp_7530, h_step_hyp_14260, h_step_hyp_26512⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : PolynomialRingsNs1702 R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + matrixNormSumDef (U.p φ)) := by
    have := fun b => h_eq_hyp_6764.polynomial_rings_prop_of_finrank_lem (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP : 0 ≤ 1 + matrixNormSumDef (U.p φ) := by rw [← hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + matrixNormSumDef (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + matrixNormSumDef (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP
  have matrix_linear_eq_lem_5150 : ∀ φ : PolynomialRingsNs1702 R,
      Real.exp ((((m : ℝ) • A.mvpolyPolyIdealDef U c - (j : ℝ) • IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y)) : PolynomialRingsNs1702 R → ℝ) φ) *
        (matrixNormSumDef (φ.suppCoeffDef y) ^ j * (1 + matrixNormSumDef (U.p φ)) ^ (c * m)) =
          matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m := by
    intro φ
    have hP0 : 0 < 1 + matrixNormSumDef (U.p φ) := one_pos.trans_le (hP φ)
    have h_mem_hyp_2608 : 0 < matrixNormSumDef (φ.suppCoeffDef y) := lt_of_lt_of_le one_pos (hY φ)
    rw [← Real.exp_log (hV φ), ← Real.exp_log h_mem_hyp_2608, ← Real.exp_log hP0, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MatrixLinearNs52.mvpolyPolyIdealDef, IsSuppAbsLePred, MatrixLinearNs626.α]
    push_cast
    ring
  have h_eq_hyp_1326 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 * (matrixNormSumDef (φ.suppCoeffDef y) ^ j * (1 + matrixNormSumDef (U.p φ)) ^ (c * m)) ≤
      max C 0 * matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m := by
    intro φ hφ
    rw [← matrix_linear_eq_lem_5150 φ, ← mul_assoc (max C 0)]
    exact mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hY φ)) _) (pow_nonneg (zero_le_one.trans (hP φ)) _))
  have hbound : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 ≤ max C 0 * matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m := by
    intro φ hφ
    calc ‖h φ‖ ^ 2 ≤ ‖h φ‖ ^ 2 * (matrixNormSumDef (φ.suppCoeffDef y) ^ j * (1 + matrixNormSumDef (U.p φ)) ^ (c * m)) :=
          le_mul_of_one_le_right (sq_nonneg _)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hY φ)) (one_le_pow₀ (hP φ)))
      _ ≤ _ := h_eq_hyp_1326 φ hφ
  have h_step_hyp_47264 : U.MatrixLinearNs1264 h :=
    polynomial_rings_prop_of_norm_lem_8 U (fun b φ => φ.val (A.σ b ^ c * A.coreArithmeticDef_1754 b)) h m (max C 0)
      (fun b => h_eq_hyp_6764.matrix_linear_prop_of_norm_lem_16 _ (hS b).1) h_step_hyp_59684 hbound
  have h_step_hyp_39146 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact coeff_ne_zero_of_val_lem (funext H)
    exact ⟨φ, by_contra fun h' => hφ (witt_subspace_eq_zero_lem_174 φ h'), hφ⟩
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := h_eq_hyp_6764.core_arithmetic_eq_lem_21702 h h_step_hyp_47264 h_step_hyp_39146
  refine ⟨f, core_arithmetic_eq_zero_lem_46, fun O b hO a => ?_⟩
  have hdom := hf (Fin A.N) (fun b' => (A.σ b' ^ c * A.coreArithmeticDef_1754 b') ^ m) (y a ^ j * A.σ b ^ (c * m))
    (h_step_hyp_7530 ^ (c * m) * (max C 0 * (A.N : ℝ) ^ m))
    (fun b' => R.pow_mem (hS b').1 _) (R.mul_mem (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _)) (fun φ hφ => ?_)
  · obtain ⟨b', hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    set v := O.valuation
    have h_step_hyp_22064 : v (A.σ b) ^ (c * m) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have h_eq_hyp_322 : v (A.σ b' ^ c * A.coreArithmeticDef_1754 b') ≤ v (A.σ b ^ c * A.coreArithmeticDef_1754 b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_step_hyp_4224.2 b').2.2.2 b).2.2)
      have heq : A.σ b' ^ c * A.coreArithmeticDef_1754 b' =
          (A.σ b' / A.σ b) ^ c * (A.coreArithmeticDef_1754 b' / A.coreArithmeticDef_1754 b) * (A.σ b ^ c * A.coreArithmeticDef_1754 b) := by
        have h_le_hyp_4022 := (hL b).2.2
        have h_le_hyp_11494 : A.σ b ≠ 0 := A.ne b
        rw [div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h2 : v (A.σ b) ^ (c * m) * v (y a ^ j * f) ≤ v (A.σ b) ^ (c * m) * v (A.coreArithmeticDef_1754 b) ^ m := by
      calc _ = v (f * (y a ^ j * A.σ b ^ (c * m))) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (A.σ b' ^ c * A.coreArithmeticDef_1754 b') ^ m := map_pow _ _ _
        _ ≤ v (A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m := pow_le_pow_left' h_eq_hyp_322 m
        _ = _ := by rw [map_mul, map_pow, mul_pow, ← pow_mul]
    calc _ = (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (y a ^ j * f)) :=
          (inv_mul_cancel_left₀ h_step_hyp_22064 _).symm
      _ ≤ (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (A.coreArithmeticDef_1754 b) ^ m) := mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_step_hyp_22064 _
  have hg : matrixNormSumDef (φ.suppCoeffDef fun b' => (A.σ b' ^ c * A.coreArithmeticDef_1754 b') ^ m) =
      ∑ b', (‖φ.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b')‖ ^ 2) ^ m := by
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef]
    exact Finset.sum_congr rfl fun b' _ => by rw [artin_galois_eq_zero_lem_8 (hS b').1, norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
  have h_step_hyp_59288 : ‖φ.val (y a)‖ ^ 2 ≤ matrixNormSumDef (φ.suppCoeffDef y) :=
    Finset.single_le_sum (f := fun i => ‖φ.suppCoeffDef y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  have hVs : matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m ≤
      (A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b')‖ ^ 2) ^ m := by
    have := card_sum_le_lem_68 (fun b' : Fin A.N => ‖φ.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b')‖ ^ 2)
      (fun _ => sq_nonneg _) m
    simpa [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef] using this
  have h_ne_zero_hyp_280 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  rw [artin_galois_mem_lem_24 (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _), artin_galois_eq_zero_lem_8 (hyR a), artin_galois_eq_zero_lem_8 (hσ b), hg]
  calc ‖h φ * (φ.val (y a) ^ j * φ.val (A.σ b) ^ (c * m))‖ ^ 2
      = ‖h φ‖ ^ 2 * ((‖φ.val (y a)‖ ^ 2) ^ j * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * m)) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ ‖h φ‖ ^ 2 * (matrixNormSumDef (φ.suppCoeffDef y) ^ j * (h_step_hyp_7530 * (1 + matrixNormSumDef (U.p φ))) ^ (c * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h_step_hyp_59288 j)
          (pow_le_pow_left₀ (sq_nonneg _) (h_step_hyp_26512 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (hY φ)) _)) h_ne_zero_hyp_280
    _ = h_step_hyp_7530 ^ (c * m) * (‖h φ‖ ^ 2 * (matrixNormSumDef (φ.suppCoeffDef y) ^ j * (1 + matrixNormSumDef (U.p φ)) ^ (c * m))) := by
        rw [mul_pow]; ring
    _ ≤ h_step_hyp_7530 ^ (c * m) * (max C 0 * matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b) ^ m) :=
        mul_le_mul_of_nonneg_left (h_eq_hyp_1326 φ hφ) (pow_nonneg h_step_hyp_14260 _)
    _ ≤ h_step_hyp_7530 ^ (c * m) * (max C 0 * ((A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.coreArithmeticDef_1754 b')‖ ^ 2) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVs (le_max_right _ _)) (pow_nonneg h_step_hyp_14260 _)
    _ = _ := by ring

end Arithmetic2.MilnorWood.PolynomialRingsNs966
