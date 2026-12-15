import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Metric Set

namespace Arithmetic2.MilnorWood.Cone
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
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma polynomial_rings_eq_lem_3798 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    matrixNormSumDef (fun p : ι × κ => a p.1 * b p.2) = matrixNormSumDef a * matrixNormSumDef b := by
  simp only [matrixNormSumDef, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma polynomial_rings_eq_lem_6014 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : matrixNormSumDef (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = matrixNormSumDef a * (matrixNormSumDef b * matrixNormSumDef d) := by
  have h := polynomial_rings_eq_lem_3798 a (fun q : κ × μ => b q.1 * d q.2)
  rw [polynomial_rings_eq_lem_3798 b d] at h
  exact h

private lemma log_exp_eq_lem_12 {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have h_step_hyp_27294 : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma core_arithmetic_lt_lem_254 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (coeff_ne_zero_of_val_lem : g i ≠ 0) (φ : PolynomialRingsNs1702 R) : 0 < matrixNormSumDef (φ.suppCoeffDef g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.suppCoeffDef g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := polynomial_rings_ne_zero_lem_4 hg hi coeff_ne_zero_of_val_lem φ
  simp only [PolynomialRingsNs1702.suppCoeffDef]
  positivity

private lemma norm_le_lem_632 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : PolynomialRingsNs1702 R) :
    ‖φ.val (g i)‖ ^ 2 ≤ matrixNormSumDef (φ.suppCoeffDef g) :=
  Finset.single_le_sum (f := fun j => ‖φ.suppCoeffDef g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem polynomial_rings_eq_lem_2970 : IsCoreArithmeticEqPred910 := by
  intro _ _ k K _ _ _ _ n c P A a mvpoly_poly_le_of_submodule_lem R U h_eq_hyp_5914 h_step_hyp_4224 h_card_exists_hyp _ h_step_hyp_20162 h_step_hyp_28538 h_eq_hyp_6764 _ M j e r hex
  obtain ⟨h, ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩, coeff_ne_zero_of_val_lem⟩ := hex
  have hw : ∀ i, A.w i ∈ R := h_step_hyp_20162.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_eq_hyp_6194 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_step_hyp_20162.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => h_eq_hyp_6194 b ((A.artin_galois_eq_lem_7100 b).2.mem i).1
  have h_step_hyp_8784 : ∀ b, MatrixLinearNs72 (a b) (A.z b) ∈ R ∧ (MatrixLinearNs72 (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [MatrixLinearNs72, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_step_hyp_20162.2.2 b).2.2.2 i
  have hL : ∀ b, coreArithmeticDef_1754 A a b ∈ R ∧ (coreArithmeticDef_1754 A a b)⁻¹ ∈ R := by
    intro b
    have h1 := h_step_hyp_20162.2.2 b
    refine ⟨?_, ?_⟩
    · show A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_step_hyp_8784 b).2
    · show (A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_step_hyp_8784 b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b with h_step_hyp_56340
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (h_card_exists_hyp b).1⟩
    show (A.σ b ^ c * coreArithmeticDef_1754 A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_hyp_20162.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with h_eq_hyp_5796
  have val_fld_4384 : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (h_step_hyp_28538 4 p).1
  obtain ⟨b₀, -⟩ := h_step_hyp_4224.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨mvpoly_poly_le_of_submodule_lem b₀ 0⟩
  have hu : ∀ φ : PolynomialRingsNs1702 R, matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) = 1 + matrixNormSumDef (U.p φ) := by
    intro φ
    rw [h_eq_hyp_6764.proj]
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Fin.sum_univ_succ, Function.comp_apply, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
    rfl
  have hP : ∀ φ : PolynomialRingsNs1702 R, 0 < 1 + matrixNormSumDef (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (mvpoly_poly_tot_deg_exists_lem_24 _)
  have hW : ∀ φ : PolynomialRingsNs1702 R, matrixNormSumDef (φ.suppCoeffDef W) = 1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4)) := by
    intro φ
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
  have hV : ∀ φ : PolynomialRingsNs1702 R, 0 < matrixNormSumDef (φ.suppCoeffDef V) := fun φ => core_arithmetic_lt_lem_254 V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : PolynomialRingsNs1702 R), 0 < matrixNormSumDef (φ.suppCoeffDef (P.w i)) := fun i φ =>
    core_arithmetic_lt_lem_254 _ (mvpoly_poly_le_of_submodule_lem b₀ i) (h_step_hyp_28538 i _).1 (h_step_hyp_28538 i _).2 ((h_eq_hyp_5914 b₀).1 i).1 φ
  obtain ⟨h_step_hyp_7530, h_step_hyp_14260, h_step_hyp_26512⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : PolynomialRingsNs1702 R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + matrixNormSumDef (U.p φ)) := by
    have := fun b => h_eq_hyp_6764.polynomial_rings_prop_of_finrank_lem (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + matrixNormSumDef (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + matrixNormSumDef (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have matrix_linear_eq_lem_5150 : ∀ φ : PolynomialRingsNs1702 R, Real.exp (target A P a U c M j e r φ) *
      (matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ j * matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ^ e * (1 + matrixNormSumDef (U.p φ)) ^ (c * M)) =
        matrixNormSumDef (φ.suppCoeffDef V) ^ M * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ j * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r := by
    intro φ
    have := log_exp_eq_lem_12 (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, logDef, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem, ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134, MatrixLinearNs626.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have h_eq_hyp_1326 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ j * matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ^ e * (1 + matrixNormSumDef (U.p φ)) ^ (c * M)) ≤
        max C 0 * (matrixNormSumDef (φ.suppCoeffDef V) ^ M * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ j * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← matrix_linear_eq_lem_5150 φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (mvpoly_poly_le_of_submodule_lem b₀ 0) ^ j * P.w 4 (mvpoly_poly_le_of_submodule_lem b₀ 4) ^ e with h_step_hyp_42056
  have h_mem_hyp_98 : u ∈ R := R.mul_mem (R.pow_mem (h_step_hyp_28538 0 _).1 _) (R.pow_mem (h_step_hyp_28538 4 _).1 _)
  have h_mem_hyp_256 : u⁻¹ ∈ R := by
    rw [h_step_hyp_42056, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_hyp_28538 0 _).2 _) (R.pow_mem (h_step_hyp_28538 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((h_eq_hyp_5914 b₀).1 0).1) (pow_ne_zero _ ((h_eq_hyp_5914 b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with h_step_hyp_17858
  have h_step_hyp_61504 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (h_step_hyp_28538 1 p).1
    · exact val_fld_4384 p
    · exact h_mem_hyp_256
  have h_step_hyp_29896 : ∀ φ : PolynomialRingsNs1702 R, matrixNormSumDef (fun i => φ.val (G i)) =
      matrixNormSumDef (φ.suppCoeffDef V) + (matrixNormSumDef (φ.suppCoeffDef (P.w 1)) + (matrixNormSumDef (φ.suppCoeffDef W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [matrixNormSumDef, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, PolynomialRingsNs1702.suppCoeffDef]
  have h_step_hyp_47264 : U.MatrixLinearNs1264 h := by
    refine polynomial_rings_prop_of_norm_lem_8 U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => h_eq_hyp_6764.matrix_linear_prop_of_norm_lem_16 _ (h_step_hyp_61504 i)) h_step_hyp_59684 (fun φ hφ => ?_)
    set S := matrixNormSumDef (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := mvpoly_poly_tot_deg_exists_lem_24 _
    have hn1 := mvpoly_poly_tot_deg_exists_lem_24 (φ.suppCoeffDef V)
    have hn2 := mvpoly_poly_tot_deg_exists_lem_24 (φ.suppCoeffDef (P.w 1))
    have hn3 := mvpoly_poly_tot_deg_exists_lem_24 (φ.suppCoeffDef W)
    have h_le_hyp_8176 : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := h_step_hyp_29896 φ
    have h_le_hyp_5670 : matrixNormSumDef (φ.suppCoeffDef V) ≤ S := by linarith
    have h_mem_hyp_3632 : matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ≤ S := by linarith
    have h_step_hyp_20798 : 1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have h_step_hyp_24928 : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← artin_galois_mem_lem_24 h_mem_hyp_98 h_mem_hyp_256, mul_inv_cancel₀ hu0, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
    have h_log_height_hyp_38 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (matrixNormSumDef (φ.suppCoeffDef V) ^ M * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ j * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (h_eq_hyp_1326 φ hφ)
      have zmodDef_48 : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (mvpoly_poly_le_of_submodule_lem b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (mvpoly_poly_le_of_submodule_lem b₀ 4))‖ ^ 2) ^ e := by
        rw [h_step_hyp_42056, artin_galois_mem_lem_24 (R.pow_mem (h_step_hyp_28538 0 _).1 _) (R.pow_mem (h_step_hyp_28538 4 _).1 _), artin_galois_eq_zero_lem_8 (h_step_hyp_28538 0 _).1,
          artin_galois_eq_zero_lem_8 (h_step_hyp_28538 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [zmodDef_48]
      calc (‖φ.val (P.w 0 (mvpoly_poly_le_of_submodule_lem b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (mvpoly_poly_le_of_submodule_lem b₀ 4))‖ ^ 2) ^ e
          ≤ matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ j * matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_632 _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_632 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (mvpoly_poly_tot_deg_exists_lem_24 _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, h_step_hyp_24928, mul_one]
      _ ≤ max C 0 * (matrixNormSumDef (φ.suppCoeffDef V) ^ M * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ j * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right h_log_height_hyp_38 h_le_hyp_8176
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 h_le_hyp_5670 _) (pow_le_pow_left₀ hn2 h_mem_hyp_3632 _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [mvpoly_poly_tot_deg_exists_lem_24 (φ.suppCoeffDef          (P.w 4))]) h_step_hyp_20798 _)
            (pow_nonneg (by linarith [mvpoly_poly_tot_deg_exists_lem_24 (φ.suppCoeffDef (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS h_le_hyp_8176
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have h_step_hyp_39146 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact coeff_ne_zero_of_val_lem (funext H)
    exact ⟨φ, by_contra fun h' => hφ (witt_subspace_eq_zero_lem_174 φ h'), hφ⟩
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := h_eq_hyp_6764.core_arithmetic_eq_lem_21702 h h_step_hyp_47264 h_step_hyp_39146
  refine ⟨f, core_arithmetic_eq_zero_lem_46, fun O b hO B hB val_fld_3474 l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (h_step_hyp_7530 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_step_hyp_28538 1 _).1 _) (R.pow_mem (val_fld_4384 _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (h_step_hyp_28538 0 l).1 _) (R.pow_mem (h_step_hyp_28538 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have h_step_hyp_22064 : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have h_eq_hyp_322 : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_card_exists_hyp b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (coreArithmeticDef_1754 A a b' / coreArithmeticDef_1754 A a b) * V b := by
        have h_le_hyp_4022 := (h_card_exists_hyp b).1
        have h_le_hyp_11494 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h_step_hyp_8462 : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using val_fld_3474 p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (coreArithmeticDef_1754 A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' h_eq_hyp_322 M) (mul_le_mul' le_rfl (pow_le_pow_left' h_step_hyp_8462 r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ h_step_hyp_22064 _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (coreArithmeticDef_1754 A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_step_hyp_22064 _
  have hg : matrixNormSumDef (φ.suppCoeffDef fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.suppCoeffDef fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [PolynomialRingsNs1702.suppCoeffDef]
      rw [artin_galois_mem_lem_24 (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_step_hyp_28538 1 _).1 _) (R.pow_mem (val_fld_4384 _) _)),
        artin_galois_mem_lem_24 (R.pow_mem (h_step_hyp_28538 1 _).1 _) (R.pow_mem (val_fld_4384 _) _), artin_galois_eq_zero_lem_8 (hS q.1).1, artin_galois_eq_zero_lem_8 (h_step_hyp_28538 1 _).1,
        artin_galois_eq_zero_lem_8 (val_fld_4384 _)]
    rw [ev, polynomial_rings_eq_lem_6014 (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [matrixNormSumDef, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := card_sum_le_lem_68 (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have val_fld_3716 := card_sum_le_lem_68 (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have h_step_hyp_848 := card_sum_le_lem_68 (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have coreArithmeticDef_2818 : matrixNormSumDef (φ.suppCoeffDef V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : matrixNormSumDef (φ.suppCoeffDef (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have h_step_hyp_40694 : 1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have h_ne_zero_hyp_280 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [artin_galois_mem_lem_24 (R.mul_mem (R.pow_mem (h_step_hyp_28538 0 l).1 _) (R.pow_mem (h_step_hyp_28538 4 p).1 _)) (R.pow_mem (hσ b) _),
      artin_galois_mem_lem_24 (R.pow_mem (h_step_hyp_28538 0 l).1 _) (R.pow_mem (h_step_hyp_28538 4 p).1 _), artin_galois_eq_zero_lem_8 (h_step_hyp_28538 0 l).1, artin_galois_eq_zero_lem_8 (h_step_hyp_28538 4 p).1,
      artin_galois_eq_zero_lem_8 (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have core_arithmetic_le_lem_1142 := (hpos 0 φ).le
  have h_le_hyp_8176 := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ j * matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ^ e * (h_step_hyp_7530 * (1 + matrixNormSumDef (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_632 _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_632 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg core_arithmetic_le_lem_1142 _)) (pow_le_pow_left₀ (sq_nonneg _) (h_step_hyp_26512 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg core_arithmetic_le_lem_1142 _) (pow_nonneg h_le_hyp_8176 _))) h_ne_zero_hyp_280
    _ = h_step_hyp_7530 ^ (c * M) * (‖h φ‖ ^ 2 *
          (matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ j * matrixNormSumDef (φ.suppCoeffDef (P.w 4)) ^ e * (1 + matrixNormSumDef (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ h_step_hyp_7530 ^ (c * M) * (max C 0 *
          (matrixNormSumDef (φ.suppCoeffDef V) ^ M * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ j * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (h_eq_hyp_1326 φ hφ) (pow_nonneg h_step_hyp_14260 _)
    _ ≤ h_step_hyp_7530 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [coreArithmeticDef_2818, e1, h_step_hyp_40694]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg h_step_hyp_14260 _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 val_fld_3716 (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) h_step_hyp_848
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) val_fld_3716))
    _ = _ := by ring

end Arithmetic2.MilnorWood.Cone
