module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.CoreArithmetic.CorollariesNormLe1180
public import Proofs.CombinatoricsGraph.ModularFormCombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private theorem matrix_linear_prop_lem_906 (p : ℕ) :
    PolynomialRingsNs2194 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem PolynomialRingsNs2194.core_arithmetic_eq_lem_220 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : PolynomialRingsNs2194 p B f φ) (c : ℂ) :
    PolynomialRingsNs2194 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem PolynomialRingsNs2194.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : PolynomialRingsNs2194 p a f φ) (hg : PolynomialRingsNs2194 p b g ψ) :
    PolynomialRingsNs2194 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.has_sum_sum_mem_lem_10 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem core_arithmetic_exists_of_prime_zmod_lem_2 (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (matrixZmodPrimeDef p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      PolynomialRingsNs2194 p B (fun z => ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, matrix_linear_eq_lem_5150⟩ := h_le_hyp_7008 k p v core_arithmetic_eq_lem_15176
  have h1 := matrix_linear_eq_lem_5150.core_arithmetic_eq_lem_220 c
  have h_le_hyp_9114 : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using matrix_linear_prop_lem_906 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ m ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (h_le_hyp_9114 _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem prod_zmod_mem_of_prime_lem_4 (h_mem_hyp_660 : IsPrimeZmodEqPred4) (k : Fin 3) (p : ℕ) [Fact p.Prime] {ι : Type}
    (S : Finset ι) (v : ι → Fin 2 → ZMod p) (c : ι → ℂ) (μ : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    ∏ i ∈ S, ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) (γ • z) - c i) ^ μ =
      ∏ i ∈ S, ((abelianHeightsDef_274 k p : ℂ) *
        absZmodDef_24 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z - c i) ^ μ := by
  have h1 : γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
    change γ.1.map (Int.castRingHom (ZMod p)) * (γ⁻¹).1.map (Int.castRingHom (ZMod p)) = 1
    rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h_mem_hyp_660 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec]

theorem prod_exists_of_prime_zmod_lem (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (matrixZmodPrimeDef p : Set ℂ) ⊆ A) {ι : Type} (S : Finset ι)
    (v : ι → Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ S, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ PolynomialRingsNs2194 p B
      (fun z => ∏ i ∈ S, ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i) ^ μ) φ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using matrix_linear_prop_lem_906 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i S hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => core_arithmetic_eq_lem_15176 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := core_arithmetic_exists_of_prime_zmod_lem_2 h_le_hyp_7008 k A hA
      (core_arithmetic_eq_lem_15176 i (Finset.mem_insert_self i S)) (hc i (Finset.mem_insert_self i S)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

theorem norm_prod_le_of_prime_zmod_lem (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {ι : Type} (S : Finset ι) (v : ι → Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (μ : ℕ)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (z₀ : ℍ) (hz₀ : c i₀ = abelianHeightsDef_274 k p * absZmodDef_24 k p (v i₀) z₀) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z z₀ ≤ ε →
      ‖∏ i ∈ S, ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i) ^ μ‖ ≤ C * ε ^ μ := by
  classical
  have h_step_hyp_43588 : ∀ i ∈ S, MDiff fun z => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i :=
    fun i hi => (h_le_hyp_7008 k p (v i) (core_arithmetic_eq_lem_15176 i hi)).choose_spec.2.1.sub mdifferentiable_const
  set f : ℍ → ℂ := fun z => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i₀) z - c i₀ with hf
  have core_arithmetic_eq_zero_lem_46 : f z₀ = 0 := by simp only [hf, hz₀, sub_self]
  obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ := norm_le_lem_1180 (h_step_hyp_43588 i₀ hi₀) z₀
  set h_step_hyp_45136 : ℍ → ℂ := fun z => ∏ i ∈ S.erase i₀,
    ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i) ^ μ with h_step_hyp_27614
  have h_le_hyp_12520 : Continuous h_step_hyp_45136 := continuous_finsetProd _ fun i hi =>
    (h_step_hyp_43588 i (Finset.mem_of_mem_erase hi)).continuous.pow _
  obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 h_le_hyp_12520 z₀ 1 one_pos
  refine ⟨(max C₁ 0) ^ μ * (‖h_step_hyp_45136 z₀‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
  have core_arithmetic_exists_lem_828 : 0 ≤ dist z z₀ := dist_nonneg
  have hz₁ : dist z z₀ < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
  have hz₂ : dist z z₀ < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
  have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
    calc ‖f z‖ = ‖f z - f z₀‖ := by rw [core_arithmetic_eq_zero_lem_46, sub_zero]
      _ ≤ C₁ * dist z z₀ := hC₁ z hz₁
      _ ≤ max C₁ 0 * dist z z₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) core_arithmetic_exists_lem_828
      _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
  have h_norm_le_hyp_36 : ‖h_step_hyp_45136 z‖ ≤ ‖h_step_hyp_45136 z₀‖ + 1 := by
    have h := hR₂ z hz₂
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (h_step_hyp_45136 z) (h_step_hyp_45136 z₀)]
  have hsplit : ∏ i ∈ S, ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i) ^ μ =
      f z ^ μ * h_step_hyp_45136 z :=
    (Finset.mul_prod_erase S (fun i => ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (v i) z - c i) ^ μ)
      hi₀).symm
  rw [hsplit, norm_mul, norm_pow]
  calc ‖f z‖ ^ μ * ‖h_step_hyp_45136 z‖ ≤ (max C₁ 0 * ε) ^ μ * (‖h_step_hyp_45136 z₀‖ + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_norm_le_hyp_36 (norm_nonneg _)
          (pow_nonneg (mul_nonneg (le_max_right _ _) (core_arithmetic_exists_lem_828.trans hz)) _)
    _ = (max C₁ 0) ^ μ * (‖h_step_hyp_45136 z₀‖ + 1) * ε ^ μ := by rw [mul_pow]; ring

end Corollaries
