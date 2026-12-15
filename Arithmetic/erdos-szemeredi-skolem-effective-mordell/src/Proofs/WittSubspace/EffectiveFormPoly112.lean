module
public import Proofs.WittSubspace.EffectiveFormWittSubspaceNs56

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

namespace WittSubspaceNs56

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : WittSubspaceNs56 ι κ c p)
  (K : Type) [Field K]

private def polyDef_112 {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem witt_subspace_eq_lem_1506 {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    polyDef_112 e i q * polyDef_112 e' i' q' = polyDef_112 (e + e') (i + i') (q * q') := by
  simp only [polyDef_112, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1870 {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω m = a * deg_ne_lem p ω₁ m + b * deg_ne_lem p ω₂ m := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem prime_le_lem_106 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : ConvexMeasureNs106 dep) :
    deg_ne_lem p ω (Finsupp.single v 1) = ω v.1.1 * val_iff_lem_160 p v := by
  simp [deg_ne_lem, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_zero_lem_226 {ν : Type} {dep : ν → ℕ} (m : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (0 : ν → ℝ) m = 0 := by
  simp [deg_ne_lem, Finsupp.weight_apply]

private theorem matrix_linear_le_of_prime_lem_10 {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_mem_of_prime_lem_20 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Q := 0) (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

private def wittSubspaceDef_214 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def polyDef_108 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def WittSubspaceNs484 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (MatrixLinearNs166 K 2 ι))) (m : CombinatoricsGraphNs4 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : MatrixLinearNs166 K 2 ι), F = polyDef_112 e i q ∧
    (e : ℝ) = p * deg_ne_lem p (wittSubspaceDef_214 (κ := κ)) m ∧ (i : ℝ) = p * deg_ne_lem p (polyDef_108 (κ := κ)) m ∧
      q ∈ IsSubmoduleAbsLePred p _ K τ (deg_ne_lem p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_prop_lem_332 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    WittSubspaceNs484 p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [polyDef_112], by simp [deg_ne_lem], by simp [deg_ne_lem], by
    simpa [deg_ne_lem] using witt_subspace_mem_of_prime_lem_20 K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem WittSubspaceNs484.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : WittSubspaceNs484 p K τ ω F m) (h' : WittSubspaceNs484 p K τ ω F' m') :
    WittSubspaceNs484 p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, matrix_linear_eq_zero_lem_1192, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', witt_subspace_eq_lem_1506 .., ?_, ?_, ?_⟩
  · simp only [deg_ne_lem, map_add] at he matrix_linear_eq_zero_lem_1192 ⊢
    push_cast
    rw [he, matrix_linear_eq_zero_lem_1192]
    ring
  · simp only [deg_ne_lem, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [deg_ne_lem, map_add] using witt_subspace_mem_lem_190 hq hq'

private theorem witt_subspace_eq_of_coeff_lem_12 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0 ∈ IsSubmoduleAbsLePred p _ K τ (c * t₀ / p))
    (v : ConvexMeasureNs106 fun _ : ι ⊕ Option κ => 2) :
    WittSubspaceNs484 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.wittTeichmullerDef K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [wittTeichmullerDef, polyDef_112, threeSiteGhzOrWittVar, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [prime_le_lem_106, wittSubspaceDef_214, hl]
    · simp [prime_le_lem_106, polyDef_108, hl]
    · refine supp_iff_lem_50.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), prime_le_lem_106]
      simp only [hl, Sum.elim_inl]
      exact (prime_le_lem_106 (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [wittTeichmullerDef, polyDef_112, WittVector.teichmuller_coeff_zero]
      · simp [prime_le_lem_106, wittSubspaceDef_214, hl]
      · simp only [prime_le_lem_106, polyDef_108, val_iff_lem_160, hl, hj']
        field_simp
        simp
      · simpa [prime_le_lem_106, hl] using witt_subspace_mem_of_prime_lem_20 K τ
    · refine Or.inl ?_
      simp only [wittTeichmullerDef]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [wittTeichmullerDef, WittVector.teichmuller_coeff_zero, polyDef_112, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [prime_le_lem_106, wittSubspaceDef_214, val_iff_lem_160, hl, hj']
        field_simp
        simp
      · simp [prime_le_lem_106, polyDef_108, hl]
      · refine matrix_linear_le_of_prime_lem_10 K (le_of_eq ?_) (hρ b)
        simp [prime_le_lem_106, val_iff_lem_160, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [wittTeichmullerDef]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem witt_subspace_eq_of_coeff_lem_4 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0 ∈ IsSubmoduleAbsLePred p _ K τ (c * t₀ / p))
    (m : CombinatoricsGraphNs4 fun _ : ι ⊕ Option κ => 2) :
    WittSubspaceNs484 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.wittTeichmullerDef K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using witt_subspace_prop_lem_332 K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using witt_subspace_prop_lem_332 K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (witt_subspace_eq_of_coeff_lem_12 S K τ t₀ hρ v)

private theorem poly_prop_of_coeff_lem_2 (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (wittMvpolyPolyDef_30 p K S.Δ).coeff 0 ∈ IsSubmoduleAbsLePred p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0 ∈ IsSubmoduleAbsLePred p _ K τ (c * t₀ / p))
    (m : CombinatoricsGraphNs4 fun _ : ι ⊕ Option κ => 2)
    (hm₁ : deg_ne_lem p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : deg_ne_lem p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.wittTeichmullerDef K) (monomial m 1)).coeff j)) ∈ IsSubmoduleAbsLePred p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases witt_subspace_eq_of_coeff_lem_4 S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, polyDef_112, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h_le_hyp_13486
  swap
  · simp
  subst h_le_hyp_13486
  have h_le_hyp_1098 : (j : ℝ) < p := Nat.cast_lt.2 hj
  have h_step_hyp_41974 := witt_subspace_eq_lem_1870 (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := wittSubspaceDef_214 (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [wittSubspaceDef_214]; ring) m
  have h_eq_hyp_2472 := witt_subspace_eq_lem_1870 (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := polyDef_108 (κ := κ)) (ω₂ := wittSubspaceDef_214 (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [wittSubspaceDef_214, polyDef_108]) m
  set y := deg_ne_lem p (wittSubspaceDef_214 (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_le_hyp_1870 : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le h_le_hyp_1870, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine matrix_linear_le_of_prime_lem_10 K ?_ (witt_subspace_mem_lem_190 hq (abs_mem_lem_232 hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub h_le_hyp_1870]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end WittSubspaceNs56

open WittSubspaceNs56

theorem witt_subspace_eq_lem_1540 : IsWittSubspaceEqPred1240 := by
  intro hcf h_step_hyp_14074 ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.tot_deg_le_fld_10 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.tot_deg_le_fld_2 b) ht₀ fun l => (hτ l).2).1
  have h₁ := h_step_hyp_14074 ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := h_step_hyp_14074 ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (supp_iff_lem_50.2 fun a _ => (witt_subspace_eq_zero_lem_226 a).le)
  rw [norm_le_of_sum_lem, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (MatrixLinearNs166 K 2 ι)) =>
      Polynomial.eval ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        IsSubmoduleAbsLePred p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have h_step_hyp_18768 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_hyp_18768, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (poly_prop_of_coeff_lem_2 S K τ t₀ γ ht₀ hΔ hρ m
    (supp_iff_lem_50.1 h₁ m hm) (supp_iff_lem_50.1 h₂ m hm) (Finset.mem_range.1 hj))

end Arithmetic2.CurveReduction.EffectiveForm
