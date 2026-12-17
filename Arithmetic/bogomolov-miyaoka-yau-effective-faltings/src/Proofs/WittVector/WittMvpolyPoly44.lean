module
public import Proofs.WittVector.WittMvpolyPolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

namespace AuxNs347

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : AuxNs347 ι κ c p)
  (K : Type) [Field K]

private def polyDef_161 {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem aux_eq_lem_7050 {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    polyDef_161 e i q * polyDef_161 e' i' q' = polyDef_161 (e + e') (i + i') (q * q') := by
  simp only [polyDef_161, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem aux_eq_lem_8758 {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : aux_sym_87 dep) :
    aux_sym_377 p ω m = a * aux_sym_377 p ω₁ m + b * aux_sym_377 p ω₂ m := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_179 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : aux_sym_384 dep) :
    aux_sym_377 p ω (Finsupp.single v 1) = ω v.1.1 * aux_sym_3308 p v := by
  simp [aux_sym_377, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem aux_eq_zero_lem_1787 {ν : Type} {dep : ν → ℕ} (m : aux_sym_87 dep) :
    aux_sym_377 p (0 : ν → ℝ) m = 0 := by
  simp [aux_sym_377, Finsupp.weight_apply]

private theorem aux_le_lem_1564 {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_mem_lem_1404 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Q := 0) (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

private def aux_sym_2034 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def aux_sym_8296 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def AuxNs2920 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (AuxNs536 K 2 ι))) (m : aux_sym_87 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : AuxNs536 K 2 ι), F = polyDef_161 e i q ∧
    (e : ℝ) = p * aux_sym_377 p (aux_sym_2034 (κ := κ)) m ∧ (i : ℝ) = p * aux_sym_377 p (aux_sym_8296 (κ := κ)) m ∧
      q ∈ submoduleDef_45 p _ K τ (aux_sym_377 p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem of_option_lem_21 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    AuxNs2920 p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [polyDef_161], by simp [aux_sym_377], by simp [aux_sym_377], by
    simpa [aux_sym_377] using aux_mem_lem_1404 K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem AuxNs2920.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : AuxNs2920 p K τ ω F m) (h' : AuxNs2920 p K τ ω F' m') :
    AuxNs2920 p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, aux_sym_7719, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', aux_eq_lem_7050 .., ?_, ?_, ?_⟩
  · simp only [aux_sym_377, map_add] at he aux_sym_7719 ⊢
    push_cast
    rw [he, aux_sym_7719]
    ring
  · simp only [aux_sym_377, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [aux_sym_377, map_add] using aux_sym_3570 hq hq'

private theorem finsupp_of_coeff_option_lem (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittMvpolyAevalDef_2 p K (S.ρ b)).coeff 0 ∈ submoduleDef_45 p _ K τ (c * t₀ / p))
    (v : aux_sym_384 fun _ : ι ⊕ Option κ => 2) :
    AuxNs2920 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.wittPolyCoeffDef_2 K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [wittPolyCoeffDef_2, polyDef_161, aux_sym_3790, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [finsupp_eq_lem_179, aux_sym_2034, hl]
    · simp [finsupp_eq_lem_179, aux_sym_8296, hl]
    · refine aux_sym_6919.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_179]
      simp only [hl, Sum.elim_inl]
      exact (finsupp_eq_lem_179 (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [wittPolyCoeffDef_2, polyDef_161, WittVector.teichmuller_coeff_zero]
      · simp [finsupp_eq_lem_179, aux_sym_2034, hl]
      · simp only [finsupp_eq_lem_179, aux_sym_8296, aux_sym_3308, hl, hj']
        field_simp
        simp
      · simpa [finsupp_eq_lem_179, hl] using aux_mem_lem_1404 K τ
    · refine Or.inl ?_
      simp only [wittPolyCoeffDef_2]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittMvpolyAevalDef_2 p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [wittPolyCoeffDef_2, WittVector.teichmuller_coeff_zero, polyDef_161, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [finsupp_eq_lem_179, aux_sym_2034, aux_sym_3308, hl, hj']
        field_simp
        simp
      · simp [finsupp_eq_lem_179, aux_sym_8296, hl]
      · refine aux_le_lem_1564 K (le_of_eq ?_) (hρ b)
        simp [finsupp_eq_lem_179, aux_sym_3308, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [wittPolyCoeffDef_2]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem aux_sym_2943 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittMvpolyAevalDef_2 p K (S.ρ b)).coeff 0 ∈ submoduleDef_45 p _ K τ (c * t₀ / p))
    (m : aux_sym_87 fun _ : ι ⊕ Option κ => 2) :
    AuxNs2920 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.wittPolyCoeffDef_2 K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using of_option_lem_21 K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using of_option_lem_21 K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (finsupp_of_coeff_option_lem S K τ t₀ hρ v)

private theorem poly_coeff_mem_of_option_lem (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (wittMvpolyAevalDef_2 p K S.Δ).coeff 0 ∈ submoduleDef_45 p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (wittMvpolyAevalDef_2 p K (S.ρ b)).coeff 0 ∈ submoduleDef_45 p _ K τ (c * t₀ / p))
    (m : aux_sym_87 fun _ : ι ⊕ Option κ => 2)
    (hm₁ : aux_sym_377 p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : aux_sym_377 p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((wittMvpolyAevalDef_2 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.wittPolyCoeffDef_2 K) (monomial m 1)).coeff j)) ∈ submoduleDef_45 p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases aux_sym_2943 S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, polyDef_161, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h_step_48618
  swap
  · simp
  subst h_step_48618
  have h_step_3961 : (j : ℝ) < p := Nat.cast_lt.2 hj
  have h_step_37025 := aux_eq_lem_8758 (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := aux_sym_2034 (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [aux_sym_2034]; ring) m
  have h_step_14073 := aux_eq_lem_8758 (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := aux_sym_8296 (κ := κ)) (ω₂ := aux_sym_2034 (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [aux_sym_2034, aux_sym_8296]) m
  set y := aux_sym_377 p (aux_sym_2034 (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_step_6908 : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le h_step_6908, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine aux_le_lem_1564 K ?_ (aux_sym_3570 hq (aux_mem_lem_1507 hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub h_step_6908]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end AuxNs347

open AuxNs347

theorem aux_lem_14533 : auxDef_11064 := by
  intro hcf h_step_12413 ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.mvpoly_fld_9 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.mvpoly_fld_4 b) ht₀ fun l => (hτ l).2).1
  have h₁ := h_step_12413 ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := h_step_12413 ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (aux_sym_6919.2 fun a _ => (aux_eq_zero_lem_1787 a).le)
  rw [aux_decl_93, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (AuxNs536 K 2 ι)) =>
      Polynomial.eval ((wittMvpolyAevalDef_2 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        submoduleDef_45 p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have h_step_16576 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_16576, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (poly_coeff_mem_of_option_lem S K τ t₀ γ ht₀ hΔ hρ m
    (aux_sym_6919.1 h₁ m hm) (aux_sym_6919.1 h₂ m hm) (Finset.mem_range.1 hj))

end aux_sym_5167.aux_sym_3096.aux_sym_7037
