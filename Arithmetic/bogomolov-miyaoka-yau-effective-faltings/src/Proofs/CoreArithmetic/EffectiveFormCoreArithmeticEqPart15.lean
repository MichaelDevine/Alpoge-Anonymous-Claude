import Proofs.CombinatoricsGraph.EffectiveFormCombinatoricsGraphEq
noncomputable section
namespace Arithmetic2.EffectiveForm
open scoped Classical

namespace CombinatoricsGraphNs210
variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type}

theorem core_arithmetic_eq_lem_12454 {f g : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : CombinatoricsGraphNs4 V f) (e : ∀ π τ, g π τ = f π τ) : CombinatoricsGraphNs4 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem sum_eq_lem_36 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem core_arithmetic_prop_lem_2862 {f a b : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h₁ : CombinatoricsGraphNs V a) (h₂ : CombinatoricsGraphNs V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : CombinatoricsGraphNs4 V f := by
  obtain ⟨I, S, hS, matrix_linear_eq_lem_13958⟩ := h₁
  obtain ⟨J, T, hT, artin_galois_le_lem_2990⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]⟩⟩
  rw [artin_galois_le_lem_2990, h0]
  simp

theorem core_arithmetic_lt_lem_560 {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : CombinatoricsGraphNs4 V f) : ∃ a b : ∀ π, ConvexMeasureNs42 (V π) → ℝ, CombinatoricsGraphNs V a ∧ CombinatoricsGraphNs V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact witt_subspace_lt_of_matrix_det_lem τ.v _ (e π τ).1

theorem core_arithmetic_le_lem_5108 {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : CombinatoricsGraphNs4 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := core_arithmetic_lt_lem_560 h
  rw [e]
  exact div_nonneg (h₁.tensor_liouville_le_lem_6 π τ) (hb π τ).le

theorem core_arithmetic_eq_lem_18442 (ha : ArtinGaloisStruct668) {P' : Type} [PolynomialRingsNs10 P'] {ρ : P' → P} {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : CombinatoricsGraphNs4 V f)
    (t : ArtinGaloisNs2378 ρ) : CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := core_arithmetic_lt_lem_560 h
  exact core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.pull ha h₁ t) (CombinatoricsGraphNs.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem core_arithmetic_eq_lem_12186 (ha : ArtinGaloisStruct668) {f g : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (hf : CombinatoricsGraphNs4 V f) (hg : CombinatoricsGraphNs4 V g) :
    CombinatoricsGraphNs4 V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := core_arithmetic_lt_lem_560 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := core_arithmetic_lt_lem_560 hg
  refine core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.mul ha h₁ h₃) (CombinatoricsGraphNs.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem core_arithmetic_eq_lem_20820 (ha : ArtinGaloisStruct668) {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (hf : CombinatoricsGraphNs4 V f) : CombinatoricsGraphNs4 V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : CombinatoricsGraphNs V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : CombinatoricsGraphNs V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.mul ha hB (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha (ha.ite hS ha.zero ha.one)))
    (CombinatoricsGraphNs.max ha hA (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (witt_subspace_lt_of_matrix_det_lem τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem core_arithmetic_eq_lem_7570 (ha : ArtinGaloisStruct668) {f g : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (hf : CombinatoricsGraphNs4 V f) (hg : CombinatoricsGraphNs4 V g) :
    CombinatoricsGraphNs4 V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := core_arithmetic_lt_lem_560 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := core_arithmetic_lt_lem_560 hg
  refine core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.max ha (CombinatoricsGraphNs.mul ha h₁ h₄) (CombinatoricsGraphNs.mul ha h₃ h₂)) (CombinatoricsGraphNs.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem prod_mem_lem_20 (ha : ArtinGaloisStruct668) {I : P → Type} {F : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} (hI : FewOptimal I)
    (hF : CombinatoricsGraphNs4 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    CombinatoricsGraphNs4 V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := core_arithmetic_lt_lem_560 hF
  refine core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.sum_prod_mem_of_mvpoly_poly_lem ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (CombinatoricsGraphNs.sum_prod_mem_of_mvpoly_poly_lem ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end CombinatoricsGraphNs210
end Arithmetic2.EffectiveForm
