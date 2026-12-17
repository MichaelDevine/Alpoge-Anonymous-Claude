import Proofs.Finset.FinsetCardISup
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace AuxNs1565
variable {P : Type} [AuxNs32 P] {V : P → Type}

theorem aux_lem_16172 {f g : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f) (e : ∀ π τ, g π τ = f π τ) : aux_sym_87 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem aux_lem_332 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem aux_lem_24488 {f a b : ∀ π, AuxNs147 (V π) → ℝ} (h₁ : aux_sym_25 V a) (h₂ : aux_sym_25 V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : aux_sym_87 V f := by
  obtain ⟨I, S, hS, aux_sym_10896⟩ := h₁
  obtain ⟨J, T, hT, aux_sym_8738⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, aux_sym_10896, aux_sym_8738]⟩⟩
  rw [aux_sym_8738, h0]
  simp

theorem aux_lem_21166 {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f) : ∃ a b : ∀ π, AuxNs147 (V π) → ℝ, aux_sym_25 V a ∧ aux_sym_25 V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact i_sup_lt_lem_6 τ.v _ (e π τ).1

theorem aux_le_lem_7938 {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := aux_lem_21166 h
  rw [e]
  exact div_nonneg (h₁.aux_sym_189 π τ) (hb π τ).le

theorem aux_lem_23942 (ha : aux_decl_1014) {P' : Type} [AuxNs32 P'] {ρ : P' → P} {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f)
    (t : AuxNs5212 ρ) : aux_sym_87 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := aux_lem_21166 h
  exact aux_lem_24488 (aux_sym_25.pull ha h₁ t) (aux_sym_25.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem aux_lem_15800 (ha : aux_decl_1014) {f g : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_87 V f) (hg : aux_sym_87 V g) :
    aux_sym_87 V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := aux_lem_21166 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := aux_lem_21166 hg
  refine aux_lem_24488 (aux_sym_25.mul ha h₁ h₃) (aux_sym_25.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem aux_lem_26928 (ha : aux_decl_1014) {f : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_87 V f) : aux_sym_87 V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : aux_sym_25 V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : aux_sym_25 V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine aux_lem_24488 (aux_sym_25.mul ha hB (aux_sym_25.aux_sym_299 ha (ha.ite hS ha.zero ha.one)))
    (aux_sym_25.max ha hA (aux_sym_25.aux_sym_299 ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (i_sup_lt_lem_6 τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem aux_lem_9720 (ha : aux_decl_1014) {f g : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_87 V f) (hg : aux_sym_87 V g) :
    aux_sym_87 V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := aux_lem_21166 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := aux_lem_21166 hg
  refine aux_lem_24488 (aux_sym_25.max ha (aux_sym_25.mul ha h₁ h₄) (aux_sym_25.mul ha h₃ h₂)) (aux_sym_25.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem prod_lem_5 (ha : aux_decl_1014) {I : P → Type} {F : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (hF : aux_sym_87 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    aux_sym_87 V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := aux_lem_21166 hF
  refine aux_lem_24488 (aux_sym_25.aux_decl_100 ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (aux_sym_25.aux_decl_100 ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end AuxNs1565
end aux_sym_5167.aux_sym_7037
