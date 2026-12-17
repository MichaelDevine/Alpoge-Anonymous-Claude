module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.Measure.MeasureZmodFilterLe33
public import Proofs.Measure.MeasureZmodFilterEq5
public import Proofs.Measure.MeasureZmodFilter8
public import Proofs.Measure.MeasureFilterDistLe27

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs98

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem aux_lem_16506 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    (hst : ∀ α, AuxNs5949 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A₁ A₂ : aux_sym_1797 → ∀ α, ZMod (Q α)) (h₁ : AuxNs2909 (aux_sym_352 X A₁))
    (h₂ : AuxNs2909 (aux_sym_352 X A₂)) {I I₁ : Finset aux_sym_247} (hd : Disjoint I I₁)
    (hI : DependsOn (aux_sym_352 X A₁) (I : Set aux_sym_247)) (hI₁ : DependsOn A₂ (I₁ : Set aux_sym_247)) :
    sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 5 / 2) fun P =>
      ∀ E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
        (∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₁)) (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₂)) ≤
          Real.sqrt 2 * aux_sym_2804 (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁) + 4 * aux_sym_7357.aux_decl_302 sc 3 := by
  have hP1 := MeasureZmodNs66.zmod_dist_le_of_log_lem_7 aux_sym_9897 v aux_sym_6589 ρ₀ hρ J hst hg hQ hQ' aux_sym_5417 hnm X A₁ h₁
  have hP2 := MeasureZmodNs66.zmod_dist_le_of_log_lem_7 aux_sym_9897 v aux_sym_6589 ρ₀ hρ J hst hg hQ hQ' aux_sym_5417 hnm X A₂ h₂
  have hT := AuxNs4458.dist_le_lem_310 aux_sym_9897
    (AuxNs4458.of_zmod_log_lem_9 aux_sym_9897 v ρ₀ hρ J aux_sym_5417 hnm X A₁ h₁)
    (AuxNs4458.of_zmod_log_lem_9 aux_sym_9897 v ρ₀ hρ J aux_sym_5417 hnm X A₂ h₂)
  have h_step_29987 : aux_sym_7357.aux_decl_302 sc 5 / 8 + aux_sym_7357.aux_decl_302 sc 5 / 8 + aux_sym_7357.aux_decl_302 sc 5 / 4 ≤ aux_sym_7357.aux_decl_302 sc 5 / 2 := by linarith
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hP1 hP2) hT) h_step_29987 ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE h_step_37732
  have d1 := h1 E hE h_step_37732
  have d2 := h2 E hE h_step_37732
  have aux_sym_5649 := AuxNs4458.dist_sqrt_le_of_zmod_lem_2 (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_step_3314 : dist ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A₁))
      ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A₂)) ≤
      dist (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁) (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₂) := by
    rw [(w.core P).aux_lem_6748.dist_eq]
    calc _ ≤ dist (zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v) (zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v) +
          dist (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁) (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₂) := dist_lem_19 _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.auxDef_6224 P (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₁)))
    ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A₁))
    ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A₂))
    (w.A.auxDef_6224 P (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A₂)))
  rw [dist_comm ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A₂))] at h4
  linarith

end aux_sym_10207.aux_sym_86.MeasureZmodNs98
