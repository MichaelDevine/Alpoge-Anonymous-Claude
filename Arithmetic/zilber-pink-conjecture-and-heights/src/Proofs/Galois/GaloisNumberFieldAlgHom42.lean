module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.ZMod.ZmodNnreal15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1686

theorem AuxNs3444.mono (w : AuxNs1686 L) {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (h : w.AuxNs3444 c' sc g) :
    w.AuxNs3444 c sc g := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  exact ⟨aux_sym_9833.AuxNs1240.mono hcc h.1, AuxNs5751.aux_lem_21635 w h.2 aux_sym_9572 hcc⟩

theorem AuxNs3444.aux_lem_8318 (w : AuxNs1686 L) {c : ℕ} {sc sc₁ : AuxStruct286} {g : aux_sym_6503} (h : w.AuxNs3444 c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.AuxNs3444 c sc₁ g := by
  unfold AuxNs1686.AuxNs3444 AuxNs1686.AuxNs5751 AuxNs1240 aux_sym_4585 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem AuxNs3805.eq_of_nnreal_lem_420 (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) (h : a = b) : ∃ J' : w.AuxNs3805 sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end AuxNs1686

theorem AuxNs5885.aux_sym_189 (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3805 sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.AuxNs5885 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (∀ α, aux_sym_8728 w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.aux_sym_5700 _ hy.fin) hy.ht

theorem AuxNs5885.of_nnreal_lem_487 (w : AuxNs1686 L) {sc sc' : AuxStruct286} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3805 sc β (q α) (a α)}
    {J' : ∀ α, w.AuxNs3805 sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.AuxNs5885 J R D ε) :
    w.AuxNs5885 J' R D ε := by
  intro X hX
  have e : w.nnrealFinsetDef J' X = w.nnrealFinsetDef J X := by
    simp only [AuxNs1686.nnrealFinsetDef, h]
  rw [e]
  exact hP X hX

end aux_sym_9833.Field.AuxNs305
