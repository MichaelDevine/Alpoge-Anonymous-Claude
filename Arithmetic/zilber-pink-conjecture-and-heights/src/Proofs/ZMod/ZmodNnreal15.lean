module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem AuxNs1240.mono {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (h : AuxNs1240 c' sc g) : AuxNs1240 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_step_27655, h_step_49283, h_step_38957, h_step_34540, hlo, h_step_12496, hY⟩ := h
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_5406 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
    nlinarith
  have h_step_23672 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_17974 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos aux_sym_5406), hτ⟩, hK, h_step_27655, le_trans aux_sym_5406 h_step_49283, le_trans h_step_23672 h_step_38957,
    le_trans h_step_23672 h_step_34540, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_12496 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos aux_sym_5406
  nlinarith

theorem AuxNs1240.aux_lem_8318 {c : ℕ} {sc sc₁ : AuxStruct286} {g : aux_sym_6503} (h : AuxNs1240 c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    AuxNs1240 c sc₁ g := by
  unfold AuxNs1240 aux_sym_4585 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem AuxNs5885.aux_sym_189 (w : AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3805 sc (q α) (a α)} {R D ε : ℝ}
    (h : w.AuxNs5885 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (AuxNs273.aux_sym_3481 w.d hy.fin) hy.ht

theorem AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    (h : a = b) : ∃ J' : w.AuxNs3805 sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem AuxNs5885.of_nnreal_lem_487 (w : AuxNs1686) {sc sc' : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3805 sc (q α) (a α)}
    {J' : ∀ α, w.AuxNs3805 sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.AuxNs5885 J R D ε) :
    w.AuxNs5885 J' R D ε := by
  intro X hX
  have e : w.nnrealFinsetDef J' X = w.nnrealFinsetDef J X := by
    simp only [AuxNs1686.nnrealFinsetDef, h]
  rw [e]
  exact hP X hX

end aux_sym_9833
