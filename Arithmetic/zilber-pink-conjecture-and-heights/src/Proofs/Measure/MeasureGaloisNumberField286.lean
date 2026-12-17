module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_11017 (p : aux_sym_360 L) : ℝ := (aux_sym_1974 p : ℝ) ^ (ringHomDef_152 p - 1)

structure AuxNs3404 (w : AuxNs1686 L) (c₂ cF : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  aux_sym_7415 : w.AuxNs3444 c₂ sc g
  fld_1131 : c₂ ≤ cF
  T_eq : sc.T = aux_sym_5427 ^ 30
  fld_1559 : 100 ≤ aux_sym_5427
  eta : aux_sym_5427⁻¹ ≤ g.η
  aux_sym_5715 : w.aux_sym_9065 ^ 10 ≤ aux_sym_5427
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ aux_sym_1974 p
  fld_2791 : w.aux_sym_9065 < (aux_sym_1974 p : ℝ)
  aux_sym_6155 : (aux_sym_1974 p : ℝ) ^ Fintype.card w.D ≤ aux_sym_5427
  card : (Fintype.card κ : ℝ) ≤ aux_sym_5427
  log_fld_38 : sc.n * Real.log sc.Y ≤ aux_sym_5427
  iA : κ → ℕ
  fld_1628 : ∀ α, logDef_10 g (iA α) (aux_sym_11017 p) ≤ g.K
  exp_fld_4 : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * aux_sym_5427
  aux_sym_7801 : AuxStruct286
  fld_2865 : aux_sym_7801.ω = sc.ω ∧ aux_sym_7801.n = sc.n ∧ aux_sym_7801.Y = sc.Y ∧ aux_sym_7801.T = sc.T ∧ aux_sym_7801.τ = sc.τ
  U : w.AuxNs4423 aux_sym_7801 σ κ (fun α => nnrealDef_131 g (iA α) (aux_sym_11017 p)) g.β cF
  good : U.aux_sym_8606 sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  fld_1039 : ∃ k : ℕ, Γ = aux_sym_1974 p ^ k
  fld_2857 : (g.β * aux_sym_5427) ^ 3 ≤ (Γ : ℝ)
  fld_1053 : (Γ : ℝ) ≤ (g.β * aux_sym_5427) ^ 4

variable {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def AuxNs3404.AuxNs421 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.aux_sym_7801.Y ^ K.aux_sym_7801.n * (g.β * K.aux_sym_7801.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ aux_sym_5427

def AuxNs3404.logCardDef_6 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.aux_sym_7801.Y ^ K.aux_sym_7801.n * (g.β * K.aux_sym_7801.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ aux_sym_5427

theorem AuxNs3404.aux_lem_10108 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {N : ℕ} (h : K.AuxNs421 N) : K.logCardDef_6 N := by
  obtain ⟨aux_sym_6804, hdvd, aux_sym_8976, aux_sym_5417⟩ := h
  refine ⟨aux_sym_6804, ?_, aux_sym_5417⟩
  have h_step_44099 : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact aux_sym_6804 (by simpa using hdvd)
  have h_step_1785 : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_44099
  have h_step_52442 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ h_step_1785
  have h_step_45970 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.aux_sym_7801.Y ^ K.aux_sym_7801.n * (g.β * K.aux_sym_7801.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans h_step_45970
  · exact (le_mul_of_one_le_right h0.le h_step_52442).trans aux_sym_8976

theorem AuxNs3404.aux_lem_28808 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {N : κ → ℕ} (h : ∀ α, K.logCardDef_6 (N α)) :
    K.U.aux_sym_7570 N := by
  intro α
  obtain ⟨aux_sym_6804, aux_sym_8976, aux_sym_5417⟩ := h α
  refine ⟨aux_sym_6804, aux_sym_8976, ?_⟩
  have h1 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have h_step_38790 : aux_sym_5427 ≤ aux_sym_5427 ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.fld_2865.2.2.2.1, K.T_eq]
  linarith

def AuxNs3404.algHomNnrealDef_10 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {ν : Type} (aux_sym_4014 : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, AuxNs5949 sc.n (a i) ∧ g.AuxNs4445 (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.logCardDef_6 (aux_sym_4014 γ)

theorem AuxNs3404.aux_lem_21933 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {N : κ → ℕ} (h : ∀ α, K.AuxNs421 (N α)) :
    K.U.aux_sym_7570 N :=
  K.aux_lem_28808 fun α => K.aux_lem_10108 (h α)

end aux_sym_9833.Field.AuxNs305.AuxNs6869
