module
public import Proofs.NumberField.NumberFieldMvpolyMatrix37

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

def derivationAevalDef : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs210 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : aux_sym_3661 𝒞 g) (E : AuxNs1828)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aux_sym_1508 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.AuxNs302 s → s ≤ e → AuxNs4317 e E w (.inl a₀) (.inl ∘ T) aux_sym_1508 x v → 𝓗.aevalDef x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → aux_sym_6190 (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.aevalDef w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, aux_sym_3661.AuxNs410 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def AuxNs4413 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs210 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : aux_sym_3661 𝒞 g) (E : AuxNs1828)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aux_sym_1508 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.AuxNs302 s → s ≤ e → AuxNs4317 e E w (.inl a₀) (.inl ∘ T) aux_sym_1508 x v → aux_sym_6190 (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), auxDef_13659 (fun c q => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) c q.2) col ∧
      auxDef_13659 (fun c q => 𝓗.aux_sym_71 x a₀ (v q.1) c q.2) col

def AuxNs4623 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs210 G → ∀ (e : ℕ) (E : AuxNs1828) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.AuxStruct302 e w → AuxNs3351 w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def auxDef_7354 : Prop := ∀ (s aux_sym_9204 g n k k₁ : ℕ) (m c e d' X aux_sym_4818 h_step_37613 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ aux_sym_9204 → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ aux_sym_4818 →
  2 * hπ + (k * (m - 1) - 1 / (aux_sym_2476 g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_step_37613) / (aux_sym_9204 + 1) + c →
  hG / e ≤ (m + 1 + 1 / (aux_sym_9204 + 1 : ℝ)) * X + aux_sym_4818 + c →
  (g + 2 - 1 / (aux_sym_2476 g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (aux_sym_2476 g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  h_step_37613 ≤ s * (aux_sym_4818 + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * aux_sym_4818 + 10 * (s + 1) ^ 3 * (c + 1)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
