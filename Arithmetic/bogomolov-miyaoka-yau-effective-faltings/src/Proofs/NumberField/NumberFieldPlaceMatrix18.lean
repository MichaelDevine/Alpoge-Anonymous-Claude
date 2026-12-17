import Proofs.Scheme.SchemeNumberFieldKaehler
import Proofs.Scheme.IntegralSchemeIntermediateField
import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9

def auxDef_11391 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => 4 * (aux_sym_2928 Ω F - 1) * C.la ≤ aux_sym_2928 Ω F * C.aux_sym_5702

def AuxNs1902 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K), 2 ≤ aux_sym_2928 k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def AuxNs73 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (β : aux_sym_3292 L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → AuxNs3290 β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    aux_sym_6360 (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ aux_sym_113 (Val.aux_decl_53 β.1) (Loc.aux_decl_144 (Loc.auxDef_5613 C.X β.1) (Loc.aux_decl_65 C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] (g : ℕ) (v : AbsoluteValue aux_sym_7787 ℝ) (X : Frame aux_sym_7787 K) {s : ℕ}
  (b : Fin s → aux_sym_7787) (N : ℕ)

def aux_decl_357 (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def AuxNs258 (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def AuxNs397 (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, AuxNs258 X (aux_sym_3661.aux_sym_3628 v X b N) (a i)) →
  Real.exp y * iSupDef_4 v X b N 32 (fun i => aux_decl_357 X (a i)) ≤ 1

def matrixDetExpDef_2 (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, AuxNs258 X (fun w φ =>
    ∀ V : ValuationSubring K, algHomDef_30 V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) aux_sym_7787),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, algHomDef_30 V v → auxDef_7111 X V 32 (e j)) ∧
      (∀ i, aux_decl_357 X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def aux_sym_6503 (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset aux_sym_7787), LinearIndependent aux_sym_7787 f ∧
  Submodule.span aux_sym_7787 (.range f) = X.R w 0 ∧ numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, AuxStruct101 E a) →
    T.aux_sym_134 (fun v => -Real.log (iSupDef_4 v X b N w f)) = finrank ℚ E * V

end

def numberFieldFinrankFinsetDef_5 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
  ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V₁ V₂ : ℝ) (Z : Finset aux_sym_7787), AuxStruct207 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ aux_sym_6503 X b (33 * N₀ ^ 2) 1 V₁ ∧ aux_sym_6503 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, AuxStruct101 E a) → (∀ v ∈ S, AuxNs397 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def logDef_84 : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ numberFieldDef_40 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s : ℕ)
  (b : Fin s → aux_sym_7787) (v : AbsoluteValue aux_sym_7787 ℝ) (y : ℝ), AuxStruct207 C X b N₀ → IsNonarchimedean v → matrixDetExpDef_2 g v X y →
    AuxNs397 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def placeLogDef : Prop := aux_sym_3661.ringHomDef_95 fun E K _ _ _ _ _ C j => ∀ (X : Frame aux_sym_7787 K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue aux_sym_7787 ℝ), 2 ≤ aux_sym_2928 aux_sym_7787 K → X.x ∈ Set.range j → AuxNs9.AuxNs4698 v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    schemeLinIndepSumDef C (l.maximalIdeal.valuation E).valuationSubring n →
      matrixDetExpDef_2 (aux_sym_2928 aux_sym_7787 K) v X (-(n * Real.log (v (up q))))

def AuxNs291 : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  aux_sym_3661.ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787)
    (V : ℝ), aux_sym_2928 aux_sym_7787 K = g → (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → AuxStruct207 P X b N₀ → aux_sym_6503 X b N w V →
      finrank ℚ F * (V + A) ∈ aux_sym_5639 C w ∧ ∀ h ∈ aux_sym_5639 C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end aux_sym_5167.AuxNs6225.AuxNs1402
