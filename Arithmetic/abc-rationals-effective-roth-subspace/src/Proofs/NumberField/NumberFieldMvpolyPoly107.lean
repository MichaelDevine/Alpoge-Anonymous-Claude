import Proofs.MvPolynomial.MvpolyPolyPowerSeries16

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open Polynomial NumberField

def AuxNs336 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((polySumDef (aux_sym_8528.aux_sym_10132 d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (polySumDef (aux_sym_8528.aux_sym_10132 d x₀))))

def auxDef_9398 {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ listDef_51 γ, PowerSeries.coeff 0 f = 0 → f = 0

def auxDef_7086 {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def numberFieldPowerSeriesFinrankDef : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  auxDef_9398 (aux_sym_8528.aux_sym_10132 d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    polySumDef (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (AuxNs336 x₀ u)

def AuxNs5515 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      auxDef_9398 (aux_sym_8528.aux_sym_10132 d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) u f : F) ≤ 1) →
    w (AuxNs336 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (AuxNs336 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ≠ 0 → padicNorm q (auxDef_7086
            (aux_sym_8528.aux_sym_10132 d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (aux_sym_8528.aux_sym_10132 d x₀) f)) < 1) →
        w x₀ = 1 → w (AuxNs336 x₀ u) < 1

def numberFieldMatrixDetDef_6 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, auxDef_9398 (aux_sym_8528.aux_sym_10132 d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (AuxNs336 x₀ (v b))).det ≠ 0

def AuxNs4575 : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, auxDef_12480 q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      auxDef_12480 q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def numberFieldMvpolyMatrixDef_50 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, auxDef_9398 (aux_sym_8528.aux_sym_10132 d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ∧ ∀ b, V b l / x l =
      auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) (v b) f) →
  matrixDetLogDef x V (s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| /
      d) - aux_sym_471 d)

def AuxNs522 : Prop := AuxNs6102 → polyPowerSeriesCoeffDef_10 → numberFieldPowerSeriesFinrankDef
def AuxNs2497 : Prop := AuxNs6102 → numberFieldPowerSeriesFinrankDef → polyPowerSeriesPrimeDef → polyPowerSeriesCoeffDef →
    AuxNs5515
def AuxNs1434 : Prop := numberFieldPowerSeriesFinrankDef → numberFieldMatrixDetDef_6
def auxDef_12945 : Prop := AuxNs5515 → numberFieldMatrixDetDef_6 → AuxNs4575 → numberFieldMvpolyMatrixDef_50
def AuxNs763 : Prop := AuxNs6102 → numberFieldMvpolyMatrixDef_50 → AuxNs276

theorem aux_lem_20424 (h₀ : polyPowerSeriesEvalDef) (h₁ : AuxNs6102) (h₂ : AuxNs4157) (h₃ : polyAevalEvalDef)
    (h₄ : AuxNs4954)
    (h₅ : auxDef_10992) (h₆ : AuxNs522) (h₇ : AuxNs2497) (h₈ : AuxNs1434)
    (h₉ : AuxNs4575)
    (h₁₀ : auxDef_12945) (h₁₁ : AuxNs763) : AuxNs276 :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have aux_sym_5318 := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ aux_sym_5318 roots.1 roots.2) (h₈ aux_sym_5318) h₉)

end aux_sym_4781.aux_sym_9190.AuxNs4048
