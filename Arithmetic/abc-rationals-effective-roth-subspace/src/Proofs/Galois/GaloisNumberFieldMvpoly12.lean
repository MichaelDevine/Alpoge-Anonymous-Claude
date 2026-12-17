import Proofs.NumberField.NumberFieldMvpolyPoly107
import Proofs.Galois.GaloisNumberFieldMatrix6

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open Polynomial NumberField IsDedekindDomain aux_sym_9190.AuxNs4048

def numberFieldMatrixAlgHomDef_2 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (AuxNs4048.AuxNs336 x₀ (u a))

def numberFieldDef_115 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (aux_sym_8528.aux_sym_5622 P (q : F) : ℝ) else 1

def AuxNs3920 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), AuxNs4048.AuxNs336 x₀ (c • u + u') = (c : F) * AuxNs4048.AuxNs336 x₀ u + AuxNs4048.AuxNs336 x₀ u'

def numberFieldMatrixDetDef_21 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det = (C.det : L) * (numberFieldMatrixAlgHomDef_2 x₀ ψ v).det

def numberFieldMatrixDetDef_5 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), aux_sym_8528.auxDef_100 w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ aux_sym_8528.aux_sym_4704 w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ aux_sym_8528.aux_sym_4704 w q N.det

def AuxNs6312 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def numberFieldMvpolyPowerSeriesDef_2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → aux_sym_8528.auxDef_100 w q → x₀ ≠ 0 → x₀ ≠ 1 → auxDef_9398 (aux_sym_8528.aux_sym_10132 d
      x₀) u γ →
      AuxNs4048.AuxNs336 x₀ u ≠ 0 →
  let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) u f) ≤ 1) →
    aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      aux_sym_8528.aux_sym_4704 w q (ψ (AuxNs4048.AuxNs336 x₀ u)) ∧
    (d < q → aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ x₀) ≤ aux_sym_8528.aux_sym_4704
        w q (ψ (AuxNs4048.AuxNs336 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ≠
        0 →
      padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (aux_sym_8528.aux_sym_5622 P (q : F) : ℝ) ≤ aux_sym_8528.aux_sym_4704 w q (ψ (AuxNs4048.AuxNs336
                x₀ u)))

def numberFieldMvpolyMatrixDef_13 {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, auxDef_9398 (aux_sym_8528.aux_sym_10132 d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ∧ ∀ b, V b l / x l =
          auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) (v b) f

def auxDef_1645 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  numberFieldMvpolyMatrixDef_13 d s e x₀ v x V → aux_sym_8528.auxDef_100 w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (numberFieldMatrixAlgHomDef_2 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, auxDef_12480 q x ((C * V) a)) →
    ∑ a', (aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ a' x₀) - numberFieldDef_115 (P a') q x₀) ≤
        aux_sym_8528.aux_sym_4704 w q (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det

def numberFieldMatrixDetDef_25 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  numberFieldMvpolyMatrixDef_13 d s e x₀ v x V → aux_sym_8528.auxDef_100 w q → (numberFieldMatrixAlgHomDef_2 x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, auxDef_12480 q x ((C * V) a)) → ∑ a', aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          aux_sym_8528.aux_sym_4704 w q (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det

def numberFieldMatrixDetDef_14 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), numberFieldMvpolyMatrixDef_13 d s e x₀ v x V → (numberFieldMatrixAlgHomDef_2 x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det‖

def galoisNumberFieldRingHomDef_3 : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, aux_sym_8528.auxDef_100 (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → aux_sym_4157.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, aux_sym_8528.auxDef_2750
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def galoisNumberFieldFinrankDef_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def AuxNs4108 : Prop := galoisNumberFieldFinrankDef_14 → numberFieldMatrixDetDef_6 → numberFieldMatrixDetDef_21 → auxDef_1645 → numberFieldMatrixDetDef_25 →
  numberFieldMatrixDetDef_14 → galoisNumberFieldRingHomDef_3 → aux_sym_8528.galoisNumberFieldRingHomDef_8 → aux_sym_8528.galoisNumberFieldFinrankDef_4 → aux_sym_8528.galoisNumberFieldFinrankDef →
      numberFieldMvpolyMatrixDef_50

def AuxNs6380 : Prop := AuxNs4575 → AuxNs3920 → numberFieldMatrixDetDef_21 → numberFieldMvpolyPowerSeriesDef_2 → numberFieldMatrixDetDef_5 → auxDef_1645
def AuxNs3686 : Prop := AuxNs3920 → numberFieldMatrixDetDef_21 → numberFieldMvpolyPowerSeriesDef_2 → numberFieldMatrixDetDef_5 → numberFieldMatrixDetDef_25
def AuxNs4198 : Prop := numberFieldMatrixDetDef_21 → AuxNs5515 → AuxNs6312 → numberFieldMatrixDetDef_14
def AuxNs6895 : Prop := AuxNs5515 → numberFieldMvpolyPowerSeriesDef_2
def AuxNs2612 : Prop := aux_sym_8528.galoisNumberFieldRingHomDef_8 → aux_sym_8528.galoisNumberFieldFinrankDef_4 → aux_sym_8528.galoisNumberFieldRingHomDef_5 → galoisNumberFieldRingHomDef_3
def auxDef_12034 : Prop := AuxNs3920 → numberFieldMatrixDetDef_21

structure AuxStruct316 : Prop where
  linear : AuxNs3920
  mul : auxDef_12034
  order : numberFieldMatrixDetDef_5
  arch : AuxNs6312
  place : AuxNs6895
  aux_sym_939 : AuxNs6380
  aux_sym_6848 : AuxNs3686
  infinity : AuxNs4198
  avg : AuxNs2612
  frame : galoisNumberFieldFinrankDef_14
  aux_sym_5421 : AuxNs4108

theorem aux_lem_26359 (s : AuxStruct316) (hP : aux_sym_8528.galoisNumberFieldRingHomDef_8) (hC : aux_sym_8528.galoisNumberFieldFinrankDef_4) (hH :
    aux_sym_8528.galoisNumberFieldRingHomDef_5)
    (hR : aux_sym_8528.galoisNumberFieldFinrankDef) :
    auxDef_12945 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.aux_sym_5421 s.frame hM mul (s.aux_sym_939 hL s.linear mul place s.order) (s.aux_sym_6848 s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end aux_sym_4781.aux_sym_9190.AuxNs276
