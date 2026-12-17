import Proofs.NumberField.NumberFieldMvpolyPowerSeries4
import Proofs.General.AuxLemmas1307
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly136
import Proofs.NumberField.NumberFieldPlaceMvpolyLe69

section

open scoped BigOperators
noncomputable section

def aux_sym_4157.auxDef_1039 : Prop := ∀ d n : ℕ,
  SharpInequalityAtInternal d (1 / (n + 1)) (aux_sym_8097 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open MvPolynomial NumberField

def aux_sym_530 {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def AuxNs6170 : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : aux_sym_8528.AuxNs343 X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : aux_sym_8528.AuxNs343 X ((b + 2) ^ 3) s r a, S'.aux_sym_313 = S.aux_sym_313 ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.aux_sym_313).toRingHom (aux_sym_530 S' i) ≠ 0

def polyPowerSeriesEvalDef : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def AuxNs3559 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ aux_sym_8528.AuxNs6277 X b (G i)) →
    aux_sym_8528.aux_sym_270 X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      aux_sym_8528.AuxNs6277 X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def AuxNs4665 : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    aux_sym_4781.mvpolyCoeffSumDef_18 P ≤ X ^ b → Height.logHeight₁ (aeval (aux_sym_8528.aux_sym_10132 d x₀) P) ≤
        e * d ^ 2 * (aux_sym_4157.ht x₀ + 1) + b * Real.log X

def matrixDef_47 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → matrixDetLogDef (x ∘ f) (V.submatrix id f) G →
      matrixDetLogDef x V G'

def sumDef_202 {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def AuxNs3913 {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.aux_sym_313).toRingHom (aux_sym_530 S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.aux_sym_313).toRingHom (aux_sym_530 S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.aux_sym_313 (pderiv c P) * aux_sym_530 S i ^ k) = 0

def mvpolyMatrixDef_3 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : aux_sym_8528.AuxNs343 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → AuxNs3913 S w →
    (∀ i, aux_sym_8528.aux_sym_270 2 c (ξ i)) → aux_sym_8528.mvpolyDef_257 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.aux_sym_313 ∨
        mvpolyPowerSeriesMatrixDef_3 ξ a (Matrix.of (sumDef_202 S w))

def mvpolyMatrixAevalDef_5 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : aux_sym_8528.AuxNs343 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → AuxNs3913 S w →
      (∀ i, aux_sym_8528.aux_sym_270 2 c (ξ i)) →
  (∀ i, S.aux_sym_313 i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, aux_sym_8528.aux_sym_270 X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (aux_sym_9190.AuxNs896.aux_sym_343 ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    AuxNs410 ρ x V ∧ (∀ i, x (.inl i) = S.aux_sym_313 i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * sumDef_202 S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ aux_sym_4781.mvpolyCoeffSumDef_18 P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def auxDef_7008 (d n L : ℕ) : ℕ := auxDef_4408 (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def AuxNs57 : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : aux_sym_8528.AuxNs343 X (2 ^ 2 ^ L) s r (aux_sym_8528.aux_sym_10132 d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → aux_sym_4157.ht x₀ / (n + 2) ≤
      aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L : ℕ) * Real.log X ≤ aux_sym_4157.ht x₀ →
  aux_sym_8528.mvpolyDef_267 (2 ^ 2 ^ auxDef_7008 d n L) m (aux_sym_4157.ht x₀) S.aux_sym_313

def AuxNs2744 : Prop := polyPowerSeriesEvalDef → AuxNs3559 → mvpolyMatrixDef_3
def AuxNs6565 : Prop := AuxNs6170 → mvpolyMatrixDef_3 → mvpolyMatrixAevalDef_5 → AuxNs4665 → matrixDef_47 → AuxNs276 →
    auxDef_12697 → AuxNs57

def auxDef_26 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => aux_sym_8528.auxDef_3428 (2 ^ 2 ^ L)
  | s + 1, L => (4 * auxDef_26 d n s (auxDef_7008 d n L + 6) + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L

def aux_decl_858 (d n : ℕ) : ℕ := auxDef_26 d n d (d + n + 2)

def AuxNs4548 : Prop := aux_sym_8528.AuxNs3049 aux_sym_8528.AuxNs3049.auxDef_12750 →
    aux_sym_8528.numberFieldFinrankLogDef_69 aux_sym_8528.auxDef_3428 →
  aux_sym_8528.auxDef_6122 → AuxNs57 → ∀ d n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (aux_decl_858 d n)

def auxDef_11406 : Prop := ∀ d n : ℕ,
  aux_decl_858 d n ≤ aux_sym_4157.aux_sym_8097 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end aux_sym_4781.aux_sym_9190.AuxNs4048
