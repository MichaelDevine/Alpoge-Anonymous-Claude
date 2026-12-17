import Proofs.NumberField.NumberFieldMvpolyPoly112

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def aux_decl_775 (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def polyDef_59 (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def polyAevalDef_10 (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (aux_decl_775 n (polyDef_59 n g)) (hasseDeriv k g)).charpoly

def aux_decl_197 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ aux_decl_197 n (polyDef_59 n g) ++
      (List.range (n + 1)).flatMap fun k => aux_decl_197 n (polyAevalDef_10 n k g)

def polySumDef {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def listDef_51 {d : ℕ} (t : Fin d → R) : List R :=
  aux_decl_197 d (polySumDef t) ++ aux_decl_197 d ((-1) ^ d * (polySumDef t).comp (1 - X))
end Symbols

def AuxNs6102 : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), listDef_51 (φ ∘ t) = (listDef_51 t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_8528.aux_sym_270 2 (aux_sym_471 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def AuxNs4157 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def coeffDef_21 {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def polyAevalEvalDef : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (aux_decl_775 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def polyPowerSeriesCoeffDef_10 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ aux_decl_197 n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def polyPowerSeriesPrimeDef : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ aux_decl_197 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_21 s) ≤ 1) →
    w (coeffDef_21 x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ aux_decl_197 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (coeffDef_21 s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (coeffDef_21 x - ρ * e) < 1

def polyPowerSeriesCoeffDef : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ aux_decl_197 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_21 s) ≤ 1) → w (coeffDef_21 x) ≤ 1

def AuxNs4954 : Prop := polyPowerSeriesEvalDef → polyAevalEvalDef → polyPowerSeriesCoeffDef_10
def auxDef_10992 : Prop := polyAevalEvalDef → polyPowerSeriesCoeffDef_10 → AuxNs4157 → polyPowerSeriesPrimeDef ∧
    polyPowerSeriesCoeffDef

end aux_sym_4781.aux_sym_9190.AuxNs4048
