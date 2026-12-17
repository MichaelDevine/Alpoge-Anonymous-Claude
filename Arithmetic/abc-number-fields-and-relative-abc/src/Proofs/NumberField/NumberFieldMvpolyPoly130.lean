import Proofs.WittVector.WittMvpolyMatrix83
import Proofs.Galois.GaloisIntermediateFieldNumberField40
import Mathlib.RingTheory.Polynomial.RationalRoot
import Proofs.General.AuxLemmas1307

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.One
open MvPolynomial NumberField aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

def auxDef_12480 {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def matrixDetLogDef {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, auxDef_12480 q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def auxDef_4408 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def mvpolyPowerSeriesMatrixDef_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def aux_sym_471 (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def AuxNs276 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ aux_sym_471 d ∧
  (∀ i, aux_sym_270 2 (aux_sym_471 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    mvpolyPowerSeriesMatrixDef_3 ξ (aux_sym_10132 d x₀) v →
    matrixDetLogDef (fun i : {i // aeval (aux_sym_10132 d x₀) (ξ i) ≠ 0} => aeval (aux_sym_10132 d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (aux_sym_10132 d x₀) (pderiv l (ξ i)) * v b l)
      (s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) - aux_sym_471 d)

end aux_sym_5167.One

end

end

section

open scoped BigOperators
noncomputable section

namespace aux_sym_5167.One
open MvPolynomial NumberField aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

def polyPowerSeriesEvalDef : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def auxDef_7008 (d n L : ℕ) : ℕ := auxDef_4408 (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def AuxNs57 : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : AuxNs343 X (2 ^ 2 ^ L) s r (aux_sym_10132 d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → aux_sym_4157.ht x₀ / (n + 2) ≤
      aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L : ℕ) * Real.log X ≤ aux_sym_4157.ht x₀ →
  AuxNs297 (2 ^ 2 ^ auxDef_7008 d n L) m (aux_sym_4157.ht x₀) S.aux_sym_313

end aux_sym_5167.One

end

end

section

noncomputable section
namespace aux_sym_5167.One
open Polynomial aux_sym_5167.aux_sym_10678.AuxNs6472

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
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), listDef_51 (φ ∘ t) = (listDef_51 t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_270 2 (aux_sym_471 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def AuxNs4157 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def coeffDef_21 {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def polyAevalEvalDef : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (aux_decl_775 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def polyPowerSeriesCoeffDef_10 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ aux_decl_197 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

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

end aux_sym_5167.One

end

end
