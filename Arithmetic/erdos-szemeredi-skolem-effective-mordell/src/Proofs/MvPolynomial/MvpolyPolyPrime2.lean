module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30
public import Proofs.MvPolynomial.MvpolyPolyMatrix100

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def mvpolyPolyDef_24 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := mvpolyPolyCoeffDef_28 d f * X 0 * X 1

def auxDef_10800 : Prop := ∀ D t : ℕ, sqrtDef_21 (logDef_85 D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def polyDef_144 : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    AuxNs477 (d + 2) (mvpolyPolyDef_24 d f) ∧ aux_sym_9593 (mvpolyPolyDef_24 d f) = AuxNs382 f

def primeLogFinsetDef_6 : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    logFinsetSumDef_22 S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end aux_sym_5167.AuxNs191
