import Proofs.MvPolynomial.MvpolyPolyPowerSeries
import Proofs.NumberField.NumberFieldPlaceMvpoly11

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def aux_sym_10132 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def aux_sym_5624 (x₀ : F) : ℝ := ht x₀ - finrankIdealLogDef_6 x₀ - numberFieldFinrankLogDef_102 F

variable {k} {d : ℕ}

def AuxNs336 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((polySumDef (aux_sym_10132 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (polySumDef (aux_sym_10132 k d x₀))))

def auxDef_9398 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ listDef_51 γ, PowerSeries.coeff 0 f = 0 → f = 0

def auxDef_7086 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def mvpolyPowerSeriesMatrixDef_3 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def auxDef_100 (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def AuxNs276 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ aux_sym_471 d ∧
  (∀ i, V.aux_sym_7037.aux_sym_388 (aux_sym_471 d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → mvpolyPowerSeriesMatrixDef_3 ξ (aux_sym_10132 k d x₀) v →
    matrixDetLogDef (fun i : {i // MvPolynomial.aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (aux_sym_10132 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (aux_sym_10132 k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * aux_sym_5624 x₀ - aux_sym_471 d)

def polyPowerSeriesPrimeDef_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ aux_decl_197 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_21 s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ aux_decl_197 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (coeffDef_21 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (coeffDef_21 x - ρ * e) < 1

def numberFieldPowerSeriesFinrankDef : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → auxDef_9398 (aux_sym_10132 k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    polySumDef (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (AuxNs336 x₀ u)

def AuxNs5515 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  auxDef_9398 (aux_sym_10132 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) u f)) ≤ 1) →
    w (AuxNs336 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (AuxNs336 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (AuxNs336 x₀ u) < 1

def numberFieldMatrixDetDef_6 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (AuxNs336 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det

def AuxNs4785 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def AuxNs2122 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), auxDef_100 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * numberFieldFinrankLogDef_102 F

def AuxNs1297 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def numberFieldPlaceMvpolyDef_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (aux_sym_7170 : FinitePlace F → ℝ), (∀ P ∉ s, aux_sym_7170 P = 0) ∧
    ∑ P ∈ s, aux_sym_7170 P ≤ finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), auxDef_100 P w →
      (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
        w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
      P (AuxNs336 x₀ u) ≤ Real.exp (aux_sym_7170 P) * min (P x₀) (P (1 - x₀))

def numberFieldMvpolyMatrixDef_50 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ∧
      ∀ b, V b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) (v b) f) →
  matrixDetLogDef x V (s * aux_sym_5624 x₀ - aux_sym_471 d)

def auxDef_13101 : Prop := polyAevalEvalDef → polyPowerSeriesCoeffDef_10 → AuxNs4157 → polyPowerSeriesPrimeDef_2
def AuxNs522 : Prop := AuxNs6102 → polyPowerSeriesCoeffDef_10 → numberFieldPowerSeriesFinrankDef
def AuxNs2497 : Prop := AuxNs6102 → numberFieldPowerSeriesFinrankDef → polyPowerSeriesPrimeDef → polyPowerSeriesCoeffDef → polyPowerSeriesPrimeDef_2 → AuxNs5515
def AuxNs1434 : Prop := numberFieldPowerSeriesFinrankDef → numberFieldMatrixDetDef_6
def auxDef_769 : Prop := AuxNs5515 → AuxNs2122 → numberFieldPlaceMvpolyDef_3
def auxDef_12945 : Prop := AuxNs5515 → numberFieldMatrixDetDef_6 → AuxNs4785 → AuxNs1297 → numberFieldPlaceMvpolyDef_3 → numberFieldMvpolyMatrixDef_50
def AuxNs763 : Prop := AuxNs6102 → numberFieldMvpolyMatrixDef_50 → AuxNs276

end aux_sym_5167.AuxNs108
