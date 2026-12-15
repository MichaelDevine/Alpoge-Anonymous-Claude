module
public import Proofs.WittSubspace.WittSubspaceNs82FieldMvpolyPolyPrime

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

def wittSubspaceDef_336 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def wittSubspaceDef_312 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def matrixLinearDef_290 (s m κ d q t : ℕ) : ℕ := IsCardLePred44 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ
def artinGaloisDef_10 (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d + 2 * Q + 1) * cF d q (wittSubspaceDef_336 q t) + J₀ + Q + 1

def wittSubspaceDef_794 (q r : ℕ) (h o A J : ℝ) (w : CoreArithmeticNs2806 r → ℝ) (x : CoreArithmeticNs2806 r) : ℝ :=
  if x = CoreArithmeticNs2806.coreArithmeticDef_472 ∨ x = CoreArithmeticNs2806.mvpolyPolyDerivDef then (h + o) / J
  else if x = CoreArithmeticNs2806.beta then (q * h - A + o) / (r * J)
  else if x = CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem then (A + o) / J else w x

def wittSubspaceDef_702 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * wittSubspaceDef_242 q m + 9 * d * q) * h

def IsWittSubspaceLePred152 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) 0 ∧
    absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) 0 +
        1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤
      wittSubspaceDef_852 s (wittSubspaceDef_312 s q t) m *
        (d * (wittSubspaceDef_242 q m * (h - o) + (1 - 2 / (wittSubspaceDef_336 q t : ℝ)) * A - N - o) / wittSubspaceDef_702 d q m h)

def IsWittSubspaceLePred182 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) j ∧
      absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) j +
          1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤
        absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j * (d * (h - o) / wittSubspaceDef_702 d q m h)

def CoreArithmeticNs2504 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j ≤ matrixLinearDef_290 s m κ d q t) ∧
    Fintype.card (CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) ≤ matrixLinearDef_290 s m κ d q t ∧ 5 ≤ matrixLinearDef_290 s m κ d q t ∧ d + 1 ≤ matrixLinearDef_290 s m κ d q t ∧
    m + 1 ≤ matrixLinearDef_290 s m κ d q t ∧ q + (wittSubspaceDef_336 q t) ^ 4 + wittSubspaceDef_242 q m + 1 ≤ matrixLinearDef_290 s m κ d q t ∧
    2 ≤ wittSubspaceDef_336 q t ∧ 5 * s + 2 ≤ wittSubspaceDef_312 s q t ∧
    10 * d * (2 * wittSubspaceDef_242 q m + 9 * d * q) ≤ matrixLinearDef_290 s m κ d q t

def MatrixLinearNs2308 : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (mvpolyPolyAbsDef_2 R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def PolynomialRingsNs928 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, logHeightFinrankDef_2 (G.coeff c) ≤ o) → r * artinGaloisDef s₀ ≤ o → artinGaloisDef n₀ ≤ o → artinGaloisDef M ≤ o →
    ∀ i c, logHeightFinrankDef_2 ((mvpolyPolyAbsDef_2 (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def PolynomialRingsNs1246 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : SchemesCurvesNs564 p K d q),
    (∀ i, L.sum_eq_lem_32 i = map (σ i) G) → (∀ i, L.witt_fld_2 i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d r m))).comp (σ x.2))
        (fun y => threeSiteGhzOrWittVar p (wittSubspaceDef_56 d r m) K (y, x.2)) (mvpolyPolyAbsDef_2 (𝓞 F) r K' G s₀ n₀ M x.1)) =
      wittMvpolyDef_12 p K d r m (L.primePrimeDef r K')

def WittSubspaceNs540 : Prop :=
  WittSubspaceWittNs4 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = coeffSumDef_4 G 0 1 * h_step_hyp_61374 →
      u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : SchemesCurvesNs564 p (MatrixLinearNs370.AlgClosureLoc6 p) d q, (∀ i, L.sum_eq_lem_32 i = map (σ i) G) ∧
        ∀ i, L.witt_fld_2 i = ![(s₀ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), n₀, M]

def WittPrimeProdStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (z : CoreArithmeticNs2806 r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z CoreArithmeticNs2806.coreArithmeticDef_472) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_56 d r m) (fun x => σ x.2 (z x.1))
      (IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i, X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ e i)) ≠ 0

def ArtinGaloisNs760 : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, IsFinrankLePred54 cF → MvpolyPolyPrimeStruct16 → WittSubspaceWittNs4 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    IsWittMvpolyPolyExistsPred10 q s (wittSubspaceDef_312 s q t) m κ →
    MvpolyPolyDiscrStruct4 d (CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) (Fin 5) (m + 1) (d + 1) (matrixLinearDef_290 s m κ d q t) J₀ Q →
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (artinGaloisDef_10 cF s m d q t J₀ Q)

def IsWittSubspaceEqPred322 : Prop :=
  IsWittSubspaceLePred152 → IsWittSubspaceLePred182 → CoreArithmeticNs2504 → MatrixLinearNs2308 → PolynomialRingsNs928 → PolynomialRingsNs1246 → WittSubspaceNs540 → WittPrimeProdStruct → ArtinGaloisNs760

end Arithmetic2.WittSubspaceNs82
