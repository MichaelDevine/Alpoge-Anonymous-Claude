module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldAbelianHeightsField

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

def CoeffNatDegStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def AbelianHeightsStruct112 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (AbelianHeightsFieldNs6 g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → AbelianHeightsFieldNs6 (3 ^ g) q)

def CoeffNatDegAbsStruct : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def PrimeSpectrumCardValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), primeSpectrumIdealNormIdealDef_10 S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def MatrixCardStruct14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def CardCoeffStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def MvpolyPolyFinrankStruct50 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def IsNatDegExistsPred20 (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → MatrixLinearNs1500 g A →
    MatrixLinearNs1500 g B → MatrixLinearNs1500 g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ MatrixLinearNs1500 (G g) u ∧
        MatrixLinearNs1500 (G g) v ∧ u * A + v * B = D

def IsAbelianHeightsEqPred316 : Prop := ∀ G G', Lift G G' → MatrixCardStruct14 → IsNatDegExistsPred20 G'

def IsCoprimeExistsPred34 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), MatrixLinearNs1500 g A →
    MatrixLinearNs1500 g B → IsCoprime A B →
      ∃ u v : F[X], MatrixLinearNs1500 (G g) u ∧ MatrixLinearNs1500 (G g) v ∧ u * A + v * B = 1

def IsAbelianHeightsNeZeroPred96 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → MatrixLinearNs1500 g A →
    MatrixLinearNs1500 g (A * q) → MatrixLinearNs1500 (G g) q

def IsAbelianHeightsEqPred1132 : Prop :=
  ∀ G G', Lift G G' → IsNatDegExistsPred20 G → IsCoprimeExistsPred34 G' ∧ IsAbelianHeightsNeZeroPred96 G'

def CombinatoricsGraphNs954 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → MatrixLinearNs1500 g P →
    Q.Monic → Q ∣ P → MatrixLinearNs1500 (G g) Q

def IsAbelianHeightsEqPred416 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → CardCoeffStruct4 → CombinatoricsGraphNs954 G'

def IsFinrankExistsPred170 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ AbelianHeightsFieldNs8 (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def IsAbelianHeightsEqPred460 : Prop := ∀ G G', Lift G G' → IsFinrankExistsPred170 G'

def IsFinrankSeparableExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    MatrixLinearNs1500 g P → P.Separable → ∃ f : ℤ[X], AbelianHeightsFieldNs8 (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def LinearRecurrenceNs50 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → IsFinrankExistsPred170 G → IsFinrankSeparableExistsPred G'

def MatrixLinearStruct260 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def AbelianHeightsNs224 : Prop := ∀ G G', Lift G G' → IsFinrankExistsPred170 G → MatrixLinearStruct260 G'

def IsMvpolyPolyEqPred24 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), AbelianHeightsFieldNs4 g P → (∀ i, AbelianHeightsFieldNs4 g (Q i)) →
      AbelianHeightsFieldNs4 (G g) (MvPolynomial.bind₁ Q P)

def IsAbelianHeightsEqPred278 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyEqPred24 G'

def IsMvpolyPolyCoeffNeZeroPred4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, AbelianHeightsFieldNs6 g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      Exceptional (G g) t

def IsAbelianHeightsEqPred1180 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyCoeffNeZeroPred4 G'

def IsSeparableNatDegNeZeroPred (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → MatrixLinearNs1500 g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ IsPrimeSpectrumIdealNormIdealLtPred6 P x + G g

def IsFinrankLePred44 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegStruct2 → CoeffNatDegAbsStruct → IsFinrankSeparableExistsPred G → IsAbelianHeightsNeZeroPred96 G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → IsSeparableLePred8 F G g₀ →
      IsSeparableNatDegNeZeroPred F G' g₀

def IsCardLePred54 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ IsPrimeSpectrumIdealNormIdealExistsPred44 R x + G g

def IsAbelianHeightsEqPred100 : Prop :=
  ∀ G G', Lift G G' → CardCoeffStruct4 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    IsSeparableNatDegNeZeroPred F G g₀ → IsCardLePred54 F G' g₀

def IsComputableEqPred118 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (IsAbsExistsPred38 A)

def IsComputableEqPred146 : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (core_arithmetic_le_lem_1038 G k)) ∧ Computable (jump G)

end Corollaries.AbelianHeightsNs156
