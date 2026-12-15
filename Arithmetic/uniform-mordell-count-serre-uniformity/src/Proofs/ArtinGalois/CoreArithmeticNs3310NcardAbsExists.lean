module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
open NumberField Module Polynomial IntermediateField AbcStatement Corollaries.Curves

def IsNcardAbsExistsPred20 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IsModel G t y → DegreeLe G n →
    (points_2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points_2 k K).encard + c) ∧ genus k K ≤ c

def IsConvexMeasureExistsPred10 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  2 ≤ genus k K → ∃ (G : k[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n (genus k K))

def ConvexMeasureConeNs24 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → MatrixLinearNs232 F K → 2 ≤ genus F K → IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height_2 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def IsFinrankNcardExistsPred10 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → MatrixLinearNs232 F K → genus F K = g →
    IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe G (n g) → height_2 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe G' (n g) ∧
        height_2 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height_2 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def ArtinGaloisNs2138 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def IsMonoLePred8 : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Arithmetic2.V.IsLogHeightDiscrFinrankExistsPred12 𝒟 err → ConvexMeasureConeNs24 𝒟 err

def IsMonoLePred (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Arithmetic2.V.IsLogHeightDiscrFinrankExistsPred12 𝒟 err → IsFinrankNcardExistsPred10 n 𝒟 err

def IsWittSubspaceEqPred328 : Prop := IsNcardAbsExistsPred20 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => C * (1 + L)) → (∀ d, IsFinrankNcardExistsPred10 n {d} fun C L => C * (1 + L)) → IsNcardExistsPred

def IsWittSubspaceEqPred1478 : Prop := IsNcardAbsExistsPred20 → ∀ n, IsConvexMeasureExistsPred10 n →
  (ConvexMeasureConeNs24 Set.univ fun C L => C * (1 + L)) → (IsFinrankNcardExistsPred10 n Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred10

def IsCoreArithmeticEqPred2536 : Prop := ArtinGaloisNs2138 → IsDiscrFinrankLogExistsPred10 → IsNcardExistsPred48

def ArtinGaloisNs2654 : Prop := IsNcardAbsExistsPred20 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => L + C) → (∀ d, IsFinrankNcardExistsPred10 n {d} fun C L => L + C) → IsFinrankNcardExistsPred4

def CoreArithmeticNs282 : Prop := IsNcardAbsExistsPred20 → IsFinrankNcardExistsPred4 → IsFinrankNcardAbsExistsPred4

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
