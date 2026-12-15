module
public import Proofs.PolynomialRings.CoreArithmeticNs3454MvpolyPolyStruct360

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Module Polynomial Corollaries.Curves

def IsFinrankValAbsExistsPred (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (MvpolyPolyStruct360 n)) (f : MvpolyPolyStruct360 n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g →
      ∀ (G : F[X][X]) (t y : K), IsModel G t y → DegreeLe G n → IsIdealPropPred18 I f (mvpolyPolyDef_92 n G) →
        ∀ J : ℝ, height_2 G ≤ J →
          (N : ℕ∞) < {O ∈ points_2 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            AbcStatement.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), IsModel G' t' y' ∧ DegreeLe G' n₀ ∧
            height_2 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def IsFinrankLogValExistsPred2 (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (MvpolyPolyStruct360 n)) (f : MvpolyPolyStruct360 n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g →
      ∀ (G : F[X][X]) (t y : K), IsModel G t y → DegreeLe G n → IsIdealPropPred18 I f (mvpolyPolyDef_92 n G) →
        {O ∈ points_2 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement.ht a ≤ A * (height_2 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def IsIdealPrimeExistsPred18 : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (MvpolyPolyStruct360 n), ℘.IsPrime → ∃ f ∉ ℘, IsFinrankValAbsExistsPred 𝒟 g n₀ n A η ℘ f) → IsFinrankValAbsExistsPred 𝒟 g n₀ n A η ⊥ 1

def IsIdealPrimeExistsPred16 : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (MvpolyPolyStruct360 n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ IsFinrankLogValExistsPred2 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ IsFinrankLogValExistsPred2 𝒟 g n N A ⊥ 1

def IsIdealPrimeExistsPred24 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ℘.IsPrime → ∃ f ∉ ℘, IsFinrankValAbsExistsPred 𝒟 g n₀ n A η ℘ f

def AbelianHeightsNs556 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ IsFinrankLogValExistsPred2 𝒟 g n N A ℘ f

def IsIdealPrimeExistsPred4 : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g → IsModel G t y → DegreeLe G n → ¬ IsIdealPropPred18 ℘ f (mvpolyPolyDef_92 n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (MvpolyPolyStruct124 ℘) K) (t y : K), MatrixLinearNs232 (MvpolyPolyStruct124 ℘) K ∧
    Corollaries.Curves.genus (MvpolyPolyStruct124 ℘) K = g ∧ IsModel (mvpolyPolyIdealDef_10 ℘) t y

def IsIdealPrimeExistsPred6 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (MvpolyPolyStruct124 ℘) K] (t y : K),
    MatrixLinearNs232 (MvpolyPolyStruct124 ℘) K → Corollaries.Curves.genus (MvpolyPolyStruct124 ℘) K = g → IsModel (mvpolyPolyIdealDef_10 ℘) t y →
      ∃ f ∉ ℘, IsFinrankValAbsExistsPred 𝒟 g n₀ n A η ℘ f

def IsIdealPrimeExistsPred8 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (MvpolyPolyStruct124 ℘) K] (t y : K),
    MatrixLinearNs232 (MvpolyPolyStruct124 ℘) K → Corollaries.Curves.genus (MvpolyPolyStruct124 ℘) K = g → IsModel (mvpolyPolyIdealDef_10 ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ IsFinrankLogValExistsPred2 𝒟 g n N A ℘ f

def IsCoreArithmeticEqPred254 : Prop := ∀ 𝒟 : Set ℕ, IsIdealPrimeExistsPred4 → IsIdealPrimeExistsPred6 𝒟 → IsIdealPrimeExistsPred24 𝒟

def IsCoreArithmeticEqPred654 : Prop := ∀ 𝒟 : Set ℕ, IsIdealPrimeExistsPred4 → IsIdealPrimeExistsPred8 𝒟 → AbelianHeightsNs556 𝒟

end Arithmetic2.CoreArithmeticNs3454
