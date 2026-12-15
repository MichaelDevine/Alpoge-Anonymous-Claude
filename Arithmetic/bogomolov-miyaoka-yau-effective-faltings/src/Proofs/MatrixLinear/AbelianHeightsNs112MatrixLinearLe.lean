import Proofs.SchemesCurves.ParshinSchemeExistsPred6
import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088
import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2

def IsMatrixLinearLePred128 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => 4 * (genus Ω F - 1) * C.la ≤ genus Ω F * C.matrixLinearDef_800

def MatrixLinearNs758 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K), 2 ≤ genus k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def WittSubspaceNs16 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (β : ArtinGaloisDefsNs6 L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → MatrixLinearNs1310 β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    matrixLinearDef_900 (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ polynomial_rings_mem_lem_2 (Val.matrix_linear_le_lem_4 β.1) (Loc.prods_2 (Loc.IsAbsExistsPred158 C.X β.1) (Loc.core_arithmetic_mem_lem_4 C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (g : ℕ) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (X : Frame ArtinGaloisStruct462 K) {s : ℕ}
  (b : Fin s → ArtinGaloisStruct462) (N : ℕ)

def deriv_dvd_lem (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def CoreArithmeticNs128 (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def CoreArithmeticNs198 (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, CoreArithmeticNs128 X (WittSubspaceLawsNs2.ArtinGaloisNs1088 v X b N) (a i)) →
  Real.exp y * IsWittSubspaceEqPred1374 v X b N 32 (fun i => deriv_dvd_lem X (a i)) ≤ 1

def IsMatrixDetExpExistsPred (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, CoreArithmeticNs128 X (fun w φ =>
    ∀ V : ValuationSubring K, IsArtinGaloisPropPred20 V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) ArtinGaloisStruct462),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, IsArtinGaloisPropPred20 V v → IsFinPlaceExistsPred6 X V 32 (e j)) ∧
      (∀ i, deriv_dvd_lem X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def CoreArithmeticNs2422 (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 f ∧
  Submodule.span ArtinGaloisStruct462 (.range f) = X.R w 0 ∧ FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, ArtinGaloisNs846 E a) →
    T.matrix_linear_eq_lem_60 (fun v => -Real.log (IsWittSubspaceEqPred1374 v X b N w f)) = finrank ℚ E * V

end

def IsMatrixLinearExistsPred40 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
  ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V₁ V₂ : ℝ) (Z : Finset ArtinGaloisStruct462), MatrixLinearStruct222 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ CoreArithmeticNs2422 X b (33 * N₀ ^ 2) 1 V₁ ∧ CoreArithmeticNs2422 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, ArtinGaloisNs846 E a) → (∀ v ∈ S, CoreArithmeticNs198 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def IsLogExistsPred30 : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s : ℕ)
  (b : Fin s → ArtinGaloisStruct462) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (y : ℝ), MatrixLinearStruct222 C X b N₀ → IsNonarchimedean v → IsMatrixDetExpExistsPred g v X y →
    CoreArithmeticNs198 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def IsFinPlaceIdealLogNeZeroPred : Prop := WittSubspaceLawsNs2.IsWittSubspacePropPred34 fun E K _ _ _ _ _ C j => ∀ (X : Frame ArtinGaloisStruct462 K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue ArtinGaloisStruct462 ℝ), 2 ≤ genus ArtinGaloisStruct462 K → X.x ∈ Set.range j → WittSubspaceNs2.WittSubspaceWeightNs2 v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    IsSchemeExistsPred6 C (l.maximalIdeal.valuation E).valuationSubring n →
      IsMatrixDetExpExistsPred (genus ArtinGaloisStruct462 K) v X (-(n * Real.log (v (up q))))

def CombinatoricsGraphDegreesNs : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  WittSubspaceLawsNs2.IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
    (V : ℝ), genus ArtinGaloisStruct462 K = g → (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → MatrixLinearStruct222 P X b N₀ → CoreArithmeticNs2422 X b N w V →
      finrank ℚ F * (V + A) ∈ polynomial_rings_prop_of_finrank_lem C w ∧ ∀ h ∈ polynomial_rings_prop_of_finrank_lem C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end Arithmetic2.Parshin.AbelianHeightsNs112
