import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def IsMvpolyPolyNePred2 : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def deriv_sum_eq_lem_42 (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure WittSubspaceNs8 (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (convex_measure_le_lem_54 b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (convex_measure_le_lem_54 b (u a) (i, j) - convex_measure_le_lem_54 b (u a) (i, l))) < 1

def ArtinGaloisNs60 (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (convex_measure_le_lem_54 b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F ArtinGaloisStruct462] {s r : ℕ} (b : Fin s → ArtinGaloisStruct462)

structure PointBounds : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  schemes_curves_eq_lem_248 : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i, ∃ j, γ (b i) = b j

structure MatrixLinearNs2602 (u : Fin r → Fin s → ArtinGaloisStruct462) (η : ℝ) : Prop where
  zmod_eq_lem_226 : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : ArtinGaloisStruct462 →+* ℂ, ArtinGaloisNs60 (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → WittSubspaceNs8 v b u p

end

def MatrixLinearNs30 : Prop := ∀ d s : ℕ, ∃ D : ℕ, FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E ArtinGaloisStruct462), finrank ℚ E ≤ D ∧ ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E ∧
    (∀ i, ArtinGaloisNs846 E (b i)) ∧ ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def IsWittSubspaceEqPred1406 : Prop := WittSubspaceNs188 → MatrixLinearNs30

def WittSubspaceVanishingNs2 : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → ArtinGaloisStruct462, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ deriv_sum_eq_lem_42 b q' ≠ 0
def IsWittSubspaceEqPred110 : Prop := WittSubspaceVanishingNs2

def ConvexMeasureNs240 : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def IsWittSubspaceEqPred600 : Prop := ConvexMeasureNs240

def CoreArithmeticEchelonNs4 : Prop := ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (s r : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462),
  (∀ η, 0 ≤ η → ArtinGaloisNs60 v b u η → artin_galois_exists_lem_16 v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (convex_measure_le_lem_54 b (u a) π) ≤ Real.exp η) → artin_galois_exists_lem_16 v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → WittSubspaceNs8 v b u p →
    artin_galois_exists_lem_16 v b u r ≤ artin_galois_exists_lem_16 v b u 1 ∧ ∀ a π, v (p * convex_measure_le_lem_54 b (u a) π) ≤ 1)
def MatrixLinearNs1304 : Prop := CoreArithmeticEchelonNs4

def IsFinPlaceLePred8 : Prop := FinPlaceStruct2 fun F _ _ _ => ∀ (P : WittSubspaceNs14 F) (s r : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (u : Fin r → Fin s → ArtinGaloisStruct462) (η : ℝ) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F), PointBounds F b → MatrixLinearNs2602 F b u η →
    WittSubspaceWeightNs2 v l → IsMvpolyPolyNePred2 v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def IsWittSubspaceEqPred572 : Prop := WittSubspaceNs188 → IsFinPlaceLePred8

def IsFinPlaceFinrankSumExistsPred2 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462,
  PointBounds F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, val_iff_lem_8 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, WittSubspaceWeightNs2 v l → IsMvpolyPolyNePred2 v b
def WittSubspaceNs946 : Prop := WittSubspaceNs188 → MatrixLinearNs30 → IsFinPlaceFinrankSumExistsPred2

def IsFinrankExistsPred188 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → ArtinGaloisStruct462) (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462) (η : ℝ), 0 ≤ η → PointBounds F b → MatrixLinearNs2602 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + IsSumLtPred F + 1)
def IsWittSubspaceEqPred1362 : Prop := WittSubspaceNs188 → IsFinPlaceLePred8 → IsFinPlaceFinrankSumExistsPred2 → IsFinrankExistsPred188

structure WittSubspaceStruct314 : Prop where
  split : MatrixLinearNs30
  polynomial_rings_le_lem_78 : WittSubspaceVanishingNs2
  coords : ConvexMeasureNs240
  pole : CoreArithmeticEchelonNs4
  unit : IsFinPlaceLePred8
  schemes_curves_prop_lem_1272 : IsFinPlaceFinrankSumExistsPred2
  height : IsFinrankExistsPred188

end Arithmetic2.Parshin.WittSubspaceNs2
