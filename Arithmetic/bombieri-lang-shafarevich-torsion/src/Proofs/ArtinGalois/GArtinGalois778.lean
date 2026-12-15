import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.MatrixLinear.JMatrixLinearNs120
import Proofs.ArtinGalois.CPoly30
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446AbelianHeights78
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24
import Proofs.AbelianHeights.UAbelianHeights652
import Proofs.AbelianHeights.MatrixLinearNs1640PolyLogHeight
import Proofs.MatrixLinear.ArtinGaloisMainNs2MatrixLinear1186
import Proofs.AbelianHeights.AbelianHeightsNs524PolyProdStruct
import Proofs.ArtinGalois.ArtinGaloisMainNs2MainArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs1640ArtinGaloisLt
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights396
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq
import Proofs.ArtinGalois.FArtinGaloisLe
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G

open WeierstrassCurve.Affine

noncomputable section

def artinGaloisDef_778 (σ : ℂ →+* ℂ) (l : ℂ) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point →+ (AbelianHeightsNs446.CoreArithmeticNs2748 (σ l)).toAffine.Point :=
  Classical.choose (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 ℂ ℂ σ l)

theorem inj_exists_lem_20 (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (artinGaloisDef_778 σ l) :=
  (Classical.choose_spec (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 ℂ ℂ σ l)).1

theorem artin_galois_eq_lem_10084 (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Nonsingular x y) :
    ∃ h' : (AbelianHeightsNs446.CoreArithmeticNs2748 (σ l)).toAffine.Nonsingular (σ x) (σ y),
      artinGaloisDef_778 σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 ℂ ℂ σ l)).2 x y h

def artinGaloisDef_396 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) h) (artinGaloisDef_778 σ l P)

def artinGaloisDef_824 (L : PeriodPair) (l z : ℂ) : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point :=
  AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) z

def IsArtinGaloisIffPred74 (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def IsArtinGaloisExistsPred338 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, AbelianHeightsNs446.MatrixLinearNs1640.IsAbelianHeightsPropPred24 W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 (ι l')) = AbelianHeightsNs446.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def PolynomialRingsNs1846 (A : ℝ) (B d : ℕ) : ℝ :=
  6 * AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 * (2 * AbelianHeightsNs446.abelianHeightsDef_546 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ (2 * AbelianHeightsNs446.abelianHeightsDef_546)

def PolynomialRingsNs1210 (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C) ^ 4

def IsArtinGaloisLtPred92 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L CoreArithmeticNs428 : PeriodPair),
    AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l → AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 CoreArithmeticNs428 (AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l)) = AbelianHeightsNs446.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, IsArtinGaloisIffPred74 L L' w →
    ∀ w'' : ℂ, artinGaloisDef_824 CoreArithmeticNs428 (σ l) w'' = artinGaloisDef_778 σ l (artinGaloisDef_824 L l w) →
    ∀ L'' : PeriodPair, IsArtinGaloisIffPred74 CoreArithmeticNs428 L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def MvpolyPolyCardStruct66 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 N (σ x) (σ y)

def IsArtinGaloisLtPred32 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsArtinGaloisIffPred74 L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def CoreArithmeticNs3954 : Prop := IsArtinGaloisLtPred92 ∧ MvpolyPolyCardStruct66 ∧ IsArtinGaloisLtPred32

def MatrixLinearNs68 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          artinGaloisDef_396 σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        AbelianHeightsNs446.IsAbelianHeightsExistsPred120 (AbelianHeightsNs446.CoreArithmeticNs2748 l) N

def IsFinrankExistsPred156 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def IsArtinGaloisExistsPred294 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsArtinGaloisIffPred74 L L' w →
      PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          artinGaloisDef_396 σ l (hF l hl) (artinGaloisDef_824 L l w) ∈ AddSubgroup.zmultiples (artinGaloisDef_824 L l w)

def ArtinGaloisStruct302 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), AbelianHeightsNs446.MatrixLinearNs1640.IsAbelianHeightsPropPred24 W l' →
      (AbelianHeightsNs446.CoreArithmeticNs2748 l').c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l').Δ = algebraMap K (AlgebraicClosure K) W.j

def IsArtinGaloisEqPred1162 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ IsCM ((AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).Δ) → IsArtinGaloisExistsPred338 (AbelianHeightsNs446.CoreArithmeticNs2748 l)

def FinrankStruct150 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), AbelianHeightsNs446.MatrixLinearNs1640.IsAbelianHeightsPropPred24 W l → IsArtinGaloisExistsPred338 W → AbelianHeightsNs446.IsAbelianHeightsExistsPred120 W N →
      N ≤ AbelianHeightsNs446.MatrixLinearNs1640.logDef_20 (Module.finrank ℚ K) (AbelianHeightsNs446.affineHeight l) N ^ 90

def IsFinrankLePred48 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      IsArtinGaloisExistsPred338 W → AbelianHeightsNs446.IsAbelianHeightsExistsPred120 W N →
        (N : ℝ) ≤ 6 * AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 *
          (2 * AbelianHeightsNs446.abelianHeightsDef_546 * (AbelianHeightsNs446.MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ (2 * AbelianHeightsNs446.abelianHeightsDef_546)

def ArtinGaloisNs2546 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y →
        (N : ℝ) ≤ PolynomialRingsNs1846 A B (Module.finrank ℚ F)

def IsFinrankExistsPred146 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ MatrixLinearNs4 → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → artinGaloisDef_834 τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ artinGaloisDef_834 ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def IsArtinGaloisIffPred46 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        artinGaloisDef_396 σ l (hF l hl) (artinGaloisDef_824 L l w) ∈ AddSubgroup.zmultiples (artinGaloisDef_824 L l w)

def IsFinrankAbsExistsPred4 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ artinGaloisDef_144 : IntermediateField ℚ ℂ, FiniteDimensional ℚ artinGaloisDef_144 → ∀ (h_lt_hyp_930 : ℂ) (b c : ℤ), h_lt_hyp_930 ∈ MatrixLinearNs4 →
      h_lt_hyp_930 ^ 2 + (b : ℂ) * h_lt_hyp_930 + (c : ℂ) = 0 → artinGaloisDef_834 h_lt_hyp_930 ∈ artinGaloisDef_144 →
      (∃ r ∈ artinGaloisDef_144, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ artinGaloisDef_144 : ℝ)) *
            (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C) ^ 4

def ArtinGaloisNs678 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → IsCM x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ PolynomialRingsNs1210 A B (Module.finrank ℚ F) C ∧ IsPolynomialRingsExistsPred266 N x x

def IsArtinGaloisEqPred718 : Prop := ArtinGaloisNs2546 → ArtinGaloisNs678 → PolynomialRingsNs360.IsFinrankExistsPred28

def IsArtinGaloisEqPred890 : Prop :=
  CoreArithmeticNs3954 ∧ MatrixLinearNs68 ∧ IsFinrankExistsPred156 ∧ IsArtinGaloisExistsPred294 ∧ ArtinGaloisStruct302 ∧ IsArtinGaloisEqPred1162 ∧ FinrankStruct150 ∧ IsFinrankLePred48 ∧ ArtinGaloisNs2546 ∧
    IsFinrankExistsPred146 ∧ IsArtinGaloisIffPred46 ∧ IsFinrankAbsExistsPred4 ∧ ArtinGaloisNs678 ∧ IsArtinGaloisEqPred718

def IsArtinGaloisEqPred660 : Prop := PolynomialRingsNs360.C.MatrixLinearNs1222 → PolynomialRingsNs360.P.ConvexMeasureNs1344 → PolynomialRingsNs360.P.CoreArithmeticNs2978 → PolynomialRingsNs360.J.IsMatrixLinearEqPred602 → IsArtinGaloisEqPred890

theorem artin_galois_eq_lem_3370 (L : PeriodPair) : IsArtinGaloisIffPred74 L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem artin_galois_prop_lem_1254 (N : ℕ) (x y : ℂ) (h : IsPolynomialRingsExistsPred266 N x y) :
    IsPolynomialRingsExistsPred266 N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem artin_galois_eq_zero_lem_920 (σ : ℂ →+* ℂ) (l : ℂ) : artinGaloisDef_778 σ l 0 = 0 := map_zero _

theorem artin_galois_le_lem_3202 (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ PolynomialRingsNs1210 A B d C := by
  unfold PolynomialRingsNs1210
  positivity

end

end PolynomialRingsNs360.G
