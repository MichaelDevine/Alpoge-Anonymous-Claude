import Proofs.PolynomialRings.CoreArithmeticNs2162Value2
import Proofs.LinearRecurrence.CoreArithmeticNs2162LinearRecurrenceNs90
import Proofs.ArtinGalois.LinearRecurrenceNs130CoeffTotDeg

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticNs2430 CoreArithmeticEchelonNs2)
open LinearRecurrenceNs130 (coeff_tot_deg_le_of_abs_lem CoreArithmeticEchelonNs SchemesCurvesNs520 LinearRecurrenceNs4 matrix_linear_nonempty_lem_12 MatrixLinearNs1476 shift IsAbsEqZeroPred18 ComplexAnalyticStruct8)

def IsLinearRecurrenceEqPred242 {g n k d : ℕ} (M : SchemesCurvesNs12 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : LinearRecurrenceNs90 k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.toCoreArithmeticNs2430 k a → f.1 = shift M.toCoreArithmeticNs2430 (k + 1) a' → MatrixLinearNs1476 φ f u.1) ∧
    ∀ i, u.2 i = (value_2 (M.val i) (shift M.toCoreArithmeticNs2430 k a), value_2 (M.val i) (shift M.toCoreArithmeticNs2430 (k + 1) a'))

def IsMvpolyPolySeparableIffPred : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (CoreArithmeticNs30 k)) ℤ, ∀ (d : ℕ) (u : Plane k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def IsLinearRecurrenceExistsPred4 : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → SchemesCurvesNs12 ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).CoreArithmeticModelNs ∧ (M p).card_le_of_prime_lem_16 = G) → (∀ q, (fun p => (M p).wittSubspaceDef_20 q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → LinearRecurrenceNs90 k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, IsLinearRecurrenceEqPred242 (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).CoreArithmeticNs3170) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def IsNcardExistsPred38 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), LinearRecurrenceNs4 φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (matrix_linear_nonempty_lem_12 φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def IsNcardExistsPred22 : Prop := ∀ (g k : ℕ) (C : CoreArithmeticNs2430 ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.CoreArithmeticModelNs →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → CoreArithmeticEchelonNs2 (k + 1) f.1 →
    ∃ φ : C.ring, CoreArithmeticEchelonNs2 k φ.1 ∧ k ≤ (matrix_linear_nonempty_lem_12 φ (x φ)).ncard ∧ InjOn (fun y => y f) (matrix_linear_nonempty_lem_12 φ (x φ))

def SchemesCurvesNs322 : Prop := ∀ (g k : ℕ) (C : CoreArithmeticNs2430 ℂ g), C.CoreArithmeticModelNs → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), SchemesCurvesNs520 C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (IsAbsEqZeroPred18 C.ring B ∪ Z)

def IsMvpolyPolyIffPred4 : Prop := ∀ (g n k d : ℕ) (M : SchemesCurvesNs12 ℂ g n) (a' : Fin (k + 1) → ℂ), M.CoreArithmeticModelNs → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : LinearRecurrenceNs90 k d n),
    MvPolynomial.eval a Q ≠ 0 → IsLinearRecurrenceEqPred242 M a a' u → u.General ∧ (u.PolynomialRingsNs74 ↔ M.CoreArithmeticNs1634) ∧ (M.CoreArithmeticNs1634 → u.CoreArithmeticNs3170)

def IsMvpolyPolyExistsPred40 : Prop := ∀ (g n k d : ℕ) (M : ℂ → SchemesCurvesNs12 ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).CoreArithmeticModelNs →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → LinearRecurrenceNs90 k d n), MvPolynomial.eval a Q ≠ 0 →
    ComplexAnalyticStruct8 (fun s => (M s).toCoreArithmeticNs2430) a (fun s => (u s).1) → IsLinearRecurrenceEqPred242 (M 0) a 0 (u 0) → LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 u → (M 0).ArtinGaloisNs2700

def IsMatrixLinearExistsPred6 : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : LinearRecurrenceNs90 k d n), 0 < k → ((u.tensorLiouvilleDef_6 κ).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74) ∧
  ((u.tensorLiouvilleDef_6 κ).CoreArithmeticNs3170 ↔ u.CoreArithmeticNs3170) ∧ ∀ (g : ℕ) (M M' : SchemesCurvesNs12 ℂ g n) Φ a a' b b', 2 * g ≤ k → M.CoreArithmeticModelNs → M'.CoreArithmeticModelNs →
    M.MatrixLinearNs62 M' κ⁻¹ Φ → (M.CoreArithmeticNs1634 ↔ M'.CoreArithmeticNs1634) ∧ (Φ (shift M.toCoreArithmeticNs2430 k a) = (κ : ℂ) ^ k • shift M'.toCoreArithmeticNs2430 k b →
      Φ (shift M.toCoreArithmeticNs2430 (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.toCoreArithmeticNs2430 (k + 1) b' → IsLinearRecurrenceEqPred242 M' b b' u →
        IsLinearRecurrenceEqPred242 M a a' (u.tensorLiouvilleDef_6 κ))

def ConvexMeasureCentralNs : Prop := ∀ (g n k d : ℕ) (M : ℂ → SchemesCurvesNs12 ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).wittSubspaceDef_20 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).card_le_of_prime_lem_16 = (M 0).card_le_of_prime_lem_16 ∧ (M s).CoreArithmeticModelNs) → ¬ (M 0).ArtinGaloisNs2700 →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).CoreArithmeticNs1634 ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → LinearRecurrenceNs90 k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).General ∧ ¬ LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 u ∧ ((u 0).PolynomialRingsNs74 ↔ (M 0).CoreArithmeticNs1634) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      IsLinearRecurrenceEqPred242 (M s) a 0 (u s) ∧ (u s).CoreArithmeticNs3170 ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def IsArtinGaloisIffPred84 : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → SchemesCurvesNs12 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → LinearRecurrenceNs90 k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → IsModel M N e M' → ¬ (M' 0).ArtinGaloisNs2700 →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).CoreArithmeticModelNs ∧ IsLinearRecurrenceEqPred242 (M s) a a' (y s) ∧ (y s).CoreArithmeticNs3170 ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, LinearRecurrenceNs90.IsModel y N (-e) u ∧ ((u 0).PolynomialRingsNs74 ↔ (M' 0).CoreArithmeticNs1634)

def IsArtinGaloisExistsPred518 : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : SchemesCurvesNs12 R g n), M.CoreArithmeticModelNs → M.Smooth2 → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : LinearRecurrenceNs90 k d n), ρ h ≠ 0 →
    IsLinearRecurrenceEqPred242 (M.map ρ) (fun j => a j) (fun j => a' j) u → u.CoreArithmeticNs3170 ∧ Function.Injective fun i => (u.2 i).2

structure IsMvpolyPolyDegLtPred4 : Prop where
  val_fld_2524 : LinearRecurrenceNs130.LinearRecurrenceNs64
  val_fld_2382 : LinearRecurrenceNs130.IsSubmoduleCoeffIffPred2
  val_fld_3280 : LinearRecurrenceNs130.IsSeparableNatDegEventuallyPred
  val_fld_4598 : LinearRecurrenceNs130.CoreArithmeticNs412
  val_fld_3776 : LinearRecurrenceNs130.IsPolyExistsPred22
  val_fld_3800 : LinearRecurrenceNs130.LinearRecurrenceNs78
  matrixLinearDef_136 : LinearRecurrenceNs130.MatrixLinearNs2736
  val_fld_442 : LinearRecurrenceNs130.IsNcardEventuallyPred
  val_fld_1196 : LinearRecurrenceNs130.IsSeparableNcardIffPred
  avoid : LinearRecurrenceNs130.MvpolyPolyCoeffStruct46
  val_fld_4252 : LinearRecurrenceNs130.IsNcardExistsPred32
  matrix_linear_le_of_mvpoly_poly_lem_2 : LinearRecurrenceNs130.MatrixLinearNs1498
  val_fld_4366 : Genus.WittSubspaceStruct108
  points : CoreArithmeticStruct500

def IsLinearRecurrenceEqPred214 : Prop := IsMvpolyPolyDegLtPred4 → IsMvpolyPolySeparableIffPred → IsLinearRecurrenceExistsPred4

def IsLinearRecurrenceEqPred60 : Prop := IsMvpolyPolyDegLtPred4 → IsNcardExistsPred38 → IsNcardExistsPred22

def IsArtinGaloisEqPred2004 : Prop := IsMvpolyPolyDegLtPred4 → SchemesCurvesNs322

def IsLinearRecurrenceEqPred8 : Prop := IsMvpolyPolyDegLtPred4 → IsLinearRecurrenceExistsPred4 → IsNcardExistsPred22 → SchemesCurvesNs322 → IsMvpolyPolyIffPred4

def IsLinearRecurrenceEqPred196 : Prop := IsMvpolyPolyDegLtPred4 → SchemesCurvesNs322 → IsMvpolyPolyExistsPred40

def IsWittSubspaceEqPred1508 : Prop := IsMvpolyPolyDegLtPred4 → IsMatrixLinearExistsPred6

def IsLinearRecurrenceEqPred158 : Prop := IsMvpolyPolyDegLtPred4 → IsLinearRecurrenceExistsPred4 → SchemesCurvesNs322 → IsMvpolyPolyIffPred4 → IsMvpolyPolyExistsPred40 → ConvexMeasureCentralNs

def IsArtinGaloisEqPred394 : Prop := IsMvpolyPolyDegLtPred4 → IsLinearRecurrenceExistsPred4 → IsMatrixLinearExistsPred6 → ConvexMeasureCentralNs → IsArtinGaloisIffPred84

def IsArtinGaloisEqPred60 : Prop := IsMvpolyPolyDegLtPred4 → IsMvpolyPolySeparableIffPred → IsLinearRecurrenceExistsPred4 → SchemesCurvesNs322 → IsMvpolyPolyIffPred4 → IsArtinGaloisExistsPred518

def IsArtinGaloisEqPred1200 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → IsMvpolyPolyDegLtPred4 → IsLinearRecurrenceExistsPred4 → IsArtinGaloisIffPred84 → IsArtinGaloisExistsPred518 → IsContExistsPred22 → IsContExistsPred20

structure WittSubspaceNs1034 : Prop where
  val_fld_5378 : IsMvpolyPolySeparableIffPred
  finrankDef_16 : IsNcardExistsPred38
  val_fld_5214 : IsLinearRecurrenceEqPred214
  val_fld_3710 : IsLinearRecurrenceEqPred60
  IsMvpolyPolyExistsPred114 : IsArtinGaloisEqPred2004
  val_fld_2984 : IsLinearRecurrenceEqPred8
  val_fld_6598 : IsLinearRecurrenceEqPred196
  transport : IsWittSubspaceEqPred1508
  central : IsLinearRecurrenceEqPred158
  val_fld_2544 : IsArtinGaloisEqPred394
  val_fld_3108 : IsArtinGaloisEqPred60
  core_arithmetic_eq_lem_1516 : IsArtinGaloisEqPred1200

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (a : IsContExistsPred10) (e : IsMvpolyPolyDegLtPred4) (t : IsContExistsPred22) :
    IsContExistsPred20 := by
  have val_fld_5214 := s.val_fld_5214 e s.val_fld_5378
  have val_fld_3710 := s.val_fld_3710 e s.finrankDef_16
  have IsMvpolyPolyExistsPred114 := s.IsMvpolyPolyExistsPred114 e
  have val_fld_2984 := s.val_fld_2984 e val_fld_5214 val_fld_3710 IsMvpolyPolyExistsPred114
  have val_fld_6598 := s.val_fld_6598 e IsMvpolyPolyExistsPred114
  have transport := s.transport e
  have central := s.central e val_fld_5214 IsMvpolyPolyExistsPred114 val_fld_2984 val_fld_6598
  have val_fld_2544 := s.val_fld_2544 e val_fld_5214 transport central
  have val_fld_3108 := s.val_fld_3108 e s.val_fld_5378 val_fld_5214 IsMvpolyPolyExistsPred114 val_fld_2984
  have core_arithmetic_eq_lem_1516 := s.core_arithmetic_eq_lem_1516 l a e val_fld_5214 val_fld_2544 val_fld_3108 t
  exact core_arithmetic_eq_lem_1516

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
