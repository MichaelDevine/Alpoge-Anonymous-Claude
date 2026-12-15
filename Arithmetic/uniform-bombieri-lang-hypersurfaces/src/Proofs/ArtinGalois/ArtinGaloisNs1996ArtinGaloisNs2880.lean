module
public import Proofs.WittSubspace.AmpleCotangentTangent2
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.ArtinGaloisNs1996

open AbcStatement MvPolynomial Module

structure ArtinGaloisNs2880 (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] ArtinGaloisNs2880.field ArtinGaloisNs2880.charZero

variable {R : ℕ}

def ArtinGaloisNs2880.WittSubspaceVanishingNs2 (Q : ArtinGaloisNs2880 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def ArtinGaloisNs2880.ConvexMeasureNs58 (Q : ArtinGaloisNs2880 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def ArtinGaloisNs2880.idealDef_2 (Q : ArtinGaloisNs2880 R) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  adjoin_x := Q.adjoin_x
  n := n
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def matrix_linear_dvd_of_ideal_prime_lem {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  matrixDetDef_16 (x ∘ e) (fun j i => deriv_sum_eq_of_coeff_lem j (x (e i))) I

def mvpolyPolyDerivDef_2 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def artinGaloisDef_96 {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem artin_galois_eq_lem_750 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    mvpolyPolyDerivDef_2 z θ (artinGaloisDef_96 l) = z l := by
  simp [mvpolyPolyDerivDef_2, artinGaloisDef_96]

theorem artin_galois_eq_lem_5428 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : mvpolyPolyDerivDef_2 z θ 0 = 1 := by
  simp [mvpolyPolyDerivDef_2]

theorem artin_galois_eq_lem_1260 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : mvpolyPolyDerivDef_2 z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [mvpolyPolyDerivDef_2]

end Arithmetic2.AmpleCotangent.ArtinGaloisNs1996
