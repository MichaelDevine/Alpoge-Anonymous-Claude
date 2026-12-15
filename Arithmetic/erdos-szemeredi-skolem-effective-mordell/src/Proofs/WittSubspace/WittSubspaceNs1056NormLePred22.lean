module
public import Proofs.WittSubspace.RothWittPrime4

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable (p : ℕ)

def IsNormLePred22 (i j : Fin 2) : ConvexMeasureNs106 wittPrimeDef_4 := ⟨(i, (j : ℕ)), j.isLt⟩

def mvpolyPolySuppDef_86 (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def mvpolyPolyDef_976 (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def CombinatoricsGraphNs300 (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev CoreArithmeticNs2718 : Type := MatrixLinearNs370.AlgClosureLoc6 p
abbrev MatrixLinearNs1918 : Type := MvPolynomial (Fin 2) (CoreArithmeticNs2718 p)
abbrev ArtinGaloisNs444 : Type := Polynomial (MatrixLinearNs1918 p)

def mvpolyPolyMvpolyDef_204 (Φ : MvPolynomial (Fin 2) ℤ) : MatrixLinearNs1918 p := map (Int.castRingHom (CoreArithmeticNs2718 p)) Φ

def mvpolyPolyMvpolyDef_56 (Φ : MvPolynomial (Fin 2) ℤ) : MatrixLinearNs1918 p := map (Int.castRingHom (CoreArithmeticNs2718 p)) (mvpolyPolySuppDef_86 p Φ)

def ArtinGaloisNs210 (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (mvpolyPolyMvpolyDef_204 p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p Φ ∧ ¬ (X 1 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p Φ))

def lo : MatrixLinearNs1918 p →ₐ[CoreArithmeticNs2718 p] CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 := rename fun i => IsNormLePred22 i 0

def MatrixLinearNs2518 (a b : ℕ) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 :=
  C (b : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 0) ^ p * X (IsNormLePred22 0 1) - C (a : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 0) ^ p * X (IsNormLePred22 1 1)

def IsCoreArithmeticEqPred10 (a b : ℕ) : ArtinGaloisNs444 p →+* CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 := Polynomial.eval₂RingHom (lo p).toRingHom (MatrixLinearNs2518 p a b)

def artin_galois_mem_of_mvpoly_poly_lem_22 (a b : ℕ) (x : Fin 2 → ℤ) (f : ArtinGaloisNs444 p) : CoreArithmeticNs2718 p := ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) (IsCoreArithmeticEqPred10 p a b f)

def mvpolyPolyDerivDef_70 (b : ℕ) (f : ArtinGaloisNs444 p) : ArtinGaloisNs444 p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def mvpolyPolyDerivDef_54 (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : ArtinGaloisNs444 p :=
  Polynomial.C (pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Ψ)

def mvpolyPolyDerivDef_80 (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : ArtinGaloisNs444 p :=
  -(Polynomial.C (pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Ψ)

def CoreArithmeticNs2920 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : MatrixLinearNs1918 p :=
  C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) + C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ)

def polyZmodMvpolyDef (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : ArtinGaloisNs444 p :=
  Polynomial.C (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l)) * mvpolyPolyDerivDef_54 p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m)) * mvpolyPolyDerivDef_80 p a Ψ

def IsWeightedHomogCoeffEqZeroPred (a b E : ℕ) (f : ArtinGaloisNs444 p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def IsPolyWeightedHomogPrimeExistsPred (a b : ℕ) (h : MatrixLinearNs1918 p) (om : ArtinGaloisNs444 p) (r : ℕ) (Q : ArtinGaloisNs444 p) : Prop :=
  ∃ (s : MatrixLinearNs1918 p) (w n : ℕ) (c : ℕ → MatrixLinearNs1918 p), s.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def IsPolyWeightedHomogMatrixExistsPred (a b : ℕ) (h : MatrixLinearNs1918 p) (om : ArtinGaloisNs444 p) : Prop :=
  ∃ (u v g : MatrixLinearNs1918 p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w ∧ IsRelPrime u h ∧ mvpolyPolyDerivDef_70 p b om = Polynomial.C (h ^ (p - 1) * g)

def deriv_dvd_lem (b T : ℕ) (Q : ArtinGaloisNs444 p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (MatrixLinearNs1918 p) := fun k j => ((mvpolyPolyDerivDef_70 p b)^[k] Q).coeff j

end

end Arithmetic2.Roth.WittSubspaceNs1056
