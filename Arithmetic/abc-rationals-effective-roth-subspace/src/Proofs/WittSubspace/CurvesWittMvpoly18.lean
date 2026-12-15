import Proofs.PolynomialRings.CurvesCombinatoricsGraphNs552

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

abbrev wittMvpolyDef_18 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def wittMvpolyPolyDef_50 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (wittMvpolyDef_18 K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def IsWittSubspaceLtPred (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] wittMvpolyDef_18 K :=
  MvPolynomial.rename fun j => (j, 0)

def wittSubspaceDef_870 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def mvpolyPolyDef_1180 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * wittSubspaceDef_870 a v.1

def mvpolyPolyMvpolyDef_146 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def mvpolyPolyDef_348 (Δ : Arithmetic2.D.ArtinGaloisNs1316 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def mvpolyPolyDef_462 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def mvpolyPolyMvpolyDef_50 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def mvpolyPolySumDef_48 (a e : ℕ) (u : K[X][X]) : wittMvpolyDef_18 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : wittMvpolyDef_18 K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def mvpolyPolyDef_1328 (p : ℕ) : wittMvpolyDef_18 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def mvpolyPolyDef_1082 (p a : ℕ) : wittMvpolyDef_18 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : wittMvpolyDef_18 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def absDef_336 (p a N : ℕ) (q qs core_arithmetic_eq_lem_856 : K[X][X]) : wittMvpolyDef_18 K :=
  mvpolyPolySumDef_48 a (polynomialRingsDef_322 p a N) q +
    mvpolyPolySumDef_48 a (polynomialRingsDef_322 p a N - (a + 1) * p) qs * mvpolyPolyDef_1082 p a +
    mvpolyPolySumDef_48 a (polynomialRingsDef_322 p a N - 2 * p) core_arithmetic_eq_lem_856 * mvpolyPolyDef_1328 p

end

def absDef_174 {B : Type} [CommRing B] (matrixDef_160 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => matrixDef_160 u
  | j + 2 => g * matrixDef_160 (absDef_174 matrixDef_160 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (matrixDef_160 g * absDef_174 matrixDef_160 g u (j + 1))

def ideal_eq_lem_276 (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixDef_160 : Derivation K B B)
    (g polynomial_rings_lt_lem_158 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-polynomial_rings_lt_lem_158) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * absDef_174 matrixDef_160 g u j

def wittMvpolyPolyDef_28 (p : ℕ) (K : Type) [CommRing K] : Derivation K (wittMvpolyDef_18 K) (wittMvpolyDef_18 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (wittMvpolyDef_18 K)
    (wittMvpolyDef_18 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : wittMvpolyDef_18 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (wittMvpolyDef_18 K)
        (wittMvpolyDef_18 K))

structure CoreArithmeticNs3270 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  h_step_hyp_25264 : MvpolyPolyStruct242 a N IsNormExistsPred56
  prop_fld_1484 : ∃ (α β : K) (lam : Arithmetic2.D.ArtinGaloisNs1316 K),
    PolynomialRingsStruct34 a N (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)) α β lam
  mvpoly_poly_fld_4 : MvPolynomial.eval ![0, 1] (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map
    (MvPolynomial.map wittPrimeDef_8))
    (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)))) ≠ 0
  weighted_homog_eq_lem_32 : C0.IsWeightedHomogeneous (wittSubspaceDef_870 a) (p * (a * N))
  val_fld_1032 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K)
      (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)).coeff 1 =
    ∑ j, IsWittSubspaceLtPred K (MvPolynomial.pderiv j
        (MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)) ^ p) * MvPolynomial.X (j, 1) +
      IsWittSubspaceLtPred K C0
  mvpoly_poly_fld_8 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56))

def IsWittMvpolyPolyLtPred24 : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), CoreArithmeticNs3270 p K a N IsNormExistsPred56 C0 → 12 * a * N ^ 2 < p →
  DerivDerivIrredStruct p a N (mvpolyPolyDef_462 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))) b (mvpolyPolyMvpolyDef_50 C0)
    (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))
      (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))) →
  ∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X],
    CoreArithmeticNs2784 p (mvpolyPolyDef_462 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))) b
      (mvpolyPolyMvpolyDef_50 C0)
      (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))
        (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))) q qs core_arithmetic_eq_lem_856 R R' →
    IsPolynomialRingsEqPred902 p a N (polynomialRingsDef_1078 p N : ℤ) R R' →
    CombinatoricsGraphNs552 a (polynomialRingsDef_322 p a N : ℕ) q →
    CombinatoricsGraphNs552 a ((polynomialRingsDef_322 p a N : ℤ) - (a + 1) * p) qs →
    CombinatoricsGraphNs552 a ((polynomialRingsDef_322 p a N : ℤ) - 2 * p) core_arithmetic_eq_lem_856 →
    (absDef_336 p a N q qs core_arithmetic_eq_lem_856).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
      (polynomialRingsDef_322 p a N) ∧
    IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))
          (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))) ^ p *
        absDef_336 p a N q qs core_arithmetic_eq_lem_856 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (polynomialRingsDef_322 p a N + polynomialRingsDef_1078 p N),
        IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K)
          (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
        (MvPolynomial.map wittPrimeDef_8)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (wittMvpolyPolyDef_50 p K) (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map
        (MvPolynomial.map wittPrimeDef_8))
        (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)))) ≠ 0 →
      polynomialRingsDef_830 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        polynomialRingsDef_830 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (mvpolyPolyDef_1328 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (absDef_336 p a N q qs core_arithmetic_eq_lem_856) ≠ 0

end ExplicitBounds.Curves
