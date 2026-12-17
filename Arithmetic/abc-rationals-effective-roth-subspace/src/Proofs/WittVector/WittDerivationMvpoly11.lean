import Proofs.Polynomial.PolyFinrankLinearMap3

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

abbrev mvpolyDef_105 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def wittMvpolyDef_11 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (mvpolyDef_105 K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def aux_decl_236 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] mvpolyDef_105 K :=
  MvPolynomial.rename fun j => (j, 0)

def aux_sym_9140 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def aux_sym_9031 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * aux_sym_9140 a v.1

def mvpolyEvalDef_25 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def mvpolyPolyAevalDef_6 (Δ : aux_sym_5167.D.AuxStruct153 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def aux_sym_3584 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def mvpolyPolyAevalDef (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def mvpolySumDef_27 (a e : ℕ) (u : K[X][X]) : mvpolyDef_105 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : mvpolyDef_105 K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def mvpolyDef_328 (p : ℕ) : mvpolyDef_105 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def mvpolyDef_253 (p a : ℕ) : mvpolyDef_105 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : mvpolyDef_105 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def polyDef_124 (p a N : ℕ) (q qs aux_sym_626 : K[X][X]) : mvpolyDef_105 K :=
  mvpolySumDef_27 a (auxDef_3432 p a N) q +
    mvpolySumDef_27 a (auxDef_3432 p a N - (a + 1) * p) qs * mvpolyDef_253 p a +
    mvpolySumDef_27 a (auxDef_3432 p a N - 2 * p) aux_sym_626 * mvpolyDef_328 p

end

def auxDef_4118 {B : Type} [CommRing B] (aux_sym_1652 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => aux_sym_1652 u
  | j + 2 => g * aux_sym_1652 (auxDef_4118 aux_sym_1652 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (aux_sym_1652 g * auxDef_4118 aux_sym_1652 g u (j + 1))

def aux_decl_743 (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (aux_sym_1652 : Derivation K B B)
    (g aux_sym_6643 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-aux_sym_6643) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * auxDef_4118 aux_sym_1652 g u j

def derivationMvpolyDef_3 (p : ℕ) (K : Type) [CommRing K] : Derivation K (mvpolyDef_105 K) (mvpolyDef_105 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (mvpolyDef_105 K)
    (mvpolyDef_105 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : mvpolyDef_105 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (mvpolyDef_105 K)
        (mvpolyDef_105 K))

structure AuxNs5571 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  fld_1253 : MvpolyPolyCoeffStruct2 a N aux_sym_5668
  fld_1877 : ∃ (α β : K) (lam : aux_sym_5167.D.AuxStruct153 K),
    MvpolyStruct a N (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)) α β lam
  mvpoly_eval_fld : MvPolynomial.eval ![0, 1] (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map
    (MvPolynomial.map wittRingHomPrimeDef))
    (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)))) ≠ 0
  aux_sym_10902 : C0.IsWeightedHomogeneous (aux_sym_9140 a) (p * (a * N))
  witt_mvpoly_fld : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K)
      (mvpolyEvalDef_25 aux_sym_5668)).coeff 1 =
    ∑ j, aux_decl_236 K (MvPolynomial.pderiv j
        (MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668)) ^ p) * MvPolynomial.X (j, 1) +
      aux_decl_236 K C0
  mvpoly_fld_5 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668))

def wittMvpolyPolyDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), AuxNs5571 p K a N aux_sym_5668 C0 → 12 * a * N ^ 2 < p →
  PolyNormStruct p a N (aux_sym_3584 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))) b (mvpolyPolyAevalDef C0)
    (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))
      (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))) →
  ∀ q qs aux_sym_626 R R' : K[X][X],
    AuxNs4748 p (aux_sym_3584 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))) b
      (mvpolyPolyAevalDef C0)
      (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))
        (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))) q qs aux_sym_626 R R' →
    polyDef_123 p a N (auxDef_12160 p N : ℤ) R R' →
    aux_sym_5568 a (auxDef_3432 p a N : ℕ) q →
    aux_sym_5568 a ((auxDef_3432 p a N : ℤ) - (a + 1) * p) qs →
    aux_sym_5568 a ((auxDef_3432 p a N : ℤ) - 2 * p) aux_sym_626 →
    (polyDef_124 p a N q qs aux_sym_626).IsWeightedHomogeneous (aux_sym_9031 a p)
      (auxDef_3432 p a N) ∧
    aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))
          (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))) ^ p *
        polyDef_124 p a N q qs aux_sym_626 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (auxDef_3432 p a N + auxDef_12160 p N),
        aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K)
          (mvpolyEvalDef_25 aux_sym_5668)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
        (MvPolynomial.map wittRingHomPrimeDef)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (wittMvpolyDef_11 p K) (mvpolyEvalDef_25 aux_sym_5668)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map
        (MvPolynomial.map wittRingHomPrimeDef))
        (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)))) ≠ 0 →
      polyEvalDef_24 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        polyEvalDef_24 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (mvpolyDef_328 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (polyDef_124 p a N q qs aux_sym_626) ≠ 0

end aux_sym_4781.AuxNs6255
