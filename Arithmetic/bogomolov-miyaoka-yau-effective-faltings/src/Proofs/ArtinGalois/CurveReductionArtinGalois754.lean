module
public import Proofs.CoreArithmetic.CurveReductionMvpolyPolyNat
public import Proofs.ArtinGalois.CurveReductionPrimeExistsPred196
public import Proofs.ArtinGalois.CurveReductionPow

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def ArtinGaloisNs502.artinGaloisDef_754 (s : ArtinGaloisNs502) : ℕ := 4 * s.σ.coreArithmeticDef_362 ^ 2

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) (A B : s.σ.Γ)

def artinGaloisDef_1590 (_C : ArtinGaloisNs1470 la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  artinGaloisDef_1340 e (la B) j / artinGaloisDef_1340 e (la A) 0

def artinGaloisDef_350 : X.K := C.artinGaloisDef_1590 A B 0 ^ s.σ.coreArithmeticDef_362 * C.matrixDef_20 B

abbrev matrix_linear_eq_lem_10600 : X.F[X] := derivDef_84 s.σ.coreArithmeticDef_362 (C.G A)

abbrev artinGaloisDef_1290 : X.F[X][Y] := (C.matrixDef_10 (.inl A)).coeffSumDef (C.artinGaloisDef_350 A B)

abbrev coeffDef_88 : X.F := (((C.artinGaloisDef_1290 A B).coeff 0).coeff (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362))⁻¹

abbrev polyCoeffDef_4 : X.F[X] := Polynomial.C (C.coeffDef_88 A B) * (C.artinGaloisDef_1290 A B).coeff 0

structure ArtinGaloisNs666 (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.coreArithmeticDef_362
  eq : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N = u

structure ArtinGaloisNs1794 (P : CoreArithmeticNs244 X.F) : Prop where
  num : C.ArtinGaloisNs666 A P.num (C.artinGaloisDef_1590 A B 1 * C.matrixDef_20 A)
  den : C.ArtinGaloisNs666 A P.den (C.artinGaloisDef_1590 A B 0 * C.matrixDef_20 A)
  n_eq : P.n = C.matrix_linear_eq_lem_10600 A ^ s.artinGaloisDef_754
  nonzero : CoreArithmeticNs3932 P.prop_fld_352 P.prop_fld_1234 P.n
  polar : C.ArtinGaloisNs666 A P.prop_fld_1980 (aeval (C.artinGaloisDef_1550 A) P.n / C.matrixDef_20 A ^ s.σ.coreArithmeticDef_362)
  eqn : P.χ = C.artinGaloisDef_1290 A B
  lcInv : P.lcInv = C.coeffDef_88 A B
  wronskian : C.ArtinGaloisNs666 A P.prop_fld_684 (aeval (C.artinGaloisDef_1550 A) (P.n * P.coeffDef_66 ^ s.artinGaloisDef_754) /
    aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.coeffDef_66 ^ s.artinGaloisDef_754).degree
  artin_galois_eq_lem_1140 : P.coeffDef_66 ^ s.artinGaloisDef_754 ∣ 1 - P.a * P.n

structure PrimeSpectrumCoprimeStruct {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) (C.polyCoeffDef_4 A B)
  coprime : ∃ m n : (X.place l hl).reduction.matrixLinearDef_1540[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.convex_measure_eq_lem_122) = (C.polyCoeffDef_4 A B).map (algebraMap X.F X.convex_measure_eq_lem_122) ∧
    n.map (algebraMap _ X.convex_measure_eq_lem_122) = (C.matrix_linear_eq_lem_10600 A).map (algebraMap X.F X.convex_measure_eq_lem_122)
  polynomial_rings_mem_of_val_lem_8 : ∀ j, algebraMap X.K X.L (C.artinGaloisDef_1590 A B j) ∈ (X.place l hl).reduction.W
  prop_fld_1366 : (X.place l hl).reduction.artinGaloisDef_2 (algebraMap X.K X.L (C.artinGaloisDef_1590 A B 0)) = 1
  core_arithmetic_eq_lem_19474 :
    (X.place l hl).reduction.artinGaloisDef_2 (algebraMap X.K X.L (matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (C.artinGaloisDef_1550 B))) = 1

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
