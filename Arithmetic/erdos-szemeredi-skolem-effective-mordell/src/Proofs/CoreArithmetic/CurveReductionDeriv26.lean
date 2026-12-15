module
public import Proofs.CoreArithmetic.CurveReductionCoeffNatDeg
public import Proofs.CoreArithmetic.CurveReductionPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def derivDef_26 (G Q : (WittSubspaceCarryNs p R)[X][Y]) : R[X][Y] :=
  derivative (coeff_nat_deg_mem_lem G) ^ p * derivDef_44 Q - derivative (coeff_nat_deg_mem_lem Q) ^ p * derivDef_44 G

def coreArithmeticDef_982 (G num den : (WittSubspaceCarryNs p R)[X][Y]) : R[X][Y] :=
  derivDef_26 G num * coeff_nat_deg_mem_lem den ^ p - derivDef_26 G den * coeff_nat_deg_mem_lem num ^ p

variable (p R) in
structure CoreArithmeticNs312 where
  G : (WittSubspaceCarryNs p R)[X][Y]
  num : (WittSubspaceCarryNs p R)[X][Y]
  den : (WittSubspaceCarryNs p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace CoreArithmeticNs312

def IsTensorLiouvilleEqPred8 (D : CoreArithmeticNs312 p R) (f : R →+* S) : CoreArithmeticNs312 p S where
  G := coreArithmeticDef_1288 f D.G
  num := coreArithmeticDef_1288 f D.num
  den := coreArithmeticDef_1288 f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def mvpolyPolyMvpolyDef_170 (D : CoreArithmeticNs312 p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * coreArithmeticDef_982 D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def value_2 (D : CoreArithmeticNs312 p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.mvpolyPolyMvpolyDef_170 B r * derivative (coeff_nat_deg_mem_lem D.G)) %ₘ coeff_nat_deg_mem_lem D.G).coeff ((coeff_nat_deg_mem_lem D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end CoreArithmeticNs312

theorem core_arithmetic_eq_lem_23868 (f : R →+* S) (G Q : (WittSubspaceCarryNs p R)[X][Y]) :
    derivDef_26 (coreArithmeticDef_1288 f G) (coreArithmeticDef_1288 f Q) = (derivDef_26 G Q).map (mapRingHom f) := by
  simp only [derivDef_26, core_arithmetic_eq_lem_21472, core_arithmetic_eq_lem_7156, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem core_arithmetic_eq_lem_22658 (f : R →+* S) (G num den : (WittSubspaceCarryNs p R)[X][Y]) :
    coreArithmeticDef_982 (coreArithmeticDef_1288 f G) (coreArithmeticDef_1288 f num) (coreArithmeticDef_1288 f den) = (coreArithmeticDef_982 G num den).map (mapRingHom f) := by
  simp only [coreArithmeticDef_982, core_arithmetic_eq_lem_23868, core_arithmetic_eq_lem_21472, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem CoreArithmeticNs312.sum_eq_lem_1944 [Nontrivial S] (D : CoreArithmeticNs312 p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.value_2 B r) = (D.IsTensorLiouvilleEqPred8 f).value_2 (B.map (mapRingHom f)) r := by
  have hnum : (D.IsTensorLiouvilleEqPred8 f).mvpolyPolyMvpolyDef_170 (B.map (mapRingHom f)) r = (D.mvpolyPolyMvpolyDef_170 B r).map (mapRingHom f) := by
    simp only [CoreArithmeticNs312.mvpolyPolyMvpolyDef_170, CoreArithmeticNs312.IsTensorLiouvilleEqPred8, core_arithmetic_eq_lem_22658, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have h_mem_hyp_3442 : coeff_nat_deg_mem_lem (D.IsTensorLiouvilleEqPred8 f).G = (coeff_nat_deg_mem_lem D.G).map (mapRingHom f) := core_arithmetic_eq_lem_21472 f D.G
  have h_measurable_hyp_90 : (coeff_nat_deg_mem_lem D.G).Monic := core_arithmetic_eq_lem_8456 hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [CoreArithmeticNs312.value_2, hnum, h_mem_hyp_3442, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ h_measurable_hyp_90, coeff_map, h_measurable_hyp_90.natDegree_map]
  simp only [CoreArithmeticNs312.IsTensorLiouvilleEqPred8, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end Arithmetic2.CurveReduction
