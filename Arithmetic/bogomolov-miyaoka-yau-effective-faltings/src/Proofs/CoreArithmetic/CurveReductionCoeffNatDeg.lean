module
public import Proofs.CoreArithmetic.WittSubspaceCarryNsCoreArithmeticMem

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def coeff_nat_deg_mem_lem (Q : (WittSubspaceCarryNs p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom wittSubspaceDef_76)

def coreArithmeticDef_1288 (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) : (WittSubspaceCarryNs p S)[X][Y] := Q.map (mapRingHom (IsTensorLiouvilleEqPred8 f))

def derivDef_44 (Q : (WittSubspaceCarryNs p R)[X][Y]) : R[X][Y] :=
  coeffDef_92 ((coreArithmeticDef_1288 ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (witt_teichmuller_prop_lem_4 (C X)) (witt_teichmuller_prop_lem_4 Y))

theorem deriv_eq_lem_200 (Q : (WittSubspaceCarryNs p R)[X][Y]) : coeff_nat_deg_mem_lem (derivative Q) = derivative (coeff_nat_deg_mem_lem Q) := by
  exact (derivative_map Q _).symm

theorem deriv_eq_lem_762 (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) :
    coreArithmeticDef_1288 f (derivative Q) = derivative (coreArithmeticDef_1288 f Q) := by
  exact (derivative_map Q _).symm

theorem core_arithmetic_eq_lem_8456 {Q : (WittSubspaceCarryNs p R)[X][Y]} (hQ : Q.Monic) : (coeff_nat_deg_mem_lem Q).Monic := hQ.map _

theorem core_arithmetic_eq_lem_21472 (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) :
    coeff_nat_deg_mem_lem (coreArithmeticDef_1288 f Q) = (coeff_nat_deg_mem_lem Q).map (mapRingHom f) := by
  simp only [coeff_nat_deg_mem_lem, coreArithmeticDef_1288, map_map, mapRingHom_comp, witt_subspace_eq_lem_1096]

theorem core_arithmetic_eq_lem_4362 {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) :
    coreArithmeticDef_1288 g (coreArithmeticDef_1288 f Q) = coreArithmeticDef_1288 (g.comp f) Q := by
  simp only [coreArithmeticDef_1288, map_map, mapRingHom_comp, witt_subspace_eq_lem_848]

theorem core_arithmetic_eq_lem_12504 (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) (x y : WittSubspaceCarryNs p R) :
    IsTensorLiouvilleEqPred8 f (Q.evalEval x y) = (coreArithmeticDef_1288 f Q).evalEval (IsTensorLiouvilleEqPred8 f x) (IsTensorLiouvilleEqPred8 f y) := by
  exact (map_mapRingHom_evalEval (IsTensorLiouvilleEqPred8 f) Q x y).symm

theorem core_arithmetic_eq_lem_7156 (f : R →+* S) (Q : (WittSubspaceCarryNs p R)[X][Y]) :
    derivDef_44 (coreArithmeticDef_1288 f Q) = (derivDef_44 Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := core_arithmetic_eq_lem_12504 (p := p) (mapRingHom (mapRingHom f)) (coreArithmeticDef_1288 ((C : R[X] →+* R[X][Y]).comp C) Q)
    (witt_teichmuller_prop_lem_4 (C X)) (witt_teichmuller_prop_lem_4 Y)
  simp only [witt_subspace_eq_lem_1490, coe_mapRingHom, map_C, map_X] at key
  rw [derivDef_44, derivDef_44, core_arithmetic_eq_lem_4362, h, ← core_arithmetic_eq_lem_4362, ← key, witt_subspace_eq_lem_280, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem core_arithmetic_eq_lem_3810 (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem core_arithmetic_eq_lem_7228 (Q : (WittSubspaceCarryNs p R)[X][Y]) (x y : WittSubspaceCarryNs p S) :
    wittSubspaceDef_76 ((coreArithmeticDef_1288 (algebraMap R S) Q).evalEval x y) =
      aevalAeval (wittSubspaceDef_76 x) (wittSubspaceDef_76 y) (coeff_nat_deg_mem_lem Q) := by
  rw [core_arithmetic_eq_lem_3810, ← core_arithmetic_eq_lem_21472, coeff_nat_deg_mem_lem, map_mapRingHom_evalEval]

theorem core_arithmetic_eq_lem_18554 (Q : (WittSubspaceCarryNs p R)[X][Y]) (x y : S) :
    coeffDef_92 ((coreArithmeticDef_1288 (algebraMap R S) Q).evalEval (witt_teichmuller_prop_lem_4 x) (witt_teichmuller_prop_lem_4 y)) = aevalAeval x y (derivDef_44 Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := core_arithmetic_eq_lem_12504 (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (coreArithmeticDef_1288 ((C : R[X] →+* R[X][Y]).comp C) Q) (witt_teichmuller_prop_lem_4 (C X)) (witt_teichmuller_prop_lem_4 Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [witt_subspace_eq_lem_1490, witt_subspace_eq_lem_1490, hx, hy] at key
  rw [derivDef_44, ← h, ← core_arithmetic_eq_lem_4362, ← key, witt_subspace_eq_lem_280]
  rfl

theorem deriv_eq_lem_818 [CharP S p] (Q : (WittSubspaceCarryNs p R)[X][Y]) (x : S) (y : WittSubspaceCarryNs p S) :
    coeffDef_92 ((coreArithmeticDef_1288 (algebraMap R S) Q).evalEval (witt_teichmuller_prop_lem_4 x) y) = aevalAeval x (wittSubspaceDef_76 y) (derivDef_44 Q) +
      aevalAeval x (wittSubspaceDef_76 y) (derivative (coeff_nat_deg_mem_lem Q)) ^ p * coeffDef_92 y := by
  conv_lhs => rw [← witt_subspace_eq_lem_2870 y, ← map_evalRingHom_eval, deriv_eq_lem_836, witt_subspace_eq_lem_1066,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← deriv_eq_lem_762,
    core_arithmetic_eq_lem_18554, core_arithmetic_eq_lem_7228]
  simp only [prime_eq_zero_lem_64, deriv_eq_lem_200]

end Arithmetic2.CurveReduction
