module
public import Proofs.CoreArithmetic.CurveReductionDeriv26
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticMem

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : CoreArithmeticNs3732 T} {d : ℕ}

theorem core_arithmetic_mem_lem_1150 {G num den : (WittSubspaceCarryNs p T)[X][Y]} (hG : (Φ.primeDef_188 p).CoreArithmeticNs1288 d G)
    (hnum : (Φ.primeDef_188 p).CoreArithmeticNs1288 d num) (hden : (Φ.primeDef_188 p).CoreArithmeticNs1288 d den) :
    coreArithmeticDef_982 G num den ∈ (Φ.CombinatoricsGraphNs350 d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have h_step_hyp_26672 : ∀ {Q : (WittSubspaceCarryNs p T)[X][Y]}, (Φ.primeDef_188 p).CoreArithmeticNs1288 d Q →
      coeff_nat_deg_mem_lem Q ^ p ∈ (Φ.CombinatoricsGraphNs350 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem h.coeff_nat_deg_mem_lem.core_arithmetic_mem_lem_1286 p) le_rfl (by simp)
  have diff_deriv_eq_lem_12 : ∀ {Q : (WittSubspaceCarryNs p T)[X][Y]}, (Φ.primeDef_188 p).CoreArithmeticNs1288 d Q →
      derivative (coeff_nat_deg_mem_lem Q) ^ p ∈ (Φ.CombinatoricsGraphNs350 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem (CoreArithmeticNs3732.deriv_mem_lem_4 h.coeff_nat_deg_mem_lem.core_arithmetic_mem_lem_1286) p) le_rfl
      (by simp)
  have h_step_hyp_50860 : ∀ {Q : (WittSubspaceCarryNs p T)[X][Y]}, (Φ.primeDef_188 p).CoreArithmeticNs1288 d Q →
      derivDef_26 G Q ∈ (Φ.CombinatoricsGraphNs350 d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold derivDef_26
    refine sub_mem ?_ ?_
    · exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).mul_mem (diff_deriv_eq_lem_12 hG) (CoreArithmeticNs3732.core_arithmetic_mem_lem_650 h.core_arithmetic_mem_lem_1286))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).mul_mem (diff_deriv_eq_lem_12 h) (CoreArithmeticNs3732.core_arithmetic_mem_lem_650 hG.core_arithmetic_mem_lem_1286))
        (le_of_eq (by ring)) le_rfl
  unfold coreArithmeticDef_982
  refine sub_mem ?_ ?_
  · exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).mul_mem (h_step_hyp_50860 hnum) (h_step_hyp_26672 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 ((Φ.CombinatoricsGraphNs350 d).mul_mem (h_step_hyp_50860 hden) (h_step_hyp_26672 hnum)) (le_of_eq (by ring)) le_rfl

structure CoreArithmeticNs312.CoreArithmeticNs1288 (D : CoreArithmeticNs312 p T) (Φ : CoreArithmeticNs3732 T) (d : ℕ) : Prop where
  G : (Φ.primeDef_188 p).CoreArithmeticNs1288 d D.G
  num : (Φ.primeDef_188 p).CoreArithmeticNs1288 d D.num
  den : (Φ.primeDef_188 p).CoreArithmeticNs1288 d D.den
  n : Φ.CoreArithmeticNs1288 d (C D.n)
  m : Φ.CoreArithmeticNs1288 d (C D.m)
  a : Φ.CoreArithmeticNs1288 d (C D.a)
  U : Φ.CoreArithmeticNs1288 d D.U

theorem CoreArithmeticNs312.core_arithmetic_mem_lem_138 {D : CoreArithmeticNs312 p T} (hD : D.CoreArithmeticNs1288 Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.CombinatoricsGraphNs350 d).F c 0) (r : ℕ) :
    D.value_2 B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have h_le_hyp_7764 : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have h_mem_hyp_3442 := hD.G.coeff_nat_deg_mem_lem
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.mvpolyPolyMvpolyDef_170 B r * derivative (coeff_nat_deg_mem_lem D.G) ∈ (Φ.CombinatoricsGraphNs350 d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).mul_mem
      ((Φ.CombinatoricsGraphNs350 d).mul_mem hB (core_arithmetic_mem_lem_1150 hD.G hD.num hD.den)) ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem hD.U.core_arithmetic_mem_lem_1286 p))
      ((Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem hD.a.core_arithmetic_mem_lem_1286 (3 * p))
        ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem hD.n.core_arithmetic_mem_lem_1286 (2 * p - r)))) (CoreArithmeticNs3732.deriv_mem_lem_4 h_mem_hyp_3442.core_arithmetic_mem_lem_1286)
    rw [CoreArithmeticNs312.mvpolyPolyMvpolyDef_170, hC]
    refine (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_7764 hD0, mul_le_mul_of_nonneg_right hp hD0]
  have h_eq_hyp_310 := h_mem_hyp_3442.core_arithmetic_mem_lem_80 (core_arithmetic_eq_lem_8456 hG) hM
  have h_step_hyp_40776 := (Φ.coreArithmeticDef_1730 d).coeff_mem_lem_58 h_eq_hyp_310 ((coeff_nat_deg_mem_lem D.G).natDegree - 1)
  obtain ⟨-, matrix_eq_lem_588⟩ := hD.m
  have polynomial_rings_exists_lem_126 : D.m ∈ (Φ.coreArithmeticDef_1730 d).F (d * D.m.natDegree) 0 :=
    Φ.nat_deg_mem_of_coeff_lem d hm fun i _ => by simpa using (matrix_eq_lem_588 0).2 i
  have hmp : D.m ^ p ∈ (Φ.coreArithmeticDef_1730 d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.coreArithmeticDef_1730 d).witt_subspace_mem_of_witt_lem_2 ((Φ.coreArithmeticDef_1730 d).witt_subspace_mem_of_witt_lem polynomial_rings_exists_lem_126 p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeff_mem_lem_58 (Φ.core_arithmetic_mem_of_nat_deg_lem_2 (hm.pow p) hmp h_step_hyp_40776) _

end Arithmetic2.CurveReduction
