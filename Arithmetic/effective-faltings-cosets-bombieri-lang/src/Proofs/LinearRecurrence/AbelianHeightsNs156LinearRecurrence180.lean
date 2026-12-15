module

public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
public import Proofs.CoreArithmetic.PolynomialRingsNs1300CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1300CombinatoricsGraphDvd
public import Proofs.PolynomialRings.PolynomialRingsNs1300PrimeEq136
public import Proofs.CoreArithmetic.PolynomialRingsNs1300CoreArithmeticEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Polynomial Arithmetic2.V.EffectiveForm

private theorem linear_recurrence_prop_lem_180 {c a b m : ℤ} (h : IsPrimeDvdPred24 c m) :
    IsPrimeDvdPred24 (c * a * b) m := fun p hp matrix_linear_eq_lem_7668 h_nat_deg_hyp =>
  h p hp matrix_linear_eq_lem_7668 fun hpc => h_nat_deg_hyp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem separable_prop_lem_10 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem linear_recurrence_prop_lem_66 {G G' : ℕ → ℕ} (hG : Lift G G') (h_step_hyp_57742 : IsDiscrNatDegNeZeroPred G) :
    CoreArithmeticFieldNs40 G' := by
  intro r hr f matrix_eq_lem_1888 hfd hsq
  have h_step_hyp_40434 : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have h_mem_hyp_1882 : r < G' r := (hG.1.core_arithmetic_le_lem_36 r).trans_le h_step_hyp_40434
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := PolynomialRingsNs1300.core_arithmetic_eq_lem_2664 f core_arithmetic_eq_zero_lem_46
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := matrix_eq_lem_1888.of_mul_right
  have h_mem_hyp_1148 (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have h_step_hyp_41694 : c ∣ (r.factorial : ℤ) :=
    PolynomialRingsNs1300.combinatorics_graph_le_lem_2918 r (G' r) c g hc hg hgd.le h_mem_hyp_1882 h_mem_hyp_1148
  refine h_step_hyp_57742 r g c hg (by omega) hgd.le
    (PolynomialRingsNs1300.core_arithmetic_eq_lem_4168 g (by omega) hgs) hc0 h_step_hyp_41694 fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (linear_recurrence_prop_lem_180
      (PolynomialRingsNs1300.prime_eq_lem_136 c _ hgi (h_mem_hyp_1148 i (by omega))))

theorem linear_recurrence_eq_lem_152 : IsLinearRecurrenceEqPred156 := by
  intro G G' hG h_step_hyp_57742
  have hsq := linear_recurrence_prop_lem_66 hG h_step_hyp_57742
  refine ⟨hsq, fun g hg IsPolyCoeffNatDegLePred6 a b hb zmodDef_48 => hsq 3 (by norm_num) _ (separable_prop_lem_10 hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using zmodDef_48 i hi⟩
  rw [natDegree_comp, IsPolyCoeffNatDegLePred6, mul_eq_left₀ (by norm_num)]
  compute_degree!

end Corollaries.AbelianHeightsNs156
