module
public import Proofs.PolynomialRings.RothMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def matrixLinearDef_1560 (R : ℕ) {n : ℕ} (v : ConvexMeasureNs106 fun _ : Option (Fin 3) => n) : ConvexMeasureNs106 fun _ : PolynomialRingsStruct322 R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def IsPrimeSuppMemPred (R : ℕ) {n : ℕ} (v : ConvexMeasureNs106 fun _ : Option (Fin 3) => n) : ConvexMeasureNs106 fun _ : PolynomialRingsStruct234 R => n :=
  ⟨(Option.elim v.1.1 (mvpolyPolyPrimeDef_30 R 0) (mvpolyPolyPrimeDef_30 R), v.1.2), v.2⟩

private theorem matrix_linear_eq_lem_11036 {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : ConvexMeasureNs106 dep → ConvexMeasureNs106 h_step_hyp_6540) (a : CombinatoricsGraphNs4 dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * val_iff_lem_160 p (f v) = ω v.1.1 * val_iff_lem_160 p v) :
    deg_ne_lem p ω' (Finsupp.mapDomain f a) = deg_ne_lem p ω a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < h_step_hyp_6540 v.1}) (c : ℕ) => c • (ω' i.1.1 * val_iff_lem_160 p (dep := h_step_hyp_6540) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v core_arithmetic_eq_lem_15176 => by rw [hf v core_arithmetic_eq_lem_15176]

private theorem matrix_linear_eq_of_prime_lem_104 {p : ℕ} [Fact p.Prime] {n : ℕ} (a : CombinatoricsGraphNs4 fun _ : Option (Fin 3) => n) :
    deg_ne_lem p polynomialRingsDef_978 (a.filter fun v => v.1.1 = none) = deg_ne_lem p polynomialRingsDef_978 a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [witt_subspace_le_lem_1044]
  suffices h : deg_ne_lem p polynomialRingsDef_978 (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
  have h0 : polynomialRingsDef_978 v.1.1 = 0 := by simp [polynomialRingsDef_978, core_arithmetic_eq_lem_15176.2]
  rw [h0, zero_mul, smul_zero]

theorem matrix_linear_eq_lem_10040 : IsMvpolyPolyPrimeLePred14 := by
  classical
  intro p _ n d k R F Q E hd _ h_exp_eq_hyp_8 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_hyp_46626 : ∀ l, polynomialRingsDef_978 l ≤ polynomialRingsDef_650 d l := fun l => by
    unfold polynomialRingsDef_978 polynomialRingsDef_650; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ polynomialRingsDef_650 d l := fun l => by
    unfold polynomialRingsDef_650; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ polynomialRingsDef_650 d l := fun l => by
    unfold polynomialRingsDef_650; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h_mem_hyp_4078 : deg_ne_lem p (polynomialRingsDef_650 d) a = E := supp_iff_lem_32.1 hE a ha
  have h_le_hyp_8424 : 1 ≤ deg_ne_lem p polynomialRingsDef_978 a := supp_iff_lem_72.1 hg a ha
  set complex_analytic_eq_lem_432 := a.filter fun v => v.1.1 = none with h_step_hyp_10424
  set combinatoricsGraphDef_350 := a.filter fun v => ¬ v.1.1 = none with h_step_hyp_26210
  have hsplit : deg_ne_lem p (polynomialRingsDef_650 d) a = deg_ne_lem p (polynomialRingsDef_650 d) complex_analytic_eq_lem_432 + deg_ne_lem p (polynomialRingsDef_650 d) combinatoricsGraphDef_350 := by
    rw [← witt_subspace_le_lem_1044, h_step_hyp_10424, h_step_hyp_26210, Finsupp.filter_add_filter_not]
  have h_le_hyp_14624 : 0 ≤ deg_ne_lem p (polynomialRingsDef_650 d) complex_analytic_eq_lem_432 := witt_subspace_le_lem_98 hw0 complex_analytic_eq_lem_432
  have h_le_hyp_12348 : deg_ne_lem p polynomialRingsDef_978 complex_analytic_eq_lem_432 ≤ k := by
    rw [matrix_linear_eq_of_prime_lem_104]
    exact (sum_le_lem_1482 h_step_hyp_46626 a).trans (h_mem_hyp_4078.trans_le h_exp_eq_hyp_8)
  have h_le_hyp_13704 : deg_ne_lem p 1 combinatoricsGraphDef_350 ≤ k := by
    refine (sum_le_lem_1482 hw1 combinatoricsGraphDef_350).trans ?_
    linarith
  rw [mvpolyPolyDef_790, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (Finsupp.mapDomain (matrixLinearDef_1560 R) complex_analytic_eq_lem_432) = deg_ne_lem p polynomialRingsDef_978 complex_analytic_eq_lem_432 := by
      refine matrix_linear_eq_lem_11036 polynomialRingsDef_978 1 (matrixLinearDef_1560 R (n := n)) complex_analytic_eq_lem_432 fun v core_arithmetic_eq_lem_15176 => ?_
      rw [h_step_hyp_10424, Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      have h1 : polynomialRingsDef_978 v.1.1 = 1 := by simp [polynomialRingsDef_978, core_arithmetic_eq_lem_15176.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (matrixLinearDef_1560 R) complex_analytic_eq_lem_432) 1,
      Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun b hb => ?_, supp_iff_lem_50.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [IsPolyCoeffNatDegLePred6, matrix_linear_eq_of_prime_lem_104]
      exact h_le_hyp_8424
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [IsPolyCoeffNatDegLePred6]
      exact h_le_hyp_12348
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
      rw [h_step_hyp_10424, Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := core_arithmetic_eq_lem_15176.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (IsPrimeSuppMemPred R) combinatoricsGraphDef_350) (1 : MatrixLinearNs370.AlgClosureLoc6 p) ∈
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
      refine supp_iff_lem_50.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [matrix_linear_eq_lem_11036 1 1 (IsPrimeSuppMemPred R (n := n)) combinatoricsGraphDef_350 fun v _ => rfl]
      exact h_le_hyp_13704
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 core_arithmetic_eq_lem_15176.2
    rfl

end Arithmetic2.Roth
