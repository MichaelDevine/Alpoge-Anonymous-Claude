import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs1022ProdMemSubmodule

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1022
open MvPolynomial Set Submodule
theorem IsCoreArithmeticEqPred10 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (core_arithmetic_eq_lem_11002 : UniformPoints2.IsLinIndepSumLePred) (jac : UniformPoints2.MvpolyPolyMatrixStruct36) (card_le_of_mvpoly_poly_lem_20 : UniformPoints2.TensorLiouvilleNs22) : UniformPoints2.ArtinGaloisStruct224 := by
  obtain ⟨a, matrix_deriv_coeff_eq_lem, ha⟩ := card_le_of_mvpoly_poly_lem_20
  obtain ⟨c', cc, hc⟩ := core_arithmetic_eq_lem_11002
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((coreArithmeticDef_926 _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((coreArithmeticDef_926 _ _).2 matrix_deriv_coeff_eq_lem c1).2.1
  have matrix_linear_eq_lem_12938 : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((coreArithmeticDef_926 _ id).2 ((coreArithmeticDef_926 id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have combinatoricsGraphDef_634 : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((coreArithmeticDef_926 id _).2 Computable.id c2).1
  refine ⟨_, ((coreArithmeticDef_926 _ _).2 matrix_linear_eq_lem_12938 ((coreArithmeticDef_926 _ _).2 combinatoricsGraphDef_634 ((coreArithmeticDef_926 _ _).2 matrix_linear_eq_lem_12938 c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ac _ M ArtinGaloisNs2070 x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726 m artin_galois_le_lem_818 c cs
  obtain ⟨b, coreArithmeticDef_2134⟩ := id x1
  have tg := (matrix_linear_le_lem_2338 b).2
  simp only [coreArithmeticDef_2134, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D polynomial_rings_iff_lem_218 (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, coreArithmeticDef_2134]; exact isAlgebraic_one)
  have schemes_curves_lt_lem_130 := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, matrixLinearDef_936, hg⟩ := matrixDef_726 (l - m) (Nat.sub_pos_of_lt artin_galois_le_lem_818)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) polynomial_rings_exists_lem_180.2.1) matrixLinearDef_936
  have mem : ∀ h ∈ UniformBounds.IsSubmoduleIffPred18 D m fun O => UniformBounds.ht x O ^ c, u ^ (2 * s) * g * h ∈ UniformBounds.CombinatoricsGraphNs470 D (l * (2 * s + 1)) := fun h q => matrix_linear_mem_lem_2370 polynomial_rings_exists_lem_180.2.2.1 artin_galois_le_lem_818 cs hg (UniformBounds.submodule_iff_lem_30.1 q)
  generalize (UniformBounds.IsSubmoduleIffPred18 D m fun O => UniformBounds.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := matrix_linear_mem_lem_2820 (matrix_linear_eq_lem_10882 k K fg σ z D polynomial_rings_iff_lem_218 _).1 e0 mem
  replace rk := (rk.trans (polynomial_rings_exists_lem_180.2.2.2 _ (Nat.succ_pos _))).trans (abelian_heights_le_lem_14 (schemes_curves_lt_lem_130.le.trans ArtinGaloisNs2070)).2
  have mu := matrix_linear_le_lem_6 (UniformBounds.MatrixLinearNs1374.artin_galois_exists_lem_16.1 polynomial_rings_exists_lem_180.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D polynomial_rings_iff_lem_218 (schemes_curves_lt_lem_130.le.trans ArtinGaloisNs2070) (Fin M) x l u b J polynomial_rings_exists_lem_180
  simp only [coreArithmeticDef_2134, div_one] at h
  obtain ⟨U, hU⟩ := finrank_ne_lem rk
  choose p p0 pd coreArithmeticDef_584 using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right ArtinGaloisNs2070) _ (Nat.le_add_left _ _) k K fg σ _ D' h_step_hyp_38630 x (range_comp_subset_range J x) top fun θ q =>
    (mvpoly_poly_tot_deg_exists_lem_42 rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := finrank_ne_lem (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ polynomial_rings_exists_lem_180.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => computable_mem_lem (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => matrix_linear_prop_of_val_lem_24 (val_exists_lem_172 k K fg σ _ D' h_step_hyp_38630 O o).1 (range_comp_subset_range J x) schemes_curves_lt_lem_130 (coreArithmeticDef_584 i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end UniformPoints2.MatrixLinearNs1022
