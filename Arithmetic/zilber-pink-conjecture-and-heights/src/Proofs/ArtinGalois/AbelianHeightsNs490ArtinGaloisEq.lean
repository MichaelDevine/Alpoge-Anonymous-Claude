import Proofs.ArtinGalois.AbelianHeightsNs490MatrixLinearMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart3
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
theorem artin_galois_eq_lem_10420 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) : IsArtinGaloisEqPred264 := by
  intro S fib _ coeff_nat_deg_sum_iff_lem _ fb red core_arithmetic_eq_lem_1400 core_arithmetic_eq_lem_4600 artin_galois_eq_lem_2130 matrix_linear_eq_lem_6244 artin_galois_prop_lem_2230 hgt val_exists_lem_92 artin_galois_exists_lem_598 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564 g ζ z
  obtain ⟨c1, -, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, h5⟩ := core_arithmetic_eq_lem_1400 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_eq_lem_4600 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨c2, h2⟩ := hgt D g IsCoreArithmeticExistsPred526 (artin_galois_eq_lem_2130 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564)
  obtain ⟨matrix_linear_eq_lem_12938, m, h3⟩ := val_exists_lem_92 g.toPolynomialRingsNs1658
  have convexMeasureDef_662 := g.tac_step_26.2.2.2
  have := convexMeasureDef_662.fin.2.1
  choose n norm_iff_lem_82 c complexAnalyticDef_134 r mvpolyPolySuppDef_90 h0 using fun a : CoreArithmeticNs3762.MatrixDetStruct4 (S.C D) g.s g.K₁ g.N₀ => PureShimuraBounds.CoreArithmeticNs3352.matrixDef_140 (fib g.toPolynomialRingsNs1658 a z)
  choose combinatoricsGraphDef_634 h_le_hyp_8628 h4 using fun n => (artin_galois_exists_lem_598 n).ex
  obtain ⟨c₀, hc⟩ := PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_mem_lem_236 (S := (PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 ζ)))) convexMeasureDef_662.fin.1 (fun a => ((c a + c2 + 2) * (matrix_linear_eq_lem_12938 + 1) + 1) * combinatoricsGraphDef_634 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164).factorial + 0) + 1 + matrix_linear_eq_lem_12938 * c a) fun _ m => PureShimuraBounds.CoreArithmeticNs3352.artin_galois_eq_lem_8834 (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de mvpolyPolyDef_504 => ?_⟩
  obtain ⟨a, matrix_eq_lem_2602, x, F, o⟩ := convexMeasureDef_662.gen y i.1
  replace hc := hc ⟨a, matrix_eq_lem_2602, rfl⟩
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := h2 a matrix_eq_lem_2602 x y F k η U t B o i ho ge de mvpolyPolyDef_504
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Λ, -, q0, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_eq_lem_6244 D g.toPolynomialRingsNs1658 F y (mvpoly_poly_eq_lem_294.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, submoduleZmodDef_2⟩ := g.hH.1.core_arithmetic_le_lem_1712
  have γ := (submoduleZmodDef_2 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have val_fld_3528 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have matrix_linear_lt_lem_352 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast polynomial_rings_eq_lem_3516 : _ ≤ (c a : ℝ) * _).trans (artin_galois_le_lem_2028 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_eq_hyp_2988, h_le_hyp_13938, h_eq_hyp_6766, h_step_hyp_322, q', core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q witt_subspace_eq_lem_336 polynomial_rings_eq_lem_4406 (artin_galois_le_lem_3398 t1 matrix_linear_lt_lem_352 (by omega))
    (fun l i j => ArtinGaloisNs2100.le (l1 l i j) (artin_galois_le_lem_3398 t1 le_rfl (by omega))) (fun σ u z v => (sqrtNormIntegralDef _).1 (artin_galois_prop_lem_2230 D g IsCoreArithmeticExistsPred526 a matrix_eq_lem_2602 x y F U t σ o ge
      (mvpolyPolySuppDef_90 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (polynomial_rings_exists_lem_690 (some i)).1) z ((sqrtNormIntegralDef z).2 v))) core_arithmetic_exists_lem_182 fun z => by
      rw [← sqrtNormIntegralDef, ← matrix_linear_ne_zero_lem_334]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 witt_subspace_eq_lem_336).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (matrix_linear_eq_lem_12938 + (c a + 1)) := (by exact_mod_cast h_eq_hyp_6766 : _ ≤ (matrix_linear_eq_lem_12938 : ℝ) * _).trans (artin_galois_le_lem_2028 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ ArtinGaloisNs2100 (T ^ ((c a + c2 + 2) * (matrix_linear_eq_lem_12938 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_eq_hyp_2988 (polynomial_rings_exists_lem_690 i).1, ArtinGaloisNs2100.le (polynomial_rings_exists_lem_690 i).2 (artin_galois_le_lem_3398 t1 (artin_galois_le_lem_2028 t1 (by linarith) matrix_linear_le_lem_2088) (by nlinarith))⟩, fun i => ⟨(h_step_hyp_322 i).1, ArtinGaloisNs2100.le (h_step_hyp_322 i).2
      (artin_galois_le_lem_3398 t1 (matrix_linear_mem_lem_62 (by positivity) (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ matrix_linear_eq_lem_12938.le_succ))⟩⟩
  obtain ⟨r₀, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_le_hyp_13938 (artin_galois_le_lem_3398 t1 matrix_linear_lt_lem_352 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have linear_recurrence_eq_lem_96 := (c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164).factorial_pos
  refine ⟨r₀ * _, _, sum_exists_of_lin_indep_lem, mul_pos abelianHeightsDef_526 linear_recurrence_eq_lem_96, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (mvpoly_poly_eq_lem_1986.trans h_eq_hyp_2988)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_eq_hyp_6766).trans ((Nat.mul_le_mul_left _ polynomial_rings_eq_lem_3516).trans
      (mul_assoc matrix_linear_eq_lem_12938 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact artin_galois_le_lem_3398 t1 (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 (r1.trans (matrix_linear_mem_lem_62 (by positivity) (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (artin_galois_le_lem_3398 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (artin_galois_le_lem_2028 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl polynomial_rings_exists_of_coeff_lem_6 fx
  have l : c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 < p := not_le.1 fun u => polynomial_rings_exists_of_coeff_lem_6 ((combinatorics_graph_prop_lem_2.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := matrix_linear_le_lem_238 p e.v fun u => polynomial_rings_exists_of_coeff_lem_6 (u.mul_right _)
  have val_lt_lem_128 := core_arithmetic_eq_lem_23628 p e rfl (by omega) 1
  simp only [pow_one] at val_lt_lem_128
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have coreArithmeticDef_2492 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.matrixDetDef_36 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (artin_galois_prop_lem_266 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((val_lt_lem_128 P).2 P' u).1 P Q' v).1 matrix_eq_lem_1000, ((val_lt_lem_128 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) matrix_eq_lem_2602 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (mvpolyPolySuppDef_90 a (A.comap x) fun i => coreArithmeticDef_2492 (.inl (some i))) (artin_galois_eq_lem_2814 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => coreArithmeticDef_2492 (.inr i))) core_arithmetic_exists_lem_1208)
    polynomial_rings_eq_lem_2634).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 (matrix_linear_eq_lem_2878 core_arithmetic_exists_lem_1208)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((sqrtNormIntegralDef w).trans (core_arithmetic_eq_lem_8902 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 (matrix_linear_eq_lem_2878 core_arithmetic_exists_lem_1208)).1).eq_iff
end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
