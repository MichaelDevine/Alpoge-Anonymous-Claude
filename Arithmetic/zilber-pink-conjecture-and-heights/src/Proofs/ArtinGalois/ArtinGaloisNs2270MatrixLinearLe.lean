import Proofs.LinearRecurrence.BLinearRecurrenceExists
import Proofs.MatrixLinear.ArtinGaloisNs2456AbsSumMem
import Proofs.MatrixLinear.ArtinGaloisNs210MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2270
open PureShimura Matrix Module NumberField L ArtinGaloisNs896 PolynomialRingsNs606.R
open PolynomialRingsNs606 (MatrixLinearNs120)
open scoped IntermediateField
variable {D : PolynomialRingsNs280} {ε : CoreArithmeticNs1920 D.n ℂ} {R : ℕ} {z : ℂ}
theorem matrix_linear_le_lem_368 (a : IsPolynomialRingsEqPred490 D.n ℂ) : a ∈ core_arithmetic_le_lem ⊤ := convex_measure_iff_lem_52.2 fun _ => trivial
theorem artin_galois_eq_zero_lem_756 (D : PolynomialRingsNs280) : WittSubspaceNs628 D.L (core_arithmetic_le_lem ⊤) := ⟨fun _ _ _ _ => matrix_linear_le_lem_368 _, fun x h a _ => by
  rw [matrixLinearDef_2, matrix_linear_eq_lem_12614, (ext_iff_mulVec.2 fun b => by rw [matrix_eq_lem_1910, zero_mulVec]; exact neg_eq_zero.2 (h b (matrix_linear_le_lem_368 b)) : PureShimura.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (artin_galois_eq_of_separable_lem (WittSubspaceNs26.submodule_eq_zero_lem_40 (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => matrix_linear_le_lem_368 _, h.2.2⟩⟩
theorem artin_galois_eq_lem_7464 (h : MatrixLinearNs120 D ε) : MatrixLinearNs1762 D.L (core_arithmetic_le_lem ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ matrix_linear_le_of_matrix_lem_2 D.L a b = matrix_linear_le_of_matrix_lem_2 D.L a b := fun a b u => by rw [matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, submodule_iff_lem_108.1 (CoreArithmeticNs2568.CombinatoricsGraphNs184.core_arithmetic_iff_lem_292 h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => matrix_linear_le_lem_368 _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.submodule_iff_lem_76.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (matrix_linear_le_lem_368 a) _ v this, _, i a _ this⟩
theorem card_le_lem_650 {s : Finset (CoreArithmeticNs1920 D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ MatrixLinearNs120 D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (artin_galois_eq_zero_lem_756 D).matrix_linear_exists_lem_22
  (Finset.card_le_card fun ε m => (b ε).2 (artin_galois_eq_lem_7464 ((h ε).1 m))).trans a
theorem det_eq_lem_100 (h : MatrixLinearNs120 D ε) : CoreArithmeticNs2568.PolynomialRingsNs1866 (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ε := by
  simpa using CoreArithmeticNs2568.ArtinGaloisNs2456.matrix_linear_prop_of_matrix_det_lem_22 (q := 1) (q' := 1) (N := 1) (CoreArithmeticNs2568.ArtinGaloisNs2456.matrix_linear_eq_lem_1932 (CoreArithmeticNs2568.ArtinGaloisNs2456.abs_sum_mem_lem_6 (artin_galois_eq_lem_7464 h) (artin_galois_eq_zero_lem_756 D))) (artin_galois_eq_lem_7464 h) (artin_galois_eq_zero_lem_756 D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [matrix_linear_eq_lem_12614, mul_assoc (PureShimura.ad _ _ _), CoreArithmeticNs2568.CombinatoricsGraphNs184.core_arithmetic_eq_lem_7584 h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem det_lt_lem_6 (D : PolynomialRingsNs280) : 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem det_le_lem_42 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := matrix_linear_mem_lem_2370 D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem artin_galois_exists_lem_796 : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.CombinatoricsGraphNs186 c (m * z) := by
  obtain ⟨P, p0, -, pc, core_arithmetic_eq_zero_lem_70⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [core_arithmetic_eq_zero_lem_70, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z core_arithmetic_eq_zero_lem_70, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem log_le_of_finrank_lem_2 (h_step_hyp_24102 : IsDiscrFinrankEqPred) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ ArtinGaloisNs1938 r (ArtinGaloisNs896.IsPolynomialRingsEqPred380 ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := artin_galois_exists_lem_796 h
  obtain ⟨P, p0, pd, -, core_arithmetic_eq_zero_lem_70⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have matrixLinearDef_906 := (Polynomial.aeval_map_algebraMap ℚ z P).trans core_arithmetic_eq_zero_lem_70
  have a : IsAlgebraic ℚ z := ⟨_, q0, matrixLinearDef_906⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z matrixLinearDef_906) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.sum_exists_of_lin_indep_lem ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.linear_recurrence_le_lem_58 (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((h_step_hyp_24102 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.ArtinGaloisNs210.discr_finrank_le_of_submodule_abs_lem (E.ArtinGaloisNs210.submodule_mem_lem_2 (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end PureShimuraBounds.ArtinGaloisNs2270
