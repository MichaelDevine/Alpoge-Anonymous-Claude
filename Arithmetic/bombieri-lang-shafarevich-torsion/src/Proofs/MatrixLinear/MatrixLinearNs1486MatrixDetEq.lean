import Proofs.ComplexAnalytic.ProjectiveVarietiesDefsConvexMeasureNs106

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.MatrixLinearNs1486
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem matrix_det_eq_lem (G : Fin (s + 1) → CombinatoricsGraphNs8 N A) (j : Fin (s + 1)) (u : CombinatoricsGraphNs8 N A) : idealMatrixDetDef (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (PolynomialRingsNs1434 s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem matrix_linear_eq_of_submodule_lem_124 (G : Fin (s + 1) → CombinatoricsGraphNs8 N A) (j : Fin (s + 1)) (u : CombinatoricsGraphNs8 N A) {v : CombinatoricsGraphNs8 N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, idealMatrixDetDef (Function.update G j (u + v)) = idealMatrixDetDef (Function.update G j u) + C c * idealMatrixDetDef G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [matrix_det_eq_lem, matrix_det_eq_lem, idealMatrixDetDef, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : PolynomialRingsNs1434 s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem matrix_linear_eq_of_matrix_lem_206 (Y : Matrix (Fin N) (Fin N) A) {f : CombinatoricsGraphNs8 N A} (h : f.IsHomogeneous d) (p : 0 < d) : (arithmeticAction Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem matrix_eq_zero_lem_80 (Y : Matrix (Fin N) (Fin N) A) (f g : CombinatoricsGraphNs8 N A) : arithmeticAction Y (f + g) = arithmeticAction Y f + arithmeticAction Y g := by
  simp only [arithmeticAction, map_add, mul_add, Finset.sum_add_distrib]
theorem convex_measure_eq_lem_5700 (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : CombinatoricsGraphNs8 N A) : arithmeticAction Y (a • f) = a • arithmeticAction Y f := by
  simp only [arithmeticAction, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem matrix_eq_lem_1826 (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : PolynomialRingsNs1434 s N A) : derivSumMatrixDef (Y + a • Z) F = derivSumMatrixDef Y F + C a * derivSumMatrixDef Z F := by
  simp only [derivSumMatrixDef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem matrix_linear_prop_of_matrix_lem (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (st : IsIdealIffPred12) (ms : IsCoeffEqPred10) (tb : IsSubmoduleCoeffExistsPred) (pb : IsSubmoduleMatrixDetExistsPred6) (tensorLiouvilleDef_126 : IsTensorLiouvilleExistsPred8) : Tangent2 := by
  intro s N n d a b k E _ _ _ _ F D polynomial_rings_eq_lem_2166 ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, IsArtinGaloisLtPred82, hG⟩ := tensorLiouvilleDef_126 s N n d a b E F polynomial_rings_eq_lem_2166
  have supp_coeff_eq_lem_16 : ∀ (f : CombinatoricsGraphNs8 N E) α, (coeff_abs_eq_lem_2 D f).coeff α = D (f.coeff α) := fun f => ((artin_galois_le_lem_2234 N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).1
  have h_step_hyp_3672 : ∀ β, mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 D F) β = coeff_abs_eq_lem_2 D (mvpoly_poly_log_height_le_lem_8 d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, supp_coeff_eq_lem_16, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ polyIdealPrimeDef d F := fun i => by
    obtain ⟨f, p, q⟩ := polynomial_rings_eq_lem_2166.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, polyIdealPrimeDef] using q⟩
  choose Y hY using this
  have m1 : ∀ β, coeff_abs_eq_lem_2 D (mvpoly_poly_log_height_le_lem_8 d F β) - arithmeticAction (.of Y) (mvpoly_poly_log_height_le_lem_8 d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((artin_galois_le_lem_2234 N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (matrix_linear_eq_of_matrix_lem_206 _ (hT β) polynomial_rings_eq_lem_2166.pos)⟩
    rw [polyIdealPrimeDef, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (mvpoly_poly_log_height_le_lem_8 d F β) * g i l - X l ^ e * mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 D F) β ∈ polyIdealPrimeDef d F := h3 β l
    show _ ∈ polyIdealPrimeDef d F
    convert (polyIdealPrimeDef d F).sub_mem ((polyIdealPrimeDef d F).sum_mem fun i (_ : i ∈ Finset.univ) => (polyIdealPrimeDef d F).mul_mem_left (pderiv i (mvpoly_poly_log_height_le_lem_8 d F β)) (hY i l)) p using 1
    rw [h_step_hyp_3672]
    simp only [mul_sub, Finset.sum_sub_distrib, arithmeticAction, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -, -, -, core_arithmetic_le_lem_5828, h_eq_hyp_2622⟩ := pb s N d E G hh
  rw [← IsArtinGaloisLtPred82] at core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_le_lem_5828 h_eq_hyp_2622
  have log_sum_prod_exists_lem : ∀ f ∈ Submodule.span E (Set.range (mvpoly_poly_log_height_le_lem_8 d F)), f ∈ Submodule.span E (Set.range G) ∧ coeff_abs_eq_lem_2 D f - arithmeticAction (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨core_arithmetic_ne_zero_lem_70 β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [coeff_abs_eq_lem_2, arithmeticAction]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : coeff_abs_eq_lem_2 D (x + y) = coeff_abs_eq_lem_2 D x + coeff_abs_eq_lem_2 D y := MvPolynomial.ext _ _ fun α => by simp [supp_coeff_eq_lem_16]
      rw [this, matrix_eq_zero_lem_80, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : coeff_abs_eq_lem_2 D (c • x) = c • coeff_abs_eq_lem_2 D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [supp_coeff_eq_lem_16, mul_comm]
      rw [this, convex_measure_eq_lem_5700, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 polynomial_rings_eq_lem_2166.ne
  choose c hc using fun j => matrix_linear_eq_of_submodule_lem_124 G j (arithmeticAction (.of Y) (G j)) (log_sum_prod_exists_lem _ ((Submodule.smul_mem_iff _ hα).1 (matrix_linear_le_lem_512 α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [matrix_eq_lem_1826, ((ms s N E F).2.2.2.1 d polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos polynomial_rings_eq_lem_2166.pos).ne'), core_arithmetic_le_lem_5828, h_eq_hyp_2622, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsArtinGaloisLtPred82, ← hc, add_sub_cancel]
end ProjectiveVarieties.MatrixLinearNs1486
