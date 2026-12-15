import Proofs.PolynomialRings.QMvpolyPolyCard
import Proofs.PolynomialRings.MatrixLinearNs2372PolynomialRingsStruct348
import Proofs.ArtinGalois.CurveReductionValIff282

set_option autoImplicit false
namespace CoreArithmeticNs1418.Q
open MvPolynomial MatrixLinearNs2372 MatrixLinearNs2372.CurveReduction

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1040 (p1 : CurveReduction.PolynomialRingsNs244) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : MatrixLinearNs1270 P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ MatrixLinearNs1270 Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have polynomial_rings_le_lem_1128 : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have polynomial_rings_le_lem_1056 := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((MatrixLinearNs1270.C _).mul MatrixLinearNs1270.mvpoly_poly_eq_lem).mono (Nat.zero_le _) polynomial_rings_le_lem_1128) fun i => ((MatrixLinearNs1270.C _).mul (MatrixLinearNs1270.X i)).mono le_rfl polynomial_rings_le_lem_1128)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at polynomial_rings_le_lem_1056
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) polynomial_rings_le_lem_1056.symm))

theorem gen (val_fld_5530 : ArtinGaloisNs2432) (a2' : MatrixLinearNs2) (p2 : F.BinaryPolynomial) (mvpolyPolyDef_182 : ArtinGaloisStruct8) (al : IsMatrixLinearEqZeroPred42) (core_arithmetic_eq_lem_17954 : IsMatrixLinearEqPred1230) {g M : ℕ}
    {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (lv : ConvexMeasureCellNs8 g M 𝒯) (g1 : IsMatrixLinearExistsPred524 g M) {c₀ : MatrixLinearNs1568 g M}
    {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) : ∃ p ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p c₀ ≠ 0 ∧
      (∃ j : MatrixLinearNs1428.complexAnalyticDef_106 g → MatrixLinearNs1568 g M, AlgebraicIndependent ℚ (artin_galois_eq_lem_56 M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (MatrixLinearNs1568 g M) F.AlgebraicNumbers,
        aeval (artin_galois_eq_lem_56 M c₀ p) Q = 0 → ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → aeval (artin_galois_eq_lem_56 M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (core_arithmetic_eq_lem_17954 g M _ lv g1).sub _ (core_arithmetic_eq_lem_17954 g M _ lv g1).top
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := p2 _ _ _ _ _ (mvpolyPolyDef_182 g M _ lv)
  obtain ⟨p, hp, ge⟩ := linear_recurrence_eq_lem_486 _ F.AlgebraicNumbers s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.AlgebraicNumbers.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (linear_recurrence_eq_lem_500 s2 F.AlgebraicNumbers (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, ConvexMeasureNs1540 𝔰 p ∧ IsAbsExistsPred6 𝔰 = absDef_314 g ∧ finrankDef_12 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((val_fld_5530 g p).2.2.2 hp).2.2 | exact ((val_fld_5530 g p).2.2.2.2 hp).2.2
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (val_fld_5530 g p).2.1 𝔰 a1
  have polynomial_rings_eq_lem_3516 := ((al g M _ lv).1 𝔰 p mvpoly_poly_eq_lem_1986).2
  rw [← polynomial_rings_eq_lem_4406, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at polynomial_rings_eq_lem_3516
  obtain ⟨j, hj⟩ := (core_arithmetic_exists_lem_182 (Fintype.card (MatrixLinearNs1428.complexAnalyticDef_106 g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) polynomial_rings_eq_lem_3516.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.AlgebraicNumbers).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (witt_subspace_eq_lem_336.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem polynomial_rings_exists_lem_660 (val_fld_5530 : ArtinGaloisNs2432) (a2' : MatrixLinearNs2) (p2 : F.BinaryPolynomial) (mvpolyPolyDef_182 : ArtinGaloisStruct8) (al : IsMatrixLinearEqZeroPred42) (core_arithmetic_eq_lem_17954 : IsMatrixLinearEqPred1230) (p1 : CurveReduction.PolynomialRingsNs244) : artin_galois_eq_lem_1176 :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, polynomial_rings_le_lem_1128⟩ := gen val_fld_5530 a2' p2 mvpolyPolyDef_182 al core_arithmetic_eq_lem_17954 G.polynomial_rings_prop_lem_952 G.galois_mem_lem_4 h1 h2
  obtain ⟨h_step_hyp_7292, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.nat_deg_exists_lem_2; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.coreArithmeticDef_56 (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.core_arithmetic_eq_lem_126 (j := j) (R := b) h
  have n1 := matrix_linear_prop_of_surj_lem_4 G.matrix_linear_mem_of_mvpoly_poly_lem_134 (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have polynomial_rings_not_lem_24 := matrix_linear_prop_of_surj_lem_4 G.matrix_linear_mem_of_mvpoly_poly_lem_134 (((l 2 8 (by norm_num)).mul ((Le.coreArithmeticDef_56 G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have convexMeasureDef_106 := (matrix_linear_prop_of_surj_lem_4 G.matrix_linear_mem_of_mvpoly_poly_lem_134 ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have polynomial_rings_le_lem_1608 : E 5 (E 1 b) ≤ E 8 b := (abs_le_lem_1444 5 1 b).trans_le (core_arithmetic_le_lem_5820 (by norm_num) b)
  have polynomial_rings_le_lem_1756 := G.matrix_linear_mem_of_mvpoly_poly_lem_134.E 1
  have polynomial_rings_le_lem_1080 := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (MatrixLinearNs1568 g M)) _ (fun o => o.elim ζ (artin_galois_eq_lem_56 M c₀ p)) (some ∘ j) R polynomial_rings_le_lem_1756 (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((MatrixLinearNs1270.X _).pow _).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.witt_subspace_eq_lem_578 fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, matrix_linear_eq_lem_9940⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1040 p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast convexMeasureDef_106), (matrix_linear_eq_lem_9940 _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [artin_galois_eq_lem_56, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, complexAnalyticDef_58⟩ : ∃ z : F.AlgebraicNumbers, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : MatrixLinearNs1568 g M → ℂ) (P : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℤ), aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans complexAnalyticDef_58).symm fun i => (aeval_X (R := F.AlgebraicNumbers) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.AlgebraicNumbers) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono polynomial_rings_le_lem_1608 (pow_le_pow_right₀ one_le_two polynomial_rings_le_lem_1608), fun τ a b P h => (e _ P).trans (polynomial_rings_le_lem_1128 _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => polynomial_rings_eq_lem_4406 x fun P h' => c2 _ h P (mvpoly_poly_eq_lem_1986 p a1 a2 P h')⟩

end CoreArithmeticNs1418.Q
