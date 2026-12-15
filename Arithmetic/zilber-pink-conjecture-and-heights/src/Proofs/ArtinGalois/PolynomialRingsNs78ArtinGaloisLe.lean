import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 Matrix
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {R R' a b i j : ℕ}
theorem artin_galois_le_lem_1066 (g : PolynomialRingsNs712 F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]; exact (g.le _).trans (g.mono h)
theorem st' (g : PolynomialRingsNs712 F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((core_arithmetic_le_lem_5182 (by omega)).trans ((artin_galois_le_lem_1066 g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem artin_galois_le_lem_3056 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 a z) (l : a ≤ b) : PolynomialRingsNs410 b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D a) (l : a ≤ b) : ArtinGaloisNs818 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => artin_galois_le_lem_3056 (h.2.2 j) l⟩
theorem artin_galois_le_lem_1416 (h : ArtinGaloisNs818 D R) : ArtinGaloisNs2270.MatrixLinearNs466 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem artin_galois_eq_lem_2610 (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) {y} (sd : ArtinGaloisNs818 D R) (cm : PolynomialRingsNs1402.CoreArithmeticNs782 D R y) : PolynomialRingsNs1402.PolynomialRingsNs402 (A 5 (F R)) ((S.C D).θ 3 y) := by
  have abs_lt_lem_418 : ContainsSpecialLinear (F R) := sd.1.trans ((IsIdealAbsExistsPred le_rfl).trans (g.le R))
  have lv : ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have matrix_linear_le_lem_238 := (nm.nm D 3 R sd lv).r
  have h := nm.matrixLinearDef_1292 D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [submoduleMatrixMatrixDef_2], cm.1.2⟩, fun x _ => by
        simpa [submoduleMatrixMatrixDef_2] using cm.1.1⟩
  have c0 : diff_deriv_eq_lem ℂ Unit = 0 := Fintype.card_empty
  have c1 : diff_deriv_eq_lem ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (ArtinGaloisNs2270.ad (j := 0) abs_lt_lem_418 matrix_linear_le_lem_238 matrix_linear_le_lem_238)
  have c2 : diff_deriv_eq_lem ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (ArtinGaloisNs2270.ad (j := 0) abs_lt_lem_418 matrix_linear_le_lem_238 matrix_linear_le_lem_238)
  have d := (K.CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) abs_lt_lem_418) c2 c1).2.2.2.2.2.2 artinGaloisDef_1422 _ _ (K.CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) abs_lt_lem_418) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨IsIdealAbsExistsPred p.1, fun m => core_arithmetic_eq_lem_17296 (p.2 m) (IsIdealAbsExistsPred le_rfl)⟩ ⟨IsIdealAbsExistsPred q.1, fun m => core_arithmetic_eq_lem_17296 (q.2 m) (IsIdealAbsExistsPred le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, IsMvpolyPolyCoeffNeZeroPred⟩ := (K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) abs_lt_lem_418)) (c0.trans_le (Nat.zero_le _)) (IsIdealAbsExistsPred c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 2) (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) abs_lt_lem_418))) (c0.trans_le (Nat.zero_le _)) (IsIdealAbsExistsPred (IsIdealAbsExistsPred c1)) () b (fun j => j.elim) IsMvpolyPolyCoeffNeZeroPred
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [submoduleMatrixMatrixDef_2, core_arithmetic_le_lem_2860, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem artin_galois_eq_lem_2218 (abs_lt_lem_418 : ContainsSpecialLinear b) {z : ℂ} (h : PolynomialRingsNs410 b z) : W.CombinatoricsGraphNs186 (A 2 b : ℕ) (b.factorial * z) := ⟨(K.CoreArithmeticNs186.norm_le_lem_130 b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.CoreArithmeticNs186.norm_le_lem_130 b _ ((K.CoreArithmeticNs186.norm_le_lem_130 b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast core_arithmetic_le_lem_90 abs_lt_lem_418 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) abs_lt_lem_418 le_rfl) (ArtinGaloisNs2270.ad (j := 0) (b := 1) abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))⟩
theorem artin_galois_prop_lem_1896 (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (sp : PolynomialRingsNs1402.CoreArithmeticNs1074 F) {y} (sd : ArtinGaloisNs818 D R) (h : W.IsMultiplicativeSpectrumPoint D R y) :
    W.CoreArithmeticNs86 (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.core_arithmetic_le_lem_8 g R
  obtain ⟨-, s, s0, p⟩ := artin_galois_eq_lem_2610 g nm (matrix_linear_le_lem_2262 sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, abelianHeightsDef_526, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 abelianHeightsDef_526), fun i => ?_⟩
  have := artin_galois_eq_lem_2218 (matrix_linear_mem_of_mvpoly_poly_lem_134 ((sd.1.trans l).trans (J.core_arithmetic_le_lem_8 g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, core_arithmetic_le_lem_2860] at this
theorem combinatorics_graph_eq_lem_4874 (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (cm : PolynomialRingsNs736.CombinatoricsGraphNs366 F) : MatrixLinearNs2236.finrankDef_22 S (IsCombinatoricsGraphLePred60 F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.core_arithmetic_le_lem_8 g R
  have l' := J.core_arithmetic_le_lem_8 g (F R)
  have abs_lt_lem_418 : ContainsSpecialLinear (A 5 (F (F R))) := matrix_linear_mem_of_mvpoly_poly_lem_134 ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := artin_galois_eq_lem_2610 g nm (matrix_linear_le_lem_2262 sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), PolynomialRingsNs410 (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨artin_galois_le_lem_3056 (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (IsIdealAbsExistsPred l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.CoreArithmeticNs186.polynomialRingsDef_528 _ _ abs_lt_lem_418 a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq core_arithmetic_le_lem_2860)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (artin_galois_eq_lem_2218 abs_lt_lem_418 (p i)).1, fun σ => ((artin_galois_eq_lem_2218 abs_lt_lem_418 (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 core_arithmetic_le_lem_2860.le).trans lb)))⟩
end PureShimuraBounds.PolynomialRingsNs78
