import Proofs.ArtinGalois.RArtinGaloisEq
import Proofs.LinearRecurrence.CoreArithmeticNs3436LinearRecurrenceCard
import Proofs.ArtinGalois.SchemesCurvesNs116ArtinGaloisEq
import Proofs.CombinatoricsGraph.AbCombinatoricsGraph508

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs328
open PureShimura ArtinGaloisNs2270 MatrixLinearNs1270 BinaryPolynomial
open MatrixLinearNs2372 (artinGaloisDef_1040)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem CoreArithmeticNs3504.up (h : CoreArithmeticNs3504 j R P) (e : j ≤ k := by decide) : MatrixLinearNs996 (A k R) P := h.imp fun _ h => ⟨ArtinGaloisNs2270.up h.1 e, h.2⟩
theorem MatrixLinearNs996.le (h : MatrixLinearNs996 R P) (e : R ≤ R') : MatrixLinearNs996 R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem card_abs_le_lem_6 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]
    exact (g.le _).trans (g.mono i)
theorem abs_exists_lem_170 (g : ℕ) : Fintype.card (artinGaloisDef_1040 g) = g + g := by simp
theorem core_arithmetic_prop_of_det_lem {S : WittSubspaceNs1120} (f : CoreArithmeticNs1898 S) (sg : IsMvpolyPolyDerivExistsPred10) (B : ContainsSpecialLinear R) {D : PolynomialRingsNs280} {g : ℕ} (n : D.n ≤ R) (d : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : CoreArithmeticNs3504 60 R (artinGaloisDef_526 S D g) := by
  obtain ⟨a2, l1, sqrtNormIntegralDef, -, -, -, -, -, -, witt_subspace_eq_lem_2272, -, -, a3, cont_sum_eq_lem_2, c2, f1⟩ := f.complex_analytic_eq_lem_432
  obtain ⟨core_arithmetic_le_lem_6338, val_fld_3346, polynomial_rings_eq_lem_3886, -, core_arithmetic_eq_lem_19620, matrix_linear_lt_lem_352, complex_analytic_eq_lem_432, -⟩ := f.xs
  have abelianHeightsDef_526 := PolynomialRingsNs2342.matrix_linear_mem_lem_1112 l1
  have r1 := PolynomialRingsNs2342.matrix_linear_eq_lem_9070 l1 core_arithmetic_le_lem_6338
  have i : Fintype.card (artinGaloisDef_1040 g) ≤ A 1 R := (abs_exists_lem_170 g).trans_le (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred h) (ArtinGaloisNs2270.IsIdealAbsExistsPred h))
  have G : 4 * Fintype.card (artinGaloisDef_1040 g) ≤ A 2 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) i
  have z := sg _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) G
  rw [core_arithmetic_le_lem_2860] at z
  have B' := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 9 + 2) B
  have := linear_recurrence_prop_of_card_lem (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 20) B') l1 complex_analytic_eq_lem_432 r1 (PolynomialRingsNs2342.core_arithmetic_eq_lem_23900 (PolynomialRingsNs2342.combinatoricsGraphDef_160 l1)) rfl (ArtinGaloisNs2270.IsIdealAbsExistsPred (ArtinGaloisNs2270.up G))
    (CoreArithmeticNs3436.linear_recurrence_prop_of_card_lem_8 B' l1 val_fld_3346 abelianHeightsDef_526 r1 D (ArtinGaloisNs2270.up i)).up (MatrixLinearNs628.matrix_linear_eq_lem_12738 B' a2 l1 core_arithmetic_le_lem_6338 val_fld_3346 abelianHeightsDef_526 r1 D z.io (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.IsIdealAbsExistsPred d))
    (matrix_linear_eq_lem_3454 B' l1 abelianHeightsDef_526 r1 (PolynomialRingsNs2342.combinatoricsGraphDef_160 l1) D z.io).up (LinearRecurrenceNs66.complex_analytic_eq_lem_424 B' r1 (SchemesCurvesNs650.polynomial_rings_eq_zero_of_inj_lem_4 PolynomialRingsNs526.CoreArithmeticNs518.matrix_linear_exists_lem_22) artin_galois_eq_lem_302 D z.io).up
    (ArtinGaloisNs1112.artin_galois_prop_lem_1244 B' a3 matrix_linear_lt_lem_352 polynomial_rings_eq_lem_3886 core_arithmetic_eq_lem_19620 r1 S D z).up (artin_galois_eq_lem_6800 B' l1 sqrtNormIntegralDef witt_subspace_eq_lem_2272 z) (artin_galois_eq_lem_3834 B' l1 sqrtNormIntegralDef cont_sum_eq_lem_2 c2 f1 z).up
  exact this.imp fun _ h => ⟨ArtinGaloisNs2270.up (h.1.trans_eq (core_arithmetic_le_lem_2860.trans core_arithmetic_le_lem_2860)), h.2⟩
theorem artin_galois_le_of_submodule_sum_lem {S : WittSubspaceNs1120} (f : CoreArithmeticNs1898 S) (sg : IsMvpolyPolyDerivExistsPred10) (B : ContainsSpecialLinear R) {g : ℕ} (h : g ≤ R) : CoreArithmeticNs3504 45 R (artinGaloisDef_1496 g) := by
  obtain ⟨-, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338, val_fld_3436, val_fld_3346, val_fld_5530, complex_analytic_eq_lem_634, -, -, a1, -, cont_sum_eq_lem_2, c2, f1⟩ := f.complex_analytic_eq_lem_432
  have G : CoreArithmeticNs4008 g ≤ A 3 R := by
    rw [CoreArithmeticNs4008, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, abs_exists_lem_170]
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred h) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred h) (ArtinGaloisNs2270.IsIdealAbsExistsPred h)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by simp)))
  exact (artin_galois_prop_lem_1492 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)) l1 sqrtNormIntegralDef core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 val_fld_5530 complex_analytic_eq_lem_634 a1 cont_sum_eq_lem_2 c2 f1 (sg _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (ArtinGaloisNs2270.IsIdealAbsExistsPred h)) (sg _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) G)).imp
    fun _ h => ⟨ArtinGaloisNs2270.up (h.1.trans_eq (core_arithmetic_le_lem_2860.trans core_arithmetic_le_lem_2860)), h.2⟩

theorem core_arithmetic_prop_lem_3472 (kf : K.IsPolyDiscrFinrankExistsPred2) (matrixDef_726 : IsCoreArithmeticEqPred1666) (sg : IsMvpolyPolyDerivExistsPred10) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (f : CoreArithmeticNs1898 S) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (lc : CoreArithmeticNs2858.TensorLiouvilleNs18 F) :
    IsCoreArithmeticExistsPred346 S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, sqrtNormIntegralDef, -, -, -, -, -, -, -, base, a1, -, cont_sum_eq_lem_2, c2, f1⟩ := f.complex_analytic_eq_lem_432
  obtain ⟨core_arithmetic_le_lem_6338, val_fld_3346, -, t1, core_arithmetic_eq_lem_19620, -, -, matrix_linear_prop_lem_1268, gen⟩ := f.xs
  obtain ⟨val_iff_lem_160, ne, mvpoly_poly_eq_lem_1152, mvpoly_poly_deriv_eq_lem_24, h_step_hyp_24102, core_arithmetic_le_lem_4662, log, h_step_hyp_59162, ideal_mem_of_mvpoly_poly_lem_26, mk, x⟩ := f.e
  have n := i.sz.1
  have d := det_le_lem_16 B i.sz
  obtain ⟨convexMeasureDef_830, t, tor⟩ := SchemesCurvesNs116.finrank_exists_of_galois_lem_2 B val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x kf matrixDef_726 a2 log h_step_hyp_59162 ideal_mem_of_mvpoly_poly_lem_26 mk artin_galois_eq_lem_3230 artin_galois_eq_lem_302 (CoreArithmeticNs90.core_arithmetic_prop_lem_8 a2) matrix_linear_prop_lem_1268 gen i e
  obtain ⟨IsSumEqPred54, e₀, sum_eq_lem_1098⟩ := e.1
  obtain ⟨c₀, c₁, mvpoly_poly_ideal_mem_lem_34⟩ : CoreArithmeticNs3504 5 R (artinGaloisDef_1126 D) := ⟨_, ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))),
    fun y m => let ⟨_, h⟩ := CoreArithmeticNs90.core_arithmetic_prop_lem_8 a2 D; ⟨(h y m).1, (h y m).2.1, CoreArithmeticNs90.artin_galois_eq_lem_10332 a2 D y m, (h y m).2.2.2⟩⟩
  have re := (artin_galois_prop_lem_2294 W.convexMeasureDef_324 a2 core_arithmetic_le_lem_6338 val_fld_3346 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
  have B₁ := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 60) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => ArtinGaloisNs2270.IsIdealAbsExistsPred (ArtinGaloisNs2270.IsIdealAbsExistsPred h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (ArtinGaloisNs2270.IsIdealAbsExistsPred h).trans (matrixLinearDef_1292.le _)
  have B₀ : ContainsSpecialLinear _ := v (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B₁)
  obtain ⟨coreArithmeticDef_2748, a₀, matrixLinearDef_184⟩ := Ab.combinatorics_graph_prop_lem_508 B₀ l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 core_arithmetic_le_lem_6338 val_fld_3346 t1 artin_galois_eq_lem_302 core_arithmetic_eq_lem_19620 gen mvpoly_poly_ideal_mem_lem_34 re sum_eq_lem_1098 tor (ArtinGaloisNs220.finrank_le_lem_350 artin_galois_eq_lem_302 gen tor)
    (fun g h => core_arithmetic_prop_of_det_lem f sg (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.up d) (h.trans r)) (fun g h => MatrixLinearNs996.le (artin_galois_le_of_submodule_sum_lem f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (artinGaloisDef_1040 g) c₀ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B₁) (u (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (ArtinGaloisNs2270.IsIdealAbsExistsPred (i.sz.2 a b c))) ((abs_exists_lem_170 g).trans_le (ArtinGaloisNs2270.ad B₁ (ArtinGaloisNs2270.IsIdealAbsExistsPred h) (ArtinGaloisNs2270.IsIdealAbsExistsPred h))) (u (ArtinGaloisNs2270.up c₁))
      ⟨_, D.mem⟩) (v (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (v (u (ArtinGaloisNs2270.IsIdealAbsExistsPred e₀))) (v (u t)) (v (u t)) (v (u (ArtinGaloisNs2270.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, artin_galois_prop_lem_2446 mvpoly_poly_ideal_mem_lem_34 sum_eq_lem_1098 (artin_galois_prop_lem_2390 artin_galois_eq_lem_302 mvpoly_poly_ideal_mem_lem_34 tor) matrixLinearDef_184⟩
  · have n := v (u (ArtinGaloisNs2270.IsIdealAbsExistsPred n))
    have c := v (u (ArtinGaloisNs2270.up c₁))
    exact ArtinGaloisNs2270.ad (j := 35) B₀ (ArtinGaloisNs2270.ad B₀ (ArtinGaloisNs2270.ad B₀ (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) (ArtinGaloisNs2270.tensorPower B₀ (ArtinGaloisNs2270.ad B₀ (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ (ArtinGaloisNs2270.tensorPower B₀ (ArtinGaloisNs2270.IsIdealAbsExistsPred c)
      (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred n))) (ArtinGaloisNs2270.IsIdealAbsExistsPred (v (u (ArtinGaloisNs2270.up d)))))) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
        (ArtinGaloisNs2270.IsIdealAbsExistsPred (v (u t))))) (ArtinGaloisNs2270.IsIdealAbsExistsPred (v (u (ArtinGaloisNs2270.IsIdealAbsExistsPred e₀))))) (ArtinGaloisNs2270.up a₀)
  · rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860]
    refine (card_abs_le_lem_6 matrixLinearDef_1292 4 _).trans ((matrixLinearDef_1292.mono.iterate 4 (matrixLinearDef_1292.mono ((core_arithmetic_le_lem_5182 (by decide)).trans (card_abs_le_lem_6 matrixLinearDef_1292 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end PureShimuraBounds.CoreArithmeticNs328
