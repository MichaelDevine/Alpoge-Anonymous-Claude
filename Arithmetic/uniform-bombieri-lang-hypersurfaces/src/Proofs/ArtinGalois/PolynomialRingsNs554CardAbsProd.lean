import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.MatrixLinearNs2412MatrixLinear284
import Proofs.MatrixLinear.MatrixLinearNs534MatrixLinearEqPart4
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs554PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs554NormLe740
import Proofs.MatrixLinear.ArtinGaloisNs912LocMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs912ExistsDerivCoeff

set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs554
open IntermediateField Submodule Set Filter ArtinGaloisNs912
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 CoreArithmeticNs3170 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem card_abs_prod_le_lem [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : IsMvpolyPolyValNeZeroPred k O u i) :
    CoreArithmeticInjNs2 u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 (matrix_linear_mem_lem_1994 d) (convex_measure_mem_lem_12 d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := PolynomialRingsNs554.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact tensor_liouville_prop_lem_2 d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem artin_galois_eq_lem_8148 {W : CoreArithmeticNs2910 k} (R : PolynomialRingsNs6 W) (L : Type) [Field L] [Algebra k L] [PolynomialRingsNs1660 k L] : MatrixLinearLocNs2 CombinatoricsGraphNs812 fun p => matrixLinearDef_666 (W L p) :=
  ⟨fun _ => matrix_linear_eq_zero_lem_638, fun _ => matrix_linear_mem_lem_1402, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => matrix_linear_mem_lem_1624 h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => matrix_linear_mem_lem_1366 h.1 h.2⟩

theorem val_lt_of_mvpoly_poly_lem_10 [CharZero k] [Algebra.IsAlgebraic ℚ k] (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) {W : CoreArithmeticNs2910 k} (R : PolynomialRingsNs6 W) [g : PolynomialRingsNs1660 k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (mvpolyPolyAbsDef_50 : G.FG) (IsAbsSumIffPred2 : H.FG) (S : Type) [Field S] [Algebra k S] [PolynomialRingsNs1660 k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : IsMvpolyPolyValNeZeroPred k O u i) (un : MatrixLinearNs1134 O (u i)) (logHeightFinrankDef_2 : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (combinatoricsGraphDef_404 : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (coreArithmeticDef_2596 : ∀ g ∈ H ⊔ M, u i * g ∈ O) (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W u s G {r} (fun _ => H) M) :
    MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w s (span k (IsSubmoduleAbsExistsPred2 φ G)) {r} (fun _ => span k (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' H))) (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, convex_measure_mem_lem_12 d j.1⟩ := funext fun j => (hw j).2.symm
  have : PolynomialRingsNs1660 k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : PolynomialRingsNs1660 k (adjoin k (range u)) := MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534.abs_eq_lem_1122 u
  obtain ⟨⟨D, f, -⟩, -⟩ := matrixLinearDef_1116 k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : MatrixLinearNs718 (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, measurableDef_2⟩ := (polynomial_rings_eq_zero_of_inj_lem_4 k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, matrix_linear_le_lem_2088⟩ := val_exists_of_deriv_coeff_lem O θ χ measurableDef_2.1 measurableDef_2.2.1 measurableDef_2.2.2.1 measurableDef_2.2.2.2 top
  have mvpolyPolyDef_182 := coeff_nat_deg_le_lem_72 (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, measurableDef_2.1, measurableDef_2.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc mvpolyPolyAbsDef_50 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc IsAbsSumIffPred2 (u i) fun g m => coreArithmeticDef_2596 g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc combinatoricsGraphDef_404 (u i) fun g m => coreArithmeticDef_2596 g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have mvpolyPolySumDef_62 := ideal_exists_of_prime_lem φ hc (artin_galois_eq_lem_8148 R L) (artin_galois_eq_lem_8148 R S) (fun j => ⟨u j, convex_measure_mem_lem_12 d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := mvpoly_poly_prime_ne_zero_lem d.1.1 a.2
      exact ⟨P, Q, (card_abs_prod_le_lem d).2.2 Q (q _ O MvPolynomial.X_prime (card_abs_prod_le_lem d) o), e⟩)
    ((deriv_eq_lem_40 _ θ).symm.trans ((congrArg _ mvpolyPolyDef_182.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((deriv_prime_eq_zero_lem _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) mvpolyPolyDef_182.symm))).trans t2) matrix_linear_le_lem_2088
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, convex_measure_mem_lem_12 d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (logHeightFinrankDef_2.map_nonunit _ (Ne.isUnit n)))
  unfold IsSubmoduleAbsExistsPred2
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have h_eq_hyp_4270 := matrix_linear_eq_lem_7804 W R k L
  have polynomialRingsDef_1050 := matrix_linear_eq_lem_7804 W R k S
  filter_upwards [tac_step_4, mvpolyPolySumDef_62, h_eq_hyp_4270.1, (matrix_linear_eq_lem_7804 W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (matrix_linear_eq_lem_8648 W R L L).2 σ u D fr, h_eq_hyp_4270.2.2.1 _ (finite_range g₁), h_eq_hyp_4270.2.2.1 _ (finite_range g₂), h_eq_hyp_4270.2.2.1 _ (finite_range g₃),
    polynomialRingsDef_1050.2.2.1 _ (finite_range (φ ∘ a₁)), polynomialRingsDef_1050.2.2.1 _ (finite_range (φ ∘ a₂)), polynomialRingsDef_1050.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ CombinatoricsGraphNs812), R.mem L θ, eventually_all.2 fun l => (artin_galois_eq_lem_8148 R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (artin_galois_eq_lem_8148 R L).mul (u i) (g₃ l)] with p tac_step_4 mvpolyPolySumDef_62 ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li linear_recurrence_eq_lem_500 b₁ b₂ b₃ c₁ c₂ c₃ hp h_step_hyp_56342 m₂ m₃ h_step_hyp_44458 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := linear_recurrence_eq_lem_500
  obtain ⟨C, hC⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, matrixLinearDef_1292, cs, matrix_eq_lem_2602, mu, ge⟩ := mvpolyPolySumDef_62 (PolynomialRingsNs1156 (W k p)) hp (fun c => ⟨matrixLinearDef_666 _ c, matrix_linear_mem_lem_840 c, matrix_linear_mem_lem_840 c⟩) fr'.ind
    (algebraMap (PolynomialRingsNs1156 (W (adjoin k (range u)) p)) (PolynomialRingsNs1156 (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := val_iff_lem_400 c
      exact ⟨matrixLinearDef_666 _ (algebraMap k _ c), (matrix_linear_mem_lem_840 _).symm.trans (matrix_linear_mem_lem_840 c)⟩)
    (fun j => ⟨matrixLinearDef_666 _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (matrix_linear_mem_lem_840 _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, sum_mem_lem_1288 h_step_hyp_56342]) q) l, map_zero]
  have t : matrixLinearDef_666 (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have matrix_deriv_coeff_eq_lem := artin_galois_exists_of_prod_lem (U := fun j => (matrixLinearDef_666 (W L p) (u j), matrixLinearDef_666 (W S p) (φ ⟨u j, convex_measure_mem_lem_12 d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans matrix_linear_eq_zero_lem_638) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := matrix_linear_prop_of_mvpoly_poly_lem_14 (F := PolynomialRingsNs1156 (W k p)) matrixLinearDef_1292 cs t matrix_deriv_coeff_eq_lem (a := matrixLinearDef_666 (W L p) ∘ g₁) (b := matrixLinearDef_666 (W L p) ∘ g₂) (d := matrixLinearDef_666 (W L p) ∘ g₃) (d' := matrixLinearDef_666 (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := matrix_eq_lem_2602 (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := matrix_eq_lem_2602 (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := matrix_eq_lem_2602 (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (tac_step_4 C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := abs_iff_lem_128.1 la
  exact ⟨x, m, q⟩

theorem artin_galois_eq_lem_3630 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) : UniformBounds.CoreArithmeticNs1856 := by
  intro W R L σ _ _ _ _ _ u s r G H _ mvpolyPolyAbsDef_50 IsAbsSumIffPred2 S _ _ _ O i φ w M d un _ logHeightFinrankDef_2
  have : Algebra.IsAlgebraic ℚ DynamicalSetting.ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  exact val_lt_of_mvpoly_poly_lem_10 matrixLinearDef_1116 polynomial_rings_eq_zero_of_inj_lem_4 R u s r G H mvpolyPolyAbsDef_50 IsAbsSumIffPred2 S O i φ w M d un logHeightFinrankDef_2

end UniformBounds.PolynomialRingsNs554
