module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleAbsExistsPart3
public import Proofs.MatrixLinear.PolynomialRingsNs260SumMemMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs260DerivEqMvpoly
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart6
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def polynomialRingsDef_704 (g M : ℕ) : Subalgebra ℂ (combinatoricsGraphDef_64 g) := Algebra.adjoin ℂ (IsAbsMemPred30 g M : Set (combinatoricsGraphDef_64 g))

structure PolynomialRingsNs1976 (g M : ℕ) where
  coeff : matrixDef_596 g → CoreArithmeticNs3768 g M → ℚ
  polynomial_rings_eq_lem_1436 : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • matrixSumMatrixDef_10 (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (matrixDef_596 g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    matrixSumMatrixDef_10 M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • matrixSumMatrixDef_10 (g := g) M b) (Q (m - i)) * matrixSumMatrixDef_10 M a ^ i = 0

def PolynomialRingsNs1976.sum_eq_lem_32 {M : ℕ} (N : PolynomialRingsNs1976 g M) (i : matrixDef_596 g) : combinatoricsGraphDef_64 g :=
  ∑ a, (N.coeff i a : ℂ) • matrixSumMatrixDef_10 M a

private theorem mvpoly_poly_prop_lem_4 {σ : Type*} (y : σ → combinatoricsGraphDef_64 g) (hy : ∀ i, WittSubspaceNs1122 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : WittSubspaceNs1122 k (MvPolynomial.aeval y P) := by
  classical
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i (e : ℕ), WittSubspaceNs1122 e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using matrix_linear_eq_lem_11614 (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (m : σ →₀ ℕ) (s : Finset σ), WittSubspaceNs1122 (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using matrix_linear_eq_lem_11614 (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (deriv_coeff_nat_deg_le_lem_6 a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (WittSubspaceNs1122 k) (fun _ _ ha hb => ha.add hb) (matrix_linear_eq_lem_8462 k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (matrix_linear_eq_lem_11614 (g := g) (P.coeff m)).mul (mvpoly_poly_tot_deg_le_lem_206 m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_340 (M : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ)
    (hP : MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, WittSubspaceNs1122 d (MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    mvpoly_poly_prop_lem_4 _ (matrix_linear_eq_lem_3666 M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact matrix_linear_eq_zero_of_sum_lem_20 hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem card_le_of_mvpoly_poly_lem_12 {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have zmodDef_48 : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_step_hyp_7018 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', zmodDef_48]
  have core_arithmetic_eq_lem_7230 : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h_step_hyp_7018 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem polynomial_rings_eq_lem_5212 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => matrixSumMatrixDef_10 (g := g) M (f s) := by
  obtain ⟨K, -, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := matrix_exp_norm_le_lem_8 g hL.core_arithmetic_lt_lem_192
  obtain ⟨C, hC, h_eq_hyp_8508⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 M hL.nat_deg_exists_lem_2 hL.core_arithmetic_eq_lem_1726
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.core_arithmetic_prop_lem_2412 le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_eq_hyp_8508 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) f ≠ 0 := by
    by_contra! H
    have h0 : matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := combinatorics_graph_eq_of_matrix_lem_146 hΓ.1 1
  have sumDef_264 : combinatoricsGraphDef_520 M f ≠ 0 := by
    intro h0
    have h := combinatorics_graph_eq_lem_4014 M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have h_step_hyp_5298 : MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply sumDef_264
    rw [combinatoricsGraphDef_520, cardDef_72, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (absDef_104 g : Set (matrixDef_596 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab
  exact ⟨f, MatrixLinearNs2920.matrix_linear_prop_lem_2394 hconv.isPreconnected h_step_hyp_5298⟩

theorem polynomial_rings_nonempty_lem_4 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    Nonempty (PolynomialRingsNs1976 g M) := by
  classical
  have matrix_linear_mem_lem_1702 := matrix_linear_prop_lem_2364 hL
  obtain ⟨f, hf⟩ := polynomial_rings_eq_lem_5212 hL
  obtain ⟨r, l, hind, hint⟩ :=
    mvpoly_poly_sum_exists_lem_36 (matrixSumMatrixDef_10 (g := g) M) (polynomial_rings_prop_of_mvpoly_poly_lem_340 M)
  have hle : r ≤ Fintype.card (matrixDef_596 g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • matrixSumMatrixDef_10 (g := g) M a ∈ IsAbsMemPred30 g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (matrix_linear_mem_lem_1004 M a) _
    let v : Fin r → IsAbsMemPred30 g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (IsAbsMemPred30 g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans matrix_linear_mem_lem_1702
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have IsSumExistsPred28 : Fintype.card (matrixDef_596 g) ≤ r := by
    refine card_le_of_mvpoly_poly_lem_12 (matrixSumMatrixDef_10 (g := g) M) (fun i => ∑ j, (l i j : ℂ) • matrixSumMatrixDef_10 (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (matrixDef_596 g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : matrixDef_596 g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem polynomial_rings_le_lem_940 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (PolynomialRingsNs1976 g M) := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => polynomial_rings_nonempty_lem_4 (h_step_hyp_8892 M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
