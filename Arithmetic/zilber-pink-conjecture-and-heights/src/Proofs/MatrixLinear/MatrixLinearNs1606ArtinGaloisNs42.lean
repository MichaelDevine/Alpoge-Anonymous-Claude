import Proofs.ArtinGalois.MatrixLinearNs1606ClosedEq28
import Proofs.MatrixLinear.PolynomialRingsNs1828FinrankLe62
import Proofs.MatrixLinear.ArtinGaloisNs2478MatrixSumEq
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450 PureShimura.MatrixLinearNs806.MatrixLinearNs160
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 CoreArithmeticNs40)
open MatrixLinearNs826.ArtinGaloisNs2478 (det_card_iff_lem)
variable {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {t : IsPolynomialRingsEqPred490 D.n ℚ} {γ : matrixLinearDef_768 D.n} {δ : CoreArithmeticNs1920 D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def ArtinGaloisNs42 (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem ArtinGaloisNs42.polynomial_rings_eq_lem_6 : ArtinGaloisNs42 fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem ArtinGaloisNs42.IsAbelianHeightsLePred24 (a : ℕ) : ArtinGaloisNs42 fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem ArtinGaloisNs42.add (a : ArtinGaloisNs42 f) (b : ArtinGaloisNs42 g) : ArtinGaloisNs42 fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem ArtinGaloisNs42.mul (a : ArtinGaloisNs42 f) (b : ArtinGaloisNs42 g) : ArtinGaloisNs42 fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem ArtinGaloisNs42.pow (a : ArtinGaloisNs42 f) (k : ℕ) : ArtinGaloisNs42 fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem ArtinGaloisNs42.le (a : ArtinGaloisNs42 f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := polynomialRingsDef_2 p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem finrank_submodule_le_lem_26 : D.finrankDef_12 U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem ideal_prop_lem_46 (h : D.Hom D δ) (d : CoreArithmeticNs3878 N δ) : D.MatrixLinearNs62 D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem artin_galois_eq_lem_1444 (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : CoreArithmeticNs3214 D x t) : coreArithmeticDef_224 δ x = x := by
  exact (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin .id)).2 (fun b m => (matrix_eq_lem_1592 δ b).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h b m)))
    (MatrixLinearNs826.ArtinGaloisNs2478.card_eq_lem_12.2 x k)
theorem matrix_exists_lem_20 (δ : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 δ = (submoduleMatrixMatrixDef_2 δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem val_exists_lem_92 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (h : D.MatrixLinearNs62 D δ) (d : CoreArithmeticNs3878 N δ) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) :
    ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1684.matrixMatrixDef_106 γ'.1 * δ = δ * PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2), ∃ T : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs774 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * artinGaloisDef_1108 ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : artinGaloisDef_1108 ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * artinGaloisDef_1108 ℚ γ * u' * artinGaloisDef_1108 ℚ γ⁻¹ * δ⁻¹ + δ * (matrix_linear_eq_lem_8980 (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨MatrixLinearNs826.K.artin_galois_eq_lem_3544 cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := det_card_iff_lem.1 h
  rw [show artinGaloisDef_1108 ℝ _ = submoduleMatrixMatrixDef_2 ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, matrix_eq_lem_2850, matrix_eq_lem_2850,
    ← inv_eq_right_inv (MatrixLinearNs826.K.matrix_det_eq_lem_346 h)]
  exact CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul r (det_card_iff_lem.1 ((lv D 1).2 γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g)))) ((cn D).2.1 _ r).1
theorem matrix_linear_prop_lem_248 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (o : D.ArtinGaloisNs1668 V y)
    (h : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (V.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) d) : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) V y d := by
  obtain ⟨-, a, b⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g) o
  have g' := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem g)
  rw [abelianHeightsDef_396, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((polynomialRingsDef_692 D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [CombinatoricsGraphNs1064.idealIdealDef, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn g' (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.core_arithmetic_eq_of_matrix_lem_476 M' ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, core_arithmetic_eq_lem_21510 a h.2⟩
theorem core_arithmetic_le_lem_2044 {M' d' : ℕ} (h : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M') V y d) (a : M ∣ M') (b : d ≤ d') : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) V y d' := by
  exact fun k => PolynomialRingsNs1828.matrix_linear_le_lem_828 (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem IsCoreArithmeticEqPred10 {S : WittSubspaceNs1120} (mvpolyPolyDef_720 : CoreArithmeticNs3740.IsLogCardExistsPred10 S) (c : CoreArithmeticNs3740.ArtinGaloisNs72 D) : ∃ w r z Δ, CoreArithmeticNs40 D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := mvpolyPolyDef_720 D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) 3 c.cut.matrix_linear_eq_lem_14106.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) matrix_eq_lem_870).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (o : D.ArtinGaloisNs1668 U y) (m : E.IsMatrixLinearExistsPred124 D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.cen U := by
  have core_arithmetic_eq_lem_3926 := (core_arithmetic_le_lem_6338 D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.cen U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (matrix_linear_iff_lem_1120.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, deriv_norm_integral_le_lem_2⟩ := (core_arithmetic_le_lem_6338 D (U ⊔ D.cen U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add (ad D.L ℚ a'), matrix_eq_lem_1910 a' b, matrix_linear_iff_lem_1120.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (core_arithmetic_eq_lem_3926.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [matrix_linear_eq_lem_13676, mulVec_add, matrix_linear_eq_lem_5590]
    exact Submodule.add_mem_sup (o.2.2 a p) (core_arithmetic_eq_lem_3926.2.2 a' q)⟩).1
  obtain ⟨v, coreArithmeticDef_584⟩ := submodule_exists_lem_24 deriv_norm_integral_le_lem_2
  have z := fun b p q => matrix_linear_le_lem_2470 coreArithmeticDef_584 (x := b) ⟨p, q⟩
  obtain ⟨MatrixLinearNs996, pj⟩ := matrix_linear_iff_lem_776.1 coreArithmeticDef_584
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.cen U) (st a h b k)
  rw [E.IsMatrixLinearExistsPred124] at m
  generalize U ⊔ D.cen U = W at *
  generalize MatrixLinearNs806.matrixMatrixDef_106 v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ core_arithmetic_eq_of_tendsto_lem D W, ad D.L ℚ a *ᵥ b ∈ core_arithmetic_eq_of_tendsto_lem D W := fun a h b k => submodule_iff_lem_112.2 fun w q =>
    (matrix_eq_lem_1636 a b w).trans (neg_eq_zero.2 (submodule_iff_lem_112.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : CoreArithmeticNs1920 D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : CoreArithmeticNs1920 D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (matrix_linear_iff_of_submodule_lem MatrixLinearNs996).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem absDef_2 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (o : D.ArtinGaloisNs1668 U x) {a : IsPolynomialRingsEqPred490 D.n ℤ} (p : MatrixLinearNs806.MatrixLinearNs946 D U a x) (coreArithmeticDef_1360 : D.ArtinGaloisNs1668 V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0) (h : V ≤ U ⊔ D.cen U) : D.submoduleAbsDef (D.cen U) x = D.submoduleAbsDef V x ∧ D.finrankDef_12 (D.cen U) x = D.finrankDef_12 V x := by
  have core_arithmetic_eq_lem_3926 := (core_arithmetic_le_lem_6338 D U x o).2.2.2.1
  have le : D.cen U ≤ V := fun b m => (z b).2 (matrix_linear_iff_lem_1120.1 m _ p.1)
  obtain ⟨s, t⟩ := (val_fld_3436 D _ x core_arithmetic_eq_lem_3926).2.1 V coreArithmeticDef_1360 fun w m => ⟨m.1, matrix_linear_iff_lem_238.2 le m.2⟩
  have k : D.finrankDef_12 V x ≤ D.finrankDef_12 (D.cen U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (matrix_linear_eq_lem_10982 o.1 m.2 ▸ matrix_linear_mem_of_submodule_lem_232 core_arithmetic_eq_lem_3926.2.2 _ (matrix_linear_mem_of_submodule_lem_232 (fun b q => ?_) w m.1))
    obtain ⟨u, witt_subspace_eq_lem_336, v, core_arithmetic_exists_lem_182, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [matrix_linear_eq_lem_13676, mulVec_add, p.2 u witt_subspace_eq_lem_336 (by
      rw [matrix_eq_lem_1910, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le core_arithmetic_exists_lem_182)).1 q), zero_add]
    exact core_arithmetic_eq_lem_3926.2.2 v core_arithmetic_exists_lem_182, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem matrix_linear_prop_lem_426 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (S : WittSubspaceNs1120) :
    IsPolynomialRingsEqPred176 S := by
  intro mvpolyPolyDef_720 suppCoeffSumDef_2 el fx submoduleDef_184 D cr
  obtain ⟨w, r, z, Δ, E⟩ := IsCoreArithmeticEqPred10 mvpolyPolyDef_720 cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C artin_galois_le_lem_820 using fun P => abs_exists_lem_68 (D := D) artin_galois_le_lem_820 P c0
  obtain ⟨c1, suppCoeffSumDef_2⟩ := suppCoeffSumDef_2 D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨matrix_linear_eq_lem_12938, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (matrix_linear_mem_lem_2370 D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, polynomial_rings_eq_lem_6492⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ ArtinGaloisNs42 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow⟩
  obtain ⟨e, he⟩ := ArtinGaloisNs42.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ matrix_linear_eq_lem_12938)
    (by repeat' first | exact polynomial_rings_eq_lem_6492 | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  refine ⟨e, fun y U B M o de artin_galois_iff_lem_86 M0 LinearRecurrenceNs110 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  refine matrix_linear_prop_lem_248 cn polynomialRingsDef_692 lv complex_analytic_eq_lem_634 hγ (core_arithmetic_le_lem_6338 D U y o).2.2.2.1 ?_
  replace o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  replace de := WittSubspaceNs26.matrix_linear_eq_lem_7278 g de
  replace artin_galois_iff_lem_86 : PureShimura.E.IsMatrixLinearExistsPred124 D (U.map (submoduleDef_162 γ).mulVecLin) := artin_galois_iff_lem_86.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : artinGaloisDef_1108 ℚ γ *ᵥ artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_762 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_762 g]
  generalize U.map (submoduleDef_162 γ).mulVecLin = U at o de artin_galois_iff_lem_86
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := gen core_arithmetic_le_lem_6338 o artin_galois_iff_lem_86
  obtain ⟨t, x, m, p, n, b⟩ := suppCoeffSumDef_2 U y _ _ G o (MatrixLinearNs1450.mono (artin_galois_le_lem_820 P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -, polynomial_rings_le_lem_1608⟩ := (el x m.1 t _ (mvpoly_poly_coeff_ne_zero_lem_2 p)).2 (IsMvpolyPolyCardExistsPred10 b fun i => IsMvpolyPolyCardExistsPred10 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := convexMeasureDef_106.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨polynomial_rings_not_lem_24, convexMeasureDef_106, artin_galois_eq_lem_1444 (fun b => (polynomial_rings_le_lem_1608 b).2) (mvpoly_poly_coeff_ne_zero_lem_2 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ polynomialRingsDef_842 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [polynomialRingsDef_842, sub_mulVec, sub_eq_zero]) (polynomial_rings_le_lem_1608 b)
  obtain ⟨l1, sqrtNormIntegralDef⟩ := absDef_2 core_arithmetic_le_lem_6338 val_fld_3436 ((val_fld_3436 D U y o).1 x m).1 p (abelian_heights_eq_lem_404 (d2 0).1) z fun b q => coreArithmeticDef_2204 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [abelianHeightsDef_396, ← l1, ← sqrtNormIntegralDef] at k
  rw [Fin.sum_univ_one] at d1
  refine core_arithmetic_le_lem_2044 (submoduleDef_184 D w r _ Δ M _ y x _ E M0 LinearRecurrenceNs110 (core_arithmetic_le_lem_6338 D U y o).2.2.2.1 ⟨m.1, matrix_linear_iff_lem_238.2 (matrix_linear_le_lem_430 le_rfl) m.2⟩
    (core_arithmetic_le_lem_2044 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
