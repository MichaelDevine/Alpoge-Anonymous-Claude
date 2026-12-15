import Proofs.PolynomialRings.PolynomialRingsNs1032SumProdEq
import Proofs.ArtinGalois.CoreArithmeticNs24PolynomialRingsEq
set_option autoImplicit false

namespace UniformBounds.PolynomialRingsNs1032
open IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs3042 Submodule Filter UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_128)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_prop_of_mvpoly_poly_lem_80 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (red : PolynomialRingsNs6 W) {S σ : Type} [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation ArtinGaloisStruct462 S S}
    (f : ArtinGaloisNs1316 w Δ) {A : S} {n r : ℕ} {G H N : Submodule ArtinGaloisStruct462 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w n G {r} (fun _ => H) U)
    (z : IsDerivExistsPred14 Δ h ≠ 0) (n0 : 0 < n) (combinatoricsGraphDef_88 : r % n = 1 % n) {P : MvPolynomial σ ArtinGaloisStruct462} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * IsDerivExistsPred14 Δ h ∈ H) : A * IsDerivExistsPred14 Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → ArtinGaloisStruct462, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap ArtinGaloisStruct462 S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * IsDerivExistsPred14 Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap ArtinGaloisStruct462 S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := polynomial_rings_eq_lem_3886 (fg_top_iff.2 inferInstance)
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W red ArtinGaloisStruct462 S
  have e0 : ∃ᶠ p in CombinatoricsGraphNs812, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in CombinatoricsGraphNs812, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, ⟨matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩, val_fld_1812, val_fld_5106⟩ := (e0.and_eventually ((e1.and linear_recurrence_eq_lem_486).and (((linear_recurrence_eq_lem_500 {A * IsDerivExistsPred14 Δ h} (finite_singleton _)).and
    (linear_recurrence_eq_lem_320 _ N (fg_span_singleton (A * IsDerivExistsPred14 Δ h)) fN).1).and ((((MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (norm_ne_zero_of_deriv_inj_lem f).1, (norm_ne_zero_of_deriv_inj_lem f).2⟩).and tac_step_4).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (IsDerivExistsPred14 Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap ArtinGaloisStruct462 S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans combinatoricsGraphDef_88 p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := matrix_linear_ne_zero_lem_334
  obtain ⟨C, cc⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ σ _ D pp fr
  have J : ConvexMeasureNs1340 (matrixLinearDef_284 _) (IsDerivExistsPred14 Δ h) (matrix_linear_eq_lem_128 D (matrixLinearDef_666 (W S p) ∘ h)) := ConvexMeasureNs1340.det fun a b => (matrixDef_4 (d a _ (log_sum_prod_exists_lem b)).1).imp fun _ q => q.trans (d a _ (log_sum_prod_exists_lem b)).2.symm
  have T : ConvexMeasureNs1340 (matrixLinearDef_284 _) (∏ i, h i) (∏ i, (matrixLinearDef_666 (W S p) ∘ h) i) := ConvexMeasureNs1340.sum_prod_mem_of_mvpoly_poly_lem fun i => matrixDef_4 (log_sum_prod_exists_lem i)
  have I : ConvexMeasureNs1340 (matrixLinearDef_284 _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, matrixLinearDef_666 (W S p) (h i)⁻¹ ^ (γ i + 1)) := ConvexMeasureNs1340.sum_prod_mem_of_mvpoly_poly_lem fun i => (matrixDef_4 (val_fld_1812 i)).pow _
  have Y : ConvexMeasureNs1340 (matrixLinearDef_284 (W S p)) (∑ α ∈ P.support, algebraMap ArtinGaloisStruct462 S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ (matrixLinearDef_666 (W ArtinGaloisStruct462 p) (c α)) * ∏ i, (matrixLinearDef_666 (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := ConvexMeasureNs1340 (matrixLinearDef_284 (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => ConvexMeasureNs1340.add
      (ConvexMeasureNs1340.mul ((matrixDef_4 (val_fld_5106 _ α.2)).imp fun _ q => q.trans (o.mvpoly_poly_le_lem_86.2 _).symm) (ConvexMeasureNs1340.sum_prod_mem_of_mvpoly_poly_lem fun i => (matrixDef_4 (log_sum_prod_exists_lem i)).pow _))
  have ConvexMeasureNs1344 := J.mul (matrixDef_4 abelian_heights_eq_lem_2914)
  rw [mul_inv_cancel₀ z] at ConvexMeasureNs1344
  obtain ⟨C', c', e⟩ := MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_prop_of_matrix_det_lem_6 _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (ConvexMeasureNs1344.2.symm.trans (map_one _)))
  have mvpoly_poly_le_lem_86 : ∀ (X : Submodule ArtinGaloisStruct462 S) a b, a ∈ X → ConvexMeasureNs1340 (matrixLinearDef_284 _) a b → b ∈ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W S p) X := fun X a b m q => subset_span ⟨a, m, matrix_linear_eq_lem_20 q⟩
  have x := core_arithmetic_exists_lem_1208 C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (mvpoly_poly_le_lem_86 _ _ _ a (((matrixDef_4 m1).mul T).pow n)) j)
    (mvpoly_poly_le_lem_86 _ _ _ b ((((((matrixDef_4 m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => matrixLinearDef_666 (W S p) (h i)⁻¹) (fun i => by
      have := (matrixDef_4 (log_sum_prod_exists_lem i)).mul (matrixDef_4 (val_fld_1812 i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => matrixLinearDef_666 (W ArtinGaloisStruct462 p) (c α)) hγ ((congrArg _ c1).trans (matrix_linear_eq_lem_20 ConvexMeasureNs1340.mvpoly_poly_eq_lem))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : PolynomialRingsNs1156 (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← matrix_linear_eq_lem_20 ((matrixDef_4 m1).mul J)] at x
  exact core_arithmetic_exists_lem_182.2.2 (witt_subspace_eq_lem_336.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem matrix_linear_eq_lem_696 {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : MatrixLinearNs240 p u C) : MatrixLinearNs240 p (u ∘ ε) C := ⟨fun g => sum_prod_eq_lem_94 ε (c.gen g), c.lin, mvpoly_poly_eq_lem_74 ε c.mon⟩
theorem matrix_linear_prop_of_submodule_lem_62 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} {S σ σ' : Type} [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule ArtinGaloisStruct462 S} {I : Finset ℕ} {H : ℕ → Submodule ArtinGaloisStruct462 S} {U : Set S} (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W (w ∘ ε) n G I H U) : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w n G I H U := by
  refine Eventually.mono tac_step_4 ?_
  intro p h _ C c
  exact h C (matrix_linear_eq_lem_696 (u := matrixLinearDef_666 (W S p) ∘ w) ε c)

theorem matrix_linear_eq_lem_3222 (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) : IsSurjNePred := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ mvpoly_poly_ideal_mem_lem_34 lo cs f val_iff_lem_160 un hw f' v P A n r g η z n0 combinatoricsGraphDef_88 γ hγ hg hη
  obtain ⟨W, red⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  have := polynomial_rings_eq_lem_3886 f.fg
  have := polynomial_rings_eq_lem_3886 f'.fg
  obtain ⟨M, combinatoricsGraphDef_404, tac_step_4, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, artinGaloisDef_1218, -⟩ := val_abs_ne_zero_lem_4 ArtinGaloisStruct462 L f.fg σ O u i val_iff_lem_160
  have schemesCurvesDef_228 : ∀ a b, a * b ∈ O → ∀ b' ∈ span ArtinGaloisStruct462 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_mem_hyp_4180 : ∀ m ∈ M, u i * m ∈ O := fun m q => artin_galois_exists_lem_16 val_exists_lem_172 f d val_iff_lem_160 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', artin_galois_le_of_submodule_sum_lem ⟨u, artinGaloisDef_1218, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := IsAbsExistsPred156 cs combinatoricsGraphDef_404 h_mem_hyp_4180
  have matrix_linear_prop_of_submodule_val_lem := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M val_iff_lem_160 un mvpoly_poly_ideal_mem_lem_34 lo cs hw combinatoricsGraphDef_404
      (fun b q => one_mul b ▸ schemesCurvesDef_228 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (schemesCurvesDef_228 _ _ hη.1 a p) (h_mem_hyp_4180 a' p')) tac_step_4
  obtain ⟨m, q, e⟩ := (hN _).1 (matrix_linear_prop_of_mvpoly_poly_lem_80 (A := A) (h := v) (U := IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M)) (G := span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ (span ArtinGaloisStruct462 {g} : Submodule ArtinGaloisStruct462 L)))
    (H := span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' (span ArtinGaloisStruct462 {η} : Submodule ArtinGaloisStruct462 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_mem_hyp_4180 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (matrix_linear_prop_of_submodule_lem_62 ε matrix_linear_prop_of_submodule_val_lem) z n0 combinatoricsGraphDef_88 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U matrix_linear_eq_lem_1834 a β h_ne_zero_hyp_1158 x y => l U matrix_linear_eq_lem_1834 a β h_ne_zero_hyp_1158 (.inr ⟨artin_galois_le_of_submodule_sum_lem x matrix_linear_eq_lem_1834.2, artin_galois_le_of_submodule_sum_lem y matrix_linear_eq_lem_1834.2⟩) m q⟩

theorem IsSuppAbsLePred (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (rel : UniformBounds.MvpolyPolyStruct108) (log : UniformBounds.IsPolynomialRingsEqPred1598) (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) : UniformBounds.IsSubmoduleAbsExistsPred60 :=
  polynomial_rings_eq_lem_5722 matrixLinearDef_1116 val_exists_lem_172 rel log (matrix_linear_eq_lem_3222 val_abs_ne_zero_lem_4 val_exists_lem_172 lim hres)
end UniformBounds.PolynomialRingsNs1032
