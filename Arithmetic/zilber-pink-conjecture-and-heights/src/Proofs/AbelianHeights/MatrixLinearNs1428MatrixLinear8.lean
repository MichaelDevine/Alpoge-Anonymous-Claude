import Proofs.ArtinGalois.ArtinGaloisNs1916FinrankExistsPred200Part2
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixExistsPred76
import Proofs.AbelianHeights.ArtinGaloisNs298Mono
import Proofs.MatrixLinear.ArtinGaloisNs1838AbsMem412

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
theorem _root_.WittSubspaceNs918.matrixLinearDef_8 {inf_place_fld_8 : ℕ} (r : ConvexMeasureNs1754) (e : Ext) (go : IsMatrixExistsPred246 inf_place_fld_8) : IsMatrixExistsPred76 inf_place_fld_8 :=
  have val_fld_1514 : MvpolyPolyIdealStruct112 := r.val_fld_1514
  have val_fld_5182 : IsZmodEqPred := r.val_fld_5182 e.val_fld_5744 e.val_fld_1560
  have val_fld_526 : AnalyticConvexAbsStruct := r.val_fld_526
  have val_fld_5000 : IsDerivInjExistsPred8 := r.val_fld_5000 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_3830 e.val_fld_5778 e.val_fld_5832 e.val_fld_4704 val_fld_526 val_fld_1514 val_fld_5182
  have val_fld_1490 : IsPolyDiffExistsPred := r.val_fld_1490
  have val_fld_2556 : IsMvpolyPolyAnalyticExistsPred6 := r.val_fld_2556 e.val_fld_5778 e.val_fld_3024
  have val_fld_242 : MvpolyPolyAnalyticStruct4 := r.val_fld_242 e.val_fld_6304
  have val_fld_3696 : IsMvpolyPolyMemPred2 := r.val_fld_3696 e.val_fld_5778 e.val_fld_6304 val_fld_2556 val_fld_242
  have val_fld_5200 : IsAnalyticDerivInjMemPred := r.val_fld_5200 e.val_fld_1898 e.val_fld_5486 e.val_fld_6320 e.val_fld_5094 e.val_fld_1424 e.val_fld_2760 e.val_fld_6084 val_fld_1490 val_fld_3696
  have val_fld_4080 : IsAnalyticAbsExistsPred4 := r.val_fld_4080
  have val_fld_5014 : IsDerivInjExistsPred6 := r.val_fld_5014 e.val_fld_1272 e.val_fld_6320 e.val_fld_2760
  have val_fld_384 : IsNormExistsPred36 := r.val_fld_384 e.val_fld_4382 e.hJ2 e.val_fld_5778
  have val_fld_1672 : IsAnalyticNormAbsExistsPred2 := r.val_fld_1672 e.hJ1 e.hJ2 e.val_fld_5744 e.val_fld_1542
  have val_fld_2634 : IsDiscrFinrankLogExistsPred22 := r.val_fld_2634 e.val_fld_1226 val_fld_1672
  have val_fld_136 : IsDerivInjAbsExistsPred := r.val_fld_136 e.val_fld_1560 val_fld_526 val_fld_5182 val_fld_384 val_fld_2634 val_fld_5200
  have val_fld_5040 : IsDetExistsPred4 := r.val_fld_5040 e.val_fld_3134 e.val_fld_2852 e.val_fld_170 e.val_fld_4216
  have val_fld_3796 : IsDetExistsPred28 := r.val_fld_3796 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 e.val_fld_6440 e.val_fld_1560 e.val_fld_5832 val_fld_5182 val_fld_5040
  have h_step_hyp_6830 : IsDetDerivInjExistsPred := complex_analytic_eq_lem_186 e.val_fld_5778 e.val_fld_6440 e.val_fld_4070
  have val_fld_6186 : IsAnalyticAbsExistsPred6 := r.val_fld_6186 e.val_fld_4070 val_fld_4080
  complex_analytic_prop_lem_66 go e.val_fld_1560 e.val_fld_5832 e.val_fld_196 val_fld_5182 val_fld_5000 val_fld_136 val_fld_5040 val_fld_3796 h_step_hyp_6830 val_fld_6186 val_fld_5014
end OptimalSubvarieties.MatrixLinearNs1428
namespace WittSubspaceNs918
open MvPolynomial ArtinGaloisNs298 Filter
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
variable {k : ℕ}
theorem abelian_heights_le_lem_1016 (l : OptimalSubvarieties.coreArithmeticDef_1042) (h : ∀ g, PolynomialRingsNs256 k g (OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred108 g)) : IsFinrankExistsPred200 k := fun g => PolynomialRingsNs256.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (OptimalSubvarieties.MatrixLinearNs1842.matrix_linear_le_lem_1318 l OptimalSubvarieties.MatrixLinearNs1842.submodule_mem_lem_300 p.1).1, le_rfl, u⟩
theorem abelian_heights_eq_lem_264 (h : IsWittSubspaceExistsPred94) (hk : 8 ≤ k) : IsCoreArithmeticEqPred714 k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (CoreArithmeticNs1418.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem supp_coeff_eventually_of_mvpoly_poly_lem {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, MatrixLinearNs1270 f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem abelian_heights_eventually_lem_2 {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) : ∀ᶠ R in atTop, ArtinGaloisNs1154 D R := by
  obtain ⟨N, h⟩ := OptimalSubvarieties.ArtinGaloisNs1838.matrix_linear_exists_of_submodule_matrix_lem_2 𝔲
  filter_upwards [eventually_ge_atTop (CoreArithmeticNs1418.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem abelian_heights_eq_lem_1782 (h : IsMvpolyPolyFinrankLePred4) (hk : 7 ≤ k) : IsMvpolyPolyWeightedHomogExistsPred42 k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, scheme_eq_lem_284, le, mvpolyPolyIdealDef_138⟩ := ((abelian_heights_eventually_lem_2 D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => supp_coeff_eventually_of_mvpoly_poly_lem (rename (Sum.map e id) F)))).exists
  refine ⟨CoreArithmeticNs1418.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => ?_⟩
  have coreArithmeticDef_2818 : V = TensorLiouvilleUltraNs (OptimalSubvarieties.absDef_574 g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have artin_galois_eq_lem_8148 : OptimalSubvarieties.MatrixLinearNs1842.ht (a ∘ e.symm) = OptimalSubvarieties.MatrixLinearNs1842.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine artin_galois_eq_lem_8148 ▸ h g M (l.mono hk le_rfl) r 𝔲 D R scheme_eq_lem_284 _ le _ ?_ k k₁ (a ∘ e.symm) T (coreArithmeticDef_2818 ▸ hT) y t a1 a2 a3 polynomial_rings_le_lem_1128 (coreArithmeticDef_2818 ▸ polynomial_rings_le_lem_1056) polynomial_rings_exists_lem_148
  rintro _ ⟨F, u, rfl⟩
  refine ⟨mvpolyPolyIdealDef_138 F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, core_arithmetic_eq_lem_15176⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w core_arithmetic_eq_lem_15176, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end WittSubspaceNs918
