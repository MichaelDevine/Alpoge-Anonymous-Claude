import Proofs.MatrixLinear.MatrixLinearNs534ArtinGaloisMem
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem matrix_linear_eq_of_mvpoly_poly_lem [Algebra K K'] [ArtinGaloisNs2824 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ matrixLinearDef_666 W' a = ∑ i, matrixLinearDef_666 W (b.repr a i) • matrixLinearDef_666 W' (b i) := by
  have c := artinGaloisDef_50 b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← sum_exists_lem_212 b li _ _ c, b.sum_repr]⟩
theorem mvpoly_poly_eq_lem_4 [Algebra K K'] [ArtinGaloisNs2824 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ b)) :
    finrank (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (PolynomialRingsNs1156 W) _ (matrixLinearDef_666 W' a) = matrixLinearDef_666 W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := val_iff_lem_400 x
    rw [(matrix_linear_eq_of_mvpoly_poly_lem b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = matrixLinearDef_666 W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (matrixLinearDef_666 W' a) i = matrixLinearDef_666 W (b.repr a i) := fun a h i => by
    rw [(matrix_linear_eq_of_mvpoly_poly_lem b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (sum_mem_lem_1018 b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (matrix_linear_eq_of_mvpoly_poly_lem b li (m i)).1 i, ?_⟩
  rw [abs_sum_prod_mem_lem_14 _ _ fun i _ => (matrix_linear_eq_of_mvpoly_poly_lem b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← matrix_linear_mem_lem_1366 h (sum_mem_lem_1018 b li i), r _ (m i)]

theorem matrixDef_10 [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [ArtinGaloisNs2824 V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [ArtinGaloisNs2824 U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (PolynomialRingsNs1156 U) (matrixLinearDef_666 W ∘ b))
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent (PolynomialRingsNs1156 V) (matrixLinearDef_666 W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : matrixLinearDef_666 W (n.factorial : ℕ) ≠ 0) :
    ∃ D', MatrixLinearNs718 (k := PolynomialRingsNs1156 V) (matrixLinearDef_666 W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (matrixLinearDef_666 W a) = matrixLinearDef_666 W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ matrixLinearDef_666 W a ∈ adjoin (PolynomialRingsNs1156 V) (Set.range (matrixLinearDef_666 W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [matrix_linear_mem_lem_1366 x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [matrix_linear_mem_lem_1402]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [matrix_linear_mem_lem_1624 x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [matrix_linear_eq_zero_lem_638]; exact zero_mem _⟩ }
  have val_fld_610 : ∀ j, z j ∈ W := fun j => val_ne_zero_lem_68 (polynomial_rings_eq_lem_3548.linearIndependent.ne_zero j)
  have h_step_hyp_63352 : ∀ j, z j ∈ S := fun j => ⟨val_fld_610 j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨polynomial_rings_iff_lem_504.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← submodule_prod_eventually_lem (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have matrixLinearDef_988 : ∀ u ∈ S, matrixLinearDef_666 W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨val_ne_zero_lem_26 r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (val_ne_zero_lem_26 r) 2)) (h.2.1 i), by rw [matrix_linear_exists_lem_1198 r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (PolynomialRingsNs1156 V) (matrixLinearDef_666 W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (PolynomialRingsNs1156 V)).linearIndependent.map' (MvPolynomial.aeval (matrixLinearDef_666 W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 polynomial_rings_eq_lem_3548)
    convert this using 1
    funext m
    rw [Function.comp_apply, abs_prod_exists_lem _ _ fun j _ => pow_mem (val_fld_610 j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, sum_mem_lem_1288 (val_fld_610 _)]
  have core_arithmetic_eq_lem_16174 : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, matrixLinearDef_666 W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := deriv_val_exists_of_mvpoly_poly_lem _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [matrix_linear_mem_lem_1402]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (h_step_hyp_63352 j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, matrixLinearDef_666 W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := core_arithmetic_eq_lem_16174 P
    obtain ⟨q', u', h', r', x'⟩ := core_arithmetic_eq_lem_16174 Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (matrixLinearDef_988 _ h' r'), ?_, e.trans ?_⟩
    · rw [matrix_linear_mem_lem_1366 h.1 (val_ne_zero_lem_26 r'), matrix_linear_exists_lem_1198 r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have IsCoreArithmeticEqPred1338 : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((polynomial_rings_iff_lem_504 (W' := W)).2 h) (val_ne_zero_lem_26 r)
    rw [e, mul_inv_cancel_right₀ (matrix_linear_ne_zero_lem_280 r)] at this
    rw [e]
    exact mul_mem (cS q (polynomial_rings_iff_lem_504.1 this)) m
  have abs_ne_zero_lem_140 : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := IsCoreArithmeticEqPred1338 _ ((matrix_linear_eq_of_mvpoly_poly_lem b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (sum_mem_lem_1018 b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have matrix_linear_le_lem_2338 : ∀ i, ∀ a ∈ W, matrixLinearDef_666 W a = 0 → matrixLinearDef_666 W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := deriv_val_exists_of_mvpoly_poly_lem b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, matrix_linear_eq_zero_lem_638]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [val_iff_lem_322 h, e, map_mul, map_mul, val_ne_zero_lem_30 u, val_ne_zero_lem_30 r', mul_one, mul_one] at r
    rw [val_iff_lem_322 (abs_ne_zero_lem_140 i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (abs_ne_zero_lem_140 i _ (mul_mem m.1 (val_ne_zero_lem_68 u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (PolynomialRingsNs1156 V) (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W), ∀ a ∈ W, D' (matrixLinearDef_666 W a) = matrixLinearDef_666 W (D i a) := fun i => by
    obtain ⟨T, t⟩ := finrank_exists_of_card_abs_lem (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (abs_ne_zero_lem_140 i) (matrix_linear_le_lem_2338 i)
    replace t : ∀ a ∈ W, T (matrixLinearDef_666 W a) = matrixLinearDef_666 W (D i a) := t
    have t1 : ∀ (c : PolynomialRingsNs1156 V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := val_iff_lem_400 c
      obtain ⟨x, hx, rfl⟩ := val_iff_lem_400 x
      rw [← matrix_linear_eq_lem_12660 hc hx, t _ (smul_mem' hc hx), t _ hx, ← matrix_linear_eq_lem_12660 hc (abs_ne_zero_lem_140 i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := val_iff_lem_400 x
      obtain ⟨y, hy, rfl⟩ := val_iff_lem_400 y
      rw [← matrix_linear_mem_lem_1366 hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, matrix_linear_mem_lem_1624 (mul_mem hx (abs_ne_zero_lem_140 i y hy)) (mul_mem hy (abs_ne_zero_lem_140 i x hx)),
        matrix_linear_mem_lem_1366 hx (abs_ne_zero_lem_140 i y hy), matrix_linear_mem_lem_1366 hy (abs_ne_zero_lem_140 i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (PolynomialRingsNs1156 V) (Set.range (matrixLinearDef_666 W ∘ z))) (Set.range (matrixLinearDef_666 W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := val_iff_lem_400 x
    rw [(matrix_linear_eq_of_mvpoly_poly_lem b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, submodule_prod_eventually_lem]
    exact Submodule.smul_mem _ (⟨_, (IsCoreArithmeticEqPred1338 _ ((matrix_linear_eq_of_mvpoly_poly_lem b li h).1 j)).2.2⟩ : adjoin (PolynomialRingsNs1156 V) (Set.range (matrixLinearDef_666 W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (PolynomialRingsNs1156 V) (Set.range (matrixLinearDef_666 W ∘ z))) (PolynomialRingsNs1156 W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, polynomial_rings_eq_lem_3548, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨abs_ne_zero_lem_140 i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (val_fld_610 j), du]
    split_ifs
    exacts [matrix_linear_mem_lem_1402, matrix_linear_eq_zero_lem_638]
  · have e := Algebra.trace_algebraMap (S := PolynomialRingsNs1156 W) (1 : adjoin (PolynomialRingsNs1156 V) (Set.range (matrixLinearDef_666 W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (PolynomialRingsNs1156 W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [abs_sum_mem_lem_40, y, Nat.cast_mul, ← e', zero_mul]

theorem abs_eq_lem_1122 [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] [Finite σ] (z : σ → K) : PolynomialRingsNs1660 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (PolynomialRingsNs1660.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
namespace MatrixLinearNs2160.MatrixLinearNs2412
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open MatrixLinearNs534 Filter IntermediateField
theorem matrix_linear_eq_lem_8648 : IsFinrankEventuallyPred2 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => mvpoly_poly_eq_lem_4 _ h, fun σ _ _ z D f => ?_⟩
  haveI := abs_eq_lem_1122 (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.matrix_linear_mem_lem_1406 K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    matrix_linear_eventually_lem_170 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := matrix_linear_iff_lem_806 (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : ArtinGaloisNs2824 (W _ p) (W K p) := ⟨β, e⟩
  exact matrixDef_10 z D f.dual _ _ b h1 h2 h4 h5
end MatrixLinearNs2160.MatrixLinearNs2412
