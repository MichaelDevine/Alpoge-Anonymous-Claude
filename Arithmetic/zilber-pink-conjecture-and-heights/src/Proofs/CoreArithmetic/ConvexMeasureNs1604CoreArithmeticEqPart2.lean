import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.ConvexMeasureNs1604Lt146

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812)
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {C : D'.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {x : T.X} {g g' : T.G} {γ γ' : matrixLinearDef_768 D'.n}
theorem core_arithmetic_eq_lem_4194 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (sp : PureShimuraBounds.M.IsArtinGaloisExistsPred296 ℱ) : PureShimuraBounds.M.IsMatrixLinearEqPred664 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (diffOnDiffProdDef.IsMatrixLinearLePred76 2)
theorem core_arithmetic_eq_lem_19290 (S : WittSubspaceNs1120) : PureShimuraBounds.M.IsMatrixLinearLtPred26 S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := combinatorics_graph_eq_lem_5586 T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.core_arithmetic_eq_lem_2488
  obtain ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have submoduleDef_176 : ∀ {x x'}, T.CombinatoricsGraphNs820 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.core_arithmetic_mem_lem_118 i g (l.le a), abelianHeightsDef_16]
  have key : ∀ x x' v, C.SchemesCurvesNs244 σ (IsConvexMeasureExistsPred2 (D' := D) o 1 x) (IsConvexMeasureExistsPred2 (D' := D) o 1 x') v → MatrixLinearNs774 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.CombinatoricsGraphNs820 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (core_arithmetic_dvd_lem_168 b (matrix_eq_lem_450 c))
    simpa [artin_galois_le_lem_368 fun i => (submoduleDef_176 q i).trans (e i).symm] using q
  refine ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, fun f r g a => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := polynomial_rings_exists_lem_554 matrix_abs_lt_lem_2 (T := matrixLinearDef_1564 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (polynomial_rings_eq_lem_4406 x').1
  obtain ⟨x, rfl, -⟩ := mvpoly_poly_eq_lem_1986 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 _).1 (inv_mem a)
  have matrix_linear_mem_lem_1776 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [schemes_curves_eq_lem_1672, ← submoduleDef_176 q i]
  rw [← convex_measure_eq_lem_1706 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (core_arithmetic_dvd_lem_168 e c) matrix_linear_mem_lem_1776 _ (m.val_exists_lem_148.1 (l.artin_galois_exists_of_submodule_lem ⊤ a (artin_galois_mem_lem_678 r))).1, artin_galois_eq_lem_146, artin_galois_eq_lem_146]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (core_arithmetic_eq_lem_17386 γ.mul_inv (core_arithmetic_dvd_lem_168 e c)) (fun i => by rw [combinatorics_graph_mem_lem_82 (inv_mem a), combinatorics_graph_mem_lem_82 (inv_mem a), matrix_linear_mem_lem_1776]) f r).symm
  rw [combinatorics_graph_mem_lem_208 w, combinatorics_graph_mem_lem_208 w, core_arithmetic_eq_lem_4192, core_arithmetic_eq_lem_4192]
  exact core_arithmetic_exists_lem_754 ((matrix_abs_lt_lem_2 _ (matrixLinearDef_1564 C) _ _ _ _ n).2.2.1 γ t).2 t
end PureShimura.ConvexMeasureNs1604
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint)
theorem core_arithmetic_prop_lem_2710 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (fr : ConvexMeasureStruct12) (ta : IsIdealExistsPred12) (st : PolynomialRingsStruct424) (matrix_linear_le_of_matrix_lem_2 : IsPolynomialRingsIffPred54) (matrixLinearDef_580 : IsMatrixLinearLtPred26) (mvpoly_poly_ideal_mem_lem_34 : IsPrimeExistsPred40)
    (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (sg : PureShimuraBounds.M.IsMatrixLinearEqPred664 ℱ) (IsCoreArithmeticExistsPred526 : PureShimuraBounds.M.IsValExistsPred30 ℱ) (hk : PureShimuraBounds.M.IsMatrixLinearEqPred678 ℱ S) : PureShimuraBounds.M.IsMatrixLinearExistsPred532 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 e₀ s₀ PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z₀.is
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, core_arithmetic_le_lem_4402⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨ζ, norm_abs_le_lem_50, matrixLinearDef_580⟩ := matrixLinearDef_580 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨c, cm, cs⟩ := (IsCoreArithmeticExistsPred526 D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.sum_eq_lem_2258).2 c cm cs
  obtain rfl : IsConvexMeasureExistsPred2 (D' := D) o 1 x₀ = c := q
  have r₀ := xs.linear_recurrence_le_lem
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (sg T m _ z₀.mvpoly_poly_eq_lem_12) (PureShimuraBounds.M.matrix_linear_eq_lem_4194 xs.IsConvexMeasureExistsPred2 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n three_pos))) ?_
  rintro p V hp - ⟨tac_step_4, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := mvpoly_poly_ideal_mem_lem_34 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, polynomialRingsDef_452⟩ : ∃ x, IsConvexMeasureExistsPred2 o 1 x = y ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ m.ArtinGaloisNs1088 V x := by
    obtain ⟨x, rfl, r⟩ := mvpoly_poly_eq_lem_1986 y al.1
    obtain ⟨t, a, b⟩ := combinatorics_graph_eq_lem_5700 (r al) (((polynomial_rings_eq_lem_4406 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, convex_measure_eq_lem_1706 t x, b, a⟩
  refine ⟨insert ζ (s ∪ core_arithmetic_le_lem_6802 C 3 (IsConvexMeasureExistsPred2 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have matrix_linear_ne_zero_lem_334 := card_sum_le_lem_134 a3 (core_arithmetic_lt_lem_556 q j)
  have h_le_hyp_1460 := card_sum_le_lem_134 a3 matrix_linear_ne_zero_lem_334
  obtain ⟨A, lv, l, primeDef_258⟩ := core_arithmetic_le_lem_4402 _ matrix_linear_ne_zero_lem_334.1 (Dvd.intro _ rfl)
  have measurableDef_2 := ta T m V p tac_step_4 A l (primeDef_258 p hp matrix_linear_ne_zero_lem_334)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_le_hyp_1460).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, co, mv⟩ := matrixLinearDef_580 σ _ _ u₀ _ A (f ζ (by simp) norm_abs_le_lem_50) k₀ matrix_linear_ne_zero_lem_334.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u₀ h_le_hyp_1460.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := core_arithmetic_exists_lem_518 k k'
  obtain ⟨g, hg⟩ := (matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is).2.2.1 _ _ (core_arithmetic_exists_lem_732 b).choose_spec
  have a := (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (polynomial_rings_nonempty_lem hg x ▸ k') (core_arithmetic_dvd_lem_168 c' c₀) fun i => (combinatorics_graph_mem_lem_82 a i).trans (f _ (by simp) (artin_galois_eq_lem_9266 r _)).symm
  have := core_arithmetic_mem_lem_1012 (artin_galois_mem_lem_970 lv hg ((fr T m V p tac_step_4 A).1 l.op l.le measurableDef_2 g a x ⟨polynomialRingsDef_452.smul a, polynomialRingsDef_452, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (artin_galois_eq_lem_9266 r b) (val_lt_lem_84 polynomialRingsDef_452.1 t)) ((st T m V p tac_step_4 A σ Φ x₀ l measurableDef_2 polynomial_rings_eq_lem_2330 i abelianHeightsDef_16 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (artin_galois_eq_lem_9266 r₀ _)).symm) b t).2.2 _ (polynomialRingsDef_452.smul a))
    rwa [map_sub (T.ev _), m1 b (m.val_exists_lem_148.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_step_hyp_29284 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 k) h_le_hyp_1460.1 h_step_hyp_29284).2 (core_arithmetic_eq_lem_15830 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) this) (core_arithmetic_eq_lem_21510 h_step_hyp_29284 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (e _ h_le_hyp_1460.1)) (core_arithmetic_dvd_lem_168 c' c₀))))
theorem core_arithmetic_eq_lem_15942 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (mvpolyPolyDef_182 : PolynomialRingsStruct36) (sp : PureShimuraBounds.M.IsValExistsPred90 ℱ S) : PureShimuraBounds.M.IsMatrixLinearExistsPred232 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have matrix_linear_ne_zero_lem_334 := Nat.mul_pos three_pos q0
  have := diffOnDiffProdDef.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, matrix_linear_ne_zero_lem_334, PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 sp fun p V hp _ sp h s y un => by_contra fun core_arithmetic_eq_lem_18448 => ?_⟩
  obtain ⟨k, _, hk⟩ := polynomialRingsDef_528 (insert (C.ζ 3) s)
  obtain ⟨π, core_arithmetic_ne_zero_lem_632, p0, p1, hπ⟩ := deriv_norm_eventually_lem hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, WittSubspaceNs1056 C y → PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, CoreArithmeticNs1252 V C (3 * q) (insert (C.ζ 3) s) y → ¬ IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y → PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u core_arithmetic_eq_lem_18448 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => core_arithmetic_eq_lem_18448 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.polynomial_rings_eq_zero_of_inj_lem_4 k (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => core_arithmetic_eq_lem_6782 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u core_arithmetic_eq_lem_18448 dp
      obtain ⟨α, b, k, cont_sum_eq_lem_2, le, matrixLinearDef_962⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (core_arithmetic_prop_lem_1610 artinGaloisDef_260 mvpolyPolyDef_182 k matrix_linear_ne_zero_lem_334 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 m) (pow_pos matrix_linear_ne_zero_lem_334 2) d).2 (core_arithmetic_eq_lem_21510 d (c 2))) (mt matrixLinearDef_962 core_arithmetic_eq_lem_18448) cont_sum_eq_lem_2) 2)
  obtain ⟨j, n, w⟩ := combinatorics_graph_exists_lem_420 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y un.1.1
  have dp : PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := artin_galois_le_lem_16 hp V h (al _ _ un.1 dp) (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k core_arithmetic_ne_zero_lem_632) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (combinatorics_graph_le_of_card_lem (Finset.subset_insert _ _) un) core_arithmetic_eq_lem_18448 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end PureShimura.ConvexMeasureNs1604
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T PureShimura.SchemesCurvesNs
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint ArtinGaloisNs2378 ZetaLSeriesNs44)
variable {T : CombinatoricsGraphNs618} {D D' E : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {m m' : T.MatrixLinearNs1644} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem core_arithmetic_prop_lem_334 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticMemPred62) (fr : ConvexMeasureStruct12) (ta : IsIdealExistsPred12) (bv : IsSuppValExistsPred) (h2 : IsPolynomialRingsIffPred40) (matrix_linear_le_of_matrix_lem_2 : IsPolynomialRingsIffPred54)
    (polynomial_rings_eq_lem_4406 : IsPolynomialRingsIffPred14) (mvpolyPolyDef_182 : PolynomialRingsStruct36) (mvpoly_poly_ideal_mem_lem_34 : IsPrimeExistsPred40) (matrixDetMatrixDef_20 : PureShimuraBounds.M.IsMatrixExistsPred248 ℱ S) (d1 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (sg : PureShimuraBounds.M.IsMatrixLinearEqPred664 ℱ) (val_eq_of_prime_lem_22 : PureShimuraBounds.M.IsMatrixLinearExistsPred532 ℱ S) (dl : PureShimuraBounds.M.IsMatrixLinearExistsPred232 ℱ S) : PureShimuraBounds.M.IsPrimeExistsPred136 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 s₀.1
  have := s₀.2.1.1
  have IsMvpolyPolyCardExistsPred10 : ∀ D D' : PolynomialRingsNs280, PureShimuraBounds.ArtinGaloisNs818 D R → PureShimuraBounds.ArtinGaloisNs818 D' R → PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, ArtinGaloisNs3002 D D' d α → WittSubspaceNs1056 (S.C D) y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y →
      IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D') (mvpoly_poly_eq_lem_4 α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (val_eq_of_prime_lem_22 D _ R rfl s₀) (PureShimuraBounds.M.matrix_linear_eq_lem_4194 k (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have core_arithmetic_ne_zero_lem_70 := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ core_arithmetic_le_lem_6802 (S.C D) (3 * d ^ 2) y)) _ (core_arithmetic_prop_lem_1610 artinGaloisDef_260 mvpolyPolyDef_182 e q (Finset.mem_insert_self _ _)
      (combinatorics_graph_le_of_card_lem (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 core_arithmetic_ne_zero_lem_70 (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact core_arithmetic_dvd_lem_168 (tensor_liouville_iff_lem_72 mvpoly_poly_le_of_submodule_lem n' n core_arithmetic_ne_zero_lem_70) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, ArtinGaloisNs3002 D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : CoreArithmeticNs226 p) {N}, ArtinGaloisNs636 m v.V p →
      N ∈ IsSumEqZeroPred4 D'.n p → 3 ∣ N → ∃ A, ConvexMeasureCellNs8 o α N A ∧ m.ConvexMeasureSitesNs A ∧ m.SchemesCurvesNs856 v.V A ∧ ∀ x x', IsMultiplicativeSpectrumPoint v C N 0 (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') ↔
        ∃ s s' : ℂˣ, m.MatrixLinearNs774 v.V A (s • x) (s' • x') := fun h is p v N tac_step_4 al t =>
    let ⟨A, a, b, c⟩ := (matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ tac_step_4 A b (c p tac_step_4.1 al)
    ⟨A, a, b, e, polynomial_rings_eq_lem_4406 _ _ _ _ _ _ _ h is p v N A tac_step_4 al.1 t a e⟩
  have t1 : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs2378 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.absDef_436 rfl s₀ PureShimuraBounds.M.norm_abs_le_lem_8
    have is := z₀.is
    obtain ⟨c1, -, matrix_linear_eq_lem_12938, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m (schemes_curves_mem_lem_272 D) is
    refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (sg T m _ z₀.sz.2.2.2.1) (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n three_pos)) fun p V _ _ ⟨tac_step_4, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.core_arithmetic_eq_of_matrix_lem_476 g).symm
    obtain ⟨A, l, n, measurableDef_2, k⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 (card_sum_le_lem_134 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, CoreArithmeticNs3762.coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p tac_step_4 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 g).1 a
      exact ⟨γ, b, polynomial_rings_nonempty_lem e x ▸ (k _ _).2 ⟨s, s', T.polynomialRingsDef_124 g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := matrix_linear_eq_lem_12938 _ _ (core_arithmetic_exists_lem_732 a).choose_spec
      have b := (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((polynomial_rings_nonempty_lem e x).symm ▸ sp)
      exact artin_galois_mem_lem_970 l e ((fr T m V p tac_step_4 A).1 n.op n.le measurableDef_2 g b _ (core_arithmetic_exists_lem_1254 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 k (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := mvpoly_poly_ideal_mem_lem_34 D (S.C D) y p ⟨V, h⟩ (((abs_subset_lem D).2.1 y i).2 z) hp; a h s y (u Q b)
  have matrix_linear_le_lem_2088 : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, ArtinGaloisNs3002 D D' d α → (∀ y, IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D') (mvpoly_poly_eq_lem_4 α y)) ∧
      ∀ M ∈ IsSumEqZeroPred4 D.n p, d ∈ IsSumEqZeroPred4 D.n p → ∀ y y', IsMultiplicativeSpectrumPoint (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        IsMultiplicativeSpectrumPoint (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 α y') := by
    by_cases ex : ∃ α d, ArtinGaloisNs3002 D D' d α
    swap
    · exact PureShimuraBounds.M.matrix_linear_eq_lem_8618 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : PolynomialRingsNs280, CombinatoricsGraphNs978 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := matrixDetMatrixDef_20 D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨schemes_curves_mem_lem_272 D, s₀, PureShimuraBounds.M.norm_abs_le_lem_8⟩, h₀, s₁, PureShimuraBounds.M.norm_abs_le_lem_8⟩)
    obtain ⟨m, z₀⟩ : ∃ m, PureShimuraBounds.M.ArtinGaloisNs846 (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, PureShimuraBounds.M.ArtinGaloisNs846 (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m (schemes_curves_mem_lem_272 D) is
    obtain ⟨-, h_le_hyp_13938, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D' o α₀ _ m' h₀ is'
    refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (IsMvpolyPolyCardExistsPred10 D D' s₀ s₁) (IsMvpolyPolyCardExistsPred10 D' D s₁ s₀)) (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n three_pos)))
      fun p V _ _ ⟨⟨tac_step_4, matrix_linear_prop_of_submodule_val_lem⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := core_arithmetic_exists_lem_1094 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := core_arithmetic_exists_lem_1094 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (complex_analytic_prop_lem_10 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : CoreArithmeticNs1920 D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : CoreArithmeticNs1920 D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g tac_step_4 fun x r a => ((h_le_hyp_13938 _).2.2.2 p ⟨V, h⟩).2 ((combinatorics_graph_mem_lem_208 e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ matrix_linear_prop_of_submodule_val_lem fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((combinatorics_graph_mem_lem_208 e2 x).symm ▸ f' h d β _ k' ((h_le_hyp_13938 x).2.1 r)
      (((h_le_hyp_13938 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x)) ↔ ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.polynomialRingsDef_124 g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.polynomialRingsDef_124, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact combinatorics_graph_mem_lem_208 e1 x ▸ ((h_le_hyp_13938 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (core_arithmetic_eq_lem_7758 k).2.1
    obtain ⟨A, l, n1, measurableDef_2, core_arithmetic_le_lem_4728⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 (card_sum_le_lem_134 (card_sum_le_lem_134 a3 al) (core_arithmetic_lt_lem_556 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', polynomial_rings_not_lem_24, -, core_arithmetic_le_lem_2850⟩ := lv h₀ is' ⟨V, h⟩ matrix_linear_prop_of_submodule_val_lem (n ▸ card_sum_le_lem_134 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', convexMeasureDef_106, et', -⟩ := lv h₀ is' ⟨V, h⟩ matrix_linear_prop_of_submodule_val_lem (n ▸ card_sum_le_lem_134 a3 (core_arithmetic_lt_lem_556 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (core_arithmetic_le_lem_4728 x x').1 sp
    rw [← combinatorics_graph_mem_lem_208 e1, ← combinatorics_graph_mem_lem_208 e1]
    refine (core_arithmetic_le_lem_2850 _ _).2 ⟨s, s', ?_⟩
    rw [← T.polynomialRingsDef_124, ← T.polynomialRingsDef_124]
    exact core_arithmetic_eq_lem_20724 (h2 T m m' V p g A B o.can.1 tac_step_4 matrix_linear_prop_of_submodule_val_lem n1.le convexMeasureDef_106.le measurableDef_2 et' (fun a r => polynomial_rings_not_lem_24.le (core_arithmetic_mem_lem_524 e1 k l l' a r))
      (by simpa only [inv_inv] using core_arithmetic_mem_lem_524 e2 k' l'' is.core_arithmetic_eq_of_matrix_lem_476) q) (core_arithmetic_mem_lem_524 e1 k l l') c
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 t1 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 t2 matrix_linear_le_lem_2088))) fun p v hp ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ?_
  exact ⟨fun M al => ⟨mvpoly_poly_eq_lem_1986 v.lt M al, fun d ad α y y' k => (polynomial_rings_eq_lem_3516 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (polynomial_rings_eq_lem_3516 v.lt d α k).1 y, polynomial_rings_eq_lem_4406 v.lt⟩
end PureShimura.ConvexMeasureNs1604
