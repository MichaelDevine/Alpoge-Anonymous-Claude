import Proofs.MatrixLinear.MatrixLinearNs1450SubmoduleAbsMem
import Proofs.MatrixLinear.MatrixLinearNs2696MatrixLinearExistsPart2
import Proofs.CoreArithmetic.MatrixLinearNs274CoreArithmeticEq
import Proofs.ArtinGalois.MatrixLinearNs2288MvpolyPolyCoeff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Top.MatrixLinearNs2696
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs1232 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem matrix_linear_exists_lem_174 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {E : PolynomialRingsNs280} (z : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 E submoduleAbsDef_18) {q : ℕ} (_ : q ≤ submoduleAbsDef_18) (matrix_linear_exists_lem_470 : PureShimuraBounds.MatrixLinearNs2236.IsCardExistsPred38 E q) {N₀ : ℕ}
    (_ : N₀ ≤ PureShimuraBounds.A 80 submoduleAbsDef_18) : ∀ y (A B G H : MatrixLinearNs1520 E.n) X,
    (∀ U ∈ [A, B, G, H], E.ArtinGaloisNs1668 U y ∧ ∃ N ≤ X + N₀, E.SchemesCurvesNs30 U N) → E.ArtinGaloisNs1668 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ PureShimuraBounds.A 95 submoduleAbsDef_18, E.SchemesCurvesNs30 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := matrix_linear_exists_lem_470
  obtain ⟨a, _, ha⟩ := matrix_linear_eq_lem_5978 E submoduleAbsDef_18 abs_lt_lem_418 z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 95 submoduleAbsDef_18 := fun X => by repeat' first | exact PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_18 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.up ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_860 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.injDef_100 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_28 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (MatrixLinearNs160.abs_exists_lem_248 (h1 P hP).1 _ _ N r (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)).1 (by gcongr)
  have core_arithmetic_iff_lem_206 : ∀ x, (submoduleDef_162 γ⁻¹).mulVecLin ((submoduleDef_162 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (matrix_linear_eq_lem_8980 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (abs_eq_lem_14 (abs_eq_lem_14 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective core_arithmetic_iff_lem_206)] at s'
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := (ha _ _ s').1 _ (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  have := WittSubspaceNs26.matrix_linear_eq_lem_7278 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 deriv_norm_integral_le_lem_2
  rw [← Submodule.map_comp, show (submoduleDef_162 γ⁻¹).mulVecLin ∘ₗ (submoduleDef_162 γ).mulVecLin = LinearMap.id from LinearMap.ext core_arithmetic_iff_lem_206,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem submodule_abs_le_lem_16 {n : ℕ} : MatrixLinearNs1724 (⊤ : MatrixLinearNs1520 n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [submoduleDef_248, Pi.single_apply] <;> split_ifs <;> simp
theorem abs_le_lem_1340 {n n' : ℕ} {a : IsPolynomialRingsEqPred490 n ℤ} {a' : IsPolynomialRingsEqPred490 n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |tendstoDef_18 a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (complexAnalyticDef_42 n n').surjective i <;> rw [core_arithmetic_eq_lem_24196]
  exacts [h i, h' i]
theorem mvpoly_poly_coeff_lt_lem_20 {n X Y : ℕ} {D D' : PolynomialRingsNs280} {U : MatrixLinearNs1520 n} (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ) (h : MatrixLinearNs1724 U X) (k : ∀ a : IsPolynomialRingsEqPred490 n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : IsPolynomialRingsEqPred490 D.n ℤ) (b' : IsPolynomialRingsEqPred490 D'.n ℤ), d ≠ 0 ∧ d • f (submoduleDef_248 a) = (submoduleDef_248 b, submoduleDef_248 b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    MatrixLinearNs1724 (idealSumDef (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (propIndicator h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, tendstoDef_18 b b', (core_arithmetic_iff_lem_994 b b').symm, abs_le_lem_1340 v v'⟩
theorem core_arithmetic_eq_zero_lem_490 {n : ℕ} : submoduleDef_248 (0 : IsPolynomialRingsEqPred490 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem primeCardDef {R : ℕ} {D D' : PolynomialRingsNs280} (s : PureShimuraBounds.ArtinGaloisNs818 D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : PureShimuraBounds.MatrixLinearNs1734 R α) {T : MatrixLinearNs1520 D'.n} (t : MatrixLinearNs1724 T (PureShimuraBounds.A 9 R)) :
    MatrixLinearNs1724 (idealSumDef α.mulVecLin.graph) (PureShimuraBounds.A 40 R) ∧ MatrixLinearNs1724 (idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod T)) (PureShimuraBounds.A 40 R) ∧
      MatrixLinearNs1724 (idealSumDef ((D.cen (LinearMap.ker α.mulVecLin)).prod (⊥ : MatrixLinearNs1520 D'.n))) (PureShimuraBounds.A 40 R) := by
  have abs_lt_lem_418 := s.1
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i j => PureShimuraBounds.MatrixLinearNs1876.mvpoly_poly_card_le_lem_2 (q i j)
  have linear_recurrence_eq_lem_96 : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : IsPolynomialRingsEqPred490 D.n ℚ) i, x ⬝ᵥ submoduleDef_248 (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, submoduleDef_248, mvpoly_poly_eq_lem_1986, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := matrix_linear_eq_lem_5978 D R abs_lt_lem_418 (PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_1416 s)
  obtain ⟨c, _, hc⟩ := submodule_abs_mem_of_card_lem abs_lt_lem_418 s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨mvpoly_poly_coeff_lt_lem_20 _ submodule_abs_le_lem_16 fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, linear_recurrence_eq_lem_96, ?_, fun i => ?_, fun i =>
    (IsMvpolyPolyCardExistsPred10 l (polynomial_rings_eq_lem_4406 i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))⟩, mvpoly_poly_coeff_lt_lem_20 _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, core_arithmetic_eq_zero_lem_490]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (PureShimuraBounds.ArtinGaloisNs2270.up le_rfl))⟩, mvpoly_poly_coeff_lt_lem_20 _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 polynomial_rings_eq_lem_4406,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, core_arithmetic_eq_zero_lem_490]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [submoduleDef_248]) (funext fun i => (e (submoduleDef_248 x) i).symm.trans (by simp [submoduleDef_248, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, linear_recurrence_eq_lem_96, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem matrix_linear_eq_lem_624 (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (card_le_lem_176 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticLePred84) (pd : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred32) : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred76 := fun D D' α z R s s' sα sz mvpoly_poly_le_of_submodule_lem matrix_linear_exists_lem_470 => by
  have h_step_hyp_38604 := card_le_lem_176 D' R z s.1 s'.2.1.1 sz mvpoly_poly_le_of_submodule_lem.cen.2
  have matrix_linear_le_of_matrix_lem_2 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.lie, mulVec_mulVec]
  have coreArithmeticDef_1264 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.submoduleDef_14 z := matrix_linear_iff_lem_1258.1 (submodule_iff_lem_170.2 fun _ => And.right)
  have matrixLinearDef_184 : ∀ t ∈ D'.submoduleDef_14 z, ∀ t' ∈ D'.submoduleDef_14 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    mvpoly_poly_le_of_submodule_lem.cen.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.submoduleDef_14 z ≤ D'.cen (LinearMap.range α.mulVecLin) := sInf_le ⟨matrix_linear_eq_zero_lem_1252, matrix_linear_mem_lem_1752 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← matrix_eq_lem_1592, mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.cen.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.submoduleDef_14 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => matrix_linear_iff_lem_1120.1 (l a) _ ⟨x, rfl⟩
  generalize D'.submoduleDef_14 z = T at coreArithmeticDef_1264 matrixLinearDef_184 cm h_step_hyp_38604
  have polynomial_rings_eq_lem_4406 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, cm x t' b, matrixLinearDef_184 t a t' b, matrix_eq_lem_1910 t, cm x' t a, matrix_linear_le_of_matrix_lem_2, neg_zero, add_zero,
      add_zero, add_zero]
  have absDef_232 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← matrix_iff_lem_134]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_mvpoly_poly_hyp_122 : ∀ y ∈ D.X, D.ConvexMeasureNs1540 (D.cen K) y := fun y h => ⟨h, matrix_linear_eq_zero_lem_1252, matrix_linear_mem_lem_1752 fun x hx => mvpoly_poly_le_of_submodule_lem.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef α.mulVecLin.graph) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ∧
      (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod T)) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ∧
      (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef ((D.cen K).prod (⊥ : MatrixLinearNs1520 D'.n))) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) := fun y h => by
    have h' := mvpoly_poly_le_of_submodule_lem.mem y h
    refine ⟨matrix_linear_mem_lem_1306 h h' (fun p a q b => ?_) fun q b φ => ?_, matrix_linear_eq_lem_10996 (WittSubspaceNs26.submodule_eq_zero_lem_40 h) (matrix_linear_iff_lem_1104.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), matrix_linear_eq_lem_10996 (abelian_heights_eq_lem_404 (h_mvpoly_poly_hyp_122 y h)) (WittSubspaceNs26.submodule_eq_zero_lem_40 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (matrix_linear_le_of_matrix_lem_2 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, absDef_232]; simpa only [add_zero, mulVecLin_apply] using polynomial_rings_eq_lem_4406 (φ ∘ y) q.1 _ (coreArithmeticDef_1264 φ) 0 T.zero_mem
    · rw [matrixLinearDef_184 t a t' b]; exact zero_mem _
    · rw [absDef_232, matrix_linear_eq_lem_7480, add_mulVec, cm _ t a, matrixLinearDef_184 _ (coreArithmeticDef_1264 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have abs_lt_lem_418 := sp.1
  obtain ⟨a, _, ha⟩ := matrix_linear_eq_lem_5978 _ _ abs_lt_lem_418 (PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_1416 sp)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := primeCardDef s sα h_step_hyp_38604
  have : PureShimuraBounds.A 40 R ≤ PureShimuraBounds.A 39 (PureShimuraBounds.A 1 R) := (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 39) (k := 1)).ge
  have u : (PureShimuraBounds.A 40 R + 2) ^ a ≤ PureShimuraBounds.A 50 (PureShimuraBounds.A 1 R) := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  obtain ⟨WittSubspaceWeightNs10, mvpoly_poly_eq_lem_1986, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, h_eq_hyp_4788, d2⟩ := (ha _ _ t2).1 _ polynomial_rings_not_lem_24
  obtain ⟨MatrixLinearNs1366, polynomial_rings_eq_lem_3516, d3⟩ := (ha _ _ matrix_linear_le_lem_2088).1 _ convexMeasureDef_106
  have hk := matrix_linear_exists_lem_174 abs_lt_lem_418 lv complex_analytic_eq_lem_634 (PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_1416 sp) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) matrix_linear_exists_lem_470 (PureShimuraBounds.ArtinGaloisNs2270.up (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (mvpoly_poly_eq_lem_1986.trans u) (h_eq_hyp_4788.trans u)) (PureShimuraBounds.ArtinGaloisNs2270.up (polynomial_rings_eq_lem_3516.trans u))))
  clear mvpoly_poly_eq_lem_1986 h_eq_hyp_4788 polynomial_rings_eq_lem_3516 u ha
  refine ⟨_, (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 95) (k := 1)).le.trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := no y h
  let U := D.cen K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact polynomial_rings_eq_lem_4406 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_eq_hyp_1158 : D.ConvexMeasureNs1540 U y := ⟨h, fun x hx x' hx' => ⟨matrix_linear_eq_zero_lem_1252 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 (h_mvpoly_poly_hyp_122 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (absDef_232 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (matrix_linear_iff_lem_1258.1 a1.2.2 φ)) (Submodule.mem_sup_right (coreArithmeticDef_1264 φ))⟩⟩
  have e : (idealSumDef α.mulVecLin.graph ⊔ idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod V) ⊔ idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod T)) ⊓ idealSumDef ((D.cen K).prod ⊥) =
      idealSumDef (U.prod ⊥) := by
    rw [submodule_eq_lem_68, submodule_eq_lem_68, submodule_mem_lem_434]
    refine congrArg idealSumDef (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := matrix_linear_eq_lem_10996 (abelian_heights_eq_lem_404 h_eq_hyp_1158) (WittSubspaceNs26.submodule_eq_zero_lem_40 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, WittSubspaceWeightNs10, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨matrix_linear_eq_lem_10996 (WittSubspaceNs26.submodule_eq_zero_lem_40 h) (abelian_heights_eq_lem_404 a1), N', by omega, artin_galois_exists_lem_330 d⟩, List.forall_mem_cons.2 ⟨⟨polynomial_rings_not_lem_24, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨convexMeasureDef_106, MatrixLinearNs1366, by omega, d3⟩⟩⟩⟩) o
  rw [e] at deriv_norm_integral_le_lem_2
  refine ⟨N, ⟨U, h_eq_hyp_1158, fun x hx x' hx' => ?_, core_arithmetic_eq_of_coprime_norm_lem deriv_norm_integral_le_lem_2⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.submoduleDef_14 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ≤ (D.submoduleDef_14 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (matrix_linear_eq_lem_13516 h).2.1 m hm m' hm', (polynomial_rings_eq_lem_4406 m m' t ht t' ht').symm⟩,
    matrix_linear_iff_lem_1258.2 fun φ => absDef_232 φ y ▸ Submodule.add_mem_sup ⟨_, matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 h).2.2 φ, rfl⟩ (coreArithmeticDef_1264 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (matrix_linear_eq_zero_lem_1252 x hx.1 x' hx'.1) ((sInf_le (h_mvpoly_poly_hyp_122 y h).2 : D.submoduleDef_14 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩ trivial fun v _ => ?_
  rw [matrix_linear_eq_lem_12614]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 w, neg_eq_zero]
  refine matrix_linear_iff_lem_1120.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910 w, mulVec_neg, matrix_linear_le_of_matrix_lem_2, f, cm _ t ht, neg_zero, mulVec_zero]
end PureShimura.Top.MatrixLinearNs2696
namespace PureShimura.Top.MatrixLinearNs274
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem matrix_linear_eq_lem_12988 : PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisEqPred1950 := fun pd artin_galois_eq_lem_6830 dg F S g nm matrix_linear_prop_lem_1024 re norm_le_lem_740 D R s => by
  obtain ⟨D', α, z, U, mvpoly_poly_le_of_submodule_lem, IsCoreArithmeticExistsPred526, sα, sz, im⟩ := matrix_linear_prop_lem_1024 D R s
  obtain ⟨a, a1, ha⟩ := norm_le_lem_740 D' U _ IsCoreArithmeticExistsPred526
  have s' := IsCoreArithmeticExistsPred526.2.2.choose_spec.1.1
  have l := PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g
  replace s := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s (l R)
  replace sz : PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ (F R) z := fun j => sz j.1
  have sp := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 (pd D D' _ s s') ((PureShimuraBounds.ArtinGaloisNs2270.up le_rfl).trans (g.le _))
  replace s := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s (l _)
  replace s' := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s' (l _)
  replace sz := PureShimuraBounds.MatrixLinearNs1876.matrix_le_lem_198 sz (l _)
  replace sα := PureShimuraBounds.MatrixLinearNs1876.combinatorics_graph_le_lem_3198 sα (l _)
  have core_arithmetic_le_lem_1308 : PureShimuraBounds.ConvexMeasureSitesNs 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ abs_lt_lem_418 (nm.nm D 3 _ s core_arithmetic_le_lem_1308).r (nm.nm D' 3 _ s' core_arithmetic_le_lem_1308).r (nm.nm D' 3 _ s' core_arithmetic_le_lem_1308).ζ mvpoly_poly_le_of_submodule_lem.mem
    (nm.matrixLinearDef_1292 D D' α z 3 3 _ s s' core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 sα sz ⟨mvpoly_poly_le_of_submodule_lem.lie, mvpoly_poly_le_of_submodule_lem.cen, mvpoly_poly_le_of_submodule_lem.mem⟩)
  obtain ⟨c, _, hc⟩ := artin_galois_eq_lem_6830 D D' α z _ (PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s (l _)) (PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s' (l _)) (PureShimuraBounds.MatrixLinearNs1876.combinatorics_graph_le_lem_3198 sα (l _)) (PureShimuraBounds.MatrixLinearNs1876.matrix_le_lem_198 sz (l _)) mvpoly_poly_le_of_submodule_lem (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : PureShimuraBounds.A 20 (F (F (F R))) ≤ PureShimuraBounds.A 20 (F (F (F R))) := le_rfl
  have o : ((PureShimuraBounds.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 3) (show _ ≤ PureShimuraBounds.A 120 (F (F (F R))) from by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  generalize PureShimuraBounds.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := b.cast_nonneg
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.Top.MatrixLinearNs274
namespace PureShimura.Top.MatrixLinearNs2288
open Module Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem mvpoly_poly_nat_deg_iff_lem {D D' : PolynomialRingsNs280} {α} (h : D.Hom D' α) : PureShimuraBounds.MatrixLinearNs898 D D' α 0 :=
  have l : D'.submoduleDef_14 0 ≤ ⊥ := sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [sum_eq_zero_lem_176, Matrix.zero_mul], submodule_exists_lem_18.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem matrix_linear_eq_lem_8192 {n R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear R) : PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R (0 : IsPolynomialRingsEqPred490 n ℝ) := fun _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) b)
theorem polynomial_rings_prop_lem_102 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticEqPred310 := by
  intro dg F S g nm D D' α R s s' q h
  have core_arithmetic_le_lem_1308 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear (F R) := s.1.trans (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g _)
  have hc := dg D D' _ _ α 0 _ abs_lt_lem_418 (nm.nm D 3 _ s core_arithmetic_le_lem_1308).r (nm.nm D' 3 _ s' core_arithmetic_le_lem_1308).r (nm.nm D' 3 _ s' core_arithmetic_le_lem_1308).ζ (mvpoly_poly_nat_deg_iff_lem h).mem
    (nm.matrixLinearDef_1292 D D' α 0 3 3 _ s s' core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 q (matrix_linear_eq_lem_8192 s.1) (mvpoly_poly_nat_deg_iff_lem h))
  have o : PureShimuraBounds.A 20 (F R) + 1 ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 1) (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (j := 20) le_rfl (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (a := 1) (by decide)))
  generalize PureShimuraBounds.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, matrix_linear_eq_lem_12938, -, s, s0, combinatoricsGraphDef_634⟩ := hc y k η a b
  rw [add_zero] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), matrix_linear_eq_lem_12938, by positivity, s, s0, fun i => ⟨(combinatoricsGraphDef_634 i).1, (combinatoricsGraphDef_634 i).2.1,
    fun σ => ((combinatoricsGraphDef_634 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem mvpoly_poly_mem_lem_44 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticEqPred1182 := fun cl F S g nm D R s c₀ => by
  have core_arithmetic_le_lem_1308 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.matrixLinearDef_1292 D D 1 0 3 3 _ s s core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℚ) (c := 1) (by simpa) p, PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 p]) (matrix_linear_eq_lem_8192 s.1)
    (mvpoly_poly_nat_deg_iff_lem ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : CoreArithmeticNs1920 D.n ℚ).map _ = 1 from matrix_eq_lem_870, one_mulVec]⟩)
  simp only [matrix_eq_lem_870, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g _)) (nm.nm D 3 _ s core_arithmetic_le_lem_1308).r this c₀).imp fun _ h =>
    ⟨fun P m => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (h.1 P m) (PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 1) le_rfl), h.2⟩
end PureShimura.Top.MatrixLinearNs2288
