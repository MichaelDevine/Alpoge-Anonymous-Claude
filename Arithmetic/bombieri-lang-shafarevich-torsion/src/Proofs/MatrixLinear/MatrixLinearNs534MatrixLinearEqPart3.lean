import Proofs.MatrixLinear.MatrixLinearNs534MatrixLinearEqPart4
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem matrix_linear_eq_lem_13606 (a b : L) : matrixLinearDef_180 α (a + b) = matrixLinearDef_180 α a + matrixLinearDef_180 α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem artin_galois_eq_lem_9718 (c : K) (a : L) : matrixLinearDef_180 α (α c * a) = c * matrixLinearDef_180 α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem matrix_linear_eventually_lem_164 {W : CoreArithmeticNs2910 𝕜} (r : PolynomialRingsNs6 W) [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] [Algebra 𝕜 L] [PolynomialRingsNs1660 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : matrixLinearDef_180 α g ≠ 0) : ∀ᶠ p in CombinatoricsGraphNs812, ∃ β, MatrixLinearNs540 (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, matrixLinearDef_180 α a ∈ W K p ∧ matrixLinearDef_180 β (matrixLinearDef_666 _ a) = matrixLinearDef_666 _ (matrixLinearDef_180 α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(matrix_linear_eq_lem_8648 W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := matrix_linear_iff_lem_806 α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : CoreArithmeticNs2910 𝕜) {ν : MatrixLinearNs1586} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : ArtinGaloisNs818 ν Ω Y R)
structure ConvexMeasureNs1340 (p : ℕ) [ArtinGaloisNs2824 (W Ω p) (W R p)] (S' : ArtinGaloisNs818 ν (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) (PolynomialRingsNs1156 (W R p))) : Prop where
  y : S'.y = matrixLinearDef_666 _ ∘ S.y
  x : S'.x = matrixLinearDef_666 _ ∘ S.x
  φ : ∀ a, S'.φ (matrixLinearDef_666 _ a) = matrixLinearDef_666 _ (S.φ a)
  lam : S'.lam = matrixLinearDef_666 _ S.lam ∧ matrixLinearDef_666 (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (S.τ g)
variable (ν Ω Y R) in
abbrev ArtinGaloisNs1316 := ∀ (p : ℕ) [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Y p) (W R p)], ArtinGaloisNs818 ν (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) (PolynomialRingsNs1156 (W R p)) →
  Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p))
def G (U : Submodule Ω R) (f : ArtinGaloisNs1316 W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Y p) (W R p)] S', ConvexMeasureNs1340 W S p S' → f p S' = IsPolynomialRingsExistsPred102 _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : ArtinGaloisNs1316 W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Y p) (W R p)] S', ConvexMeasureNs1340 W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact submodule_le_lem_54 l
variable [PolynomialRingsNs1660 𝕜 Ω] [PolynomialRingsNs1660 𝕜 R] [IsScalarTower 𝕜 Ω R] (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝕜) (r : PolynomialRingsNs6 W)
include matrix_linear_eq_lem_7804 r
theorem matrix_linear_prop_lem_874 {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Y p) (W R p)] S', ConvexMeasureNs1340 W S p S' → f p S' = span _ (matrixLinearDef_666 _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (matrix_linear_eq_lem_7804 W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem matrix_linear_eq_lem_4508 (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((matrix_linear_eq_lem_7804 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem matrix_linear_eq_lem_5272 (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((matrix_linear_eq_lem_7804 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem abs_eq_lem_572 (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact matrix_linear_prop_lem_874 matrix_linear_eq_lem_7804 r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, matrix_linear_mem_lem_1402])
  | succ n ih => simpa only [pow_succ] using matrix_linear_eq_lem_4508 matrix_linear_eq_lem_7804 r ih h
theorem matrix_linear_eq_lem_13162 (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine matrix_linear_prop_lem_874 matrix_linear_eq_lem_7804 r (n.image _) ?_
  filter_upwards [h.2, (matrix_linear_eq_lem_7804 W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := val_ne_zero_lem_26 d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← matrix_linear_exists_lem_1198 d.lam.2, ← sum_mem_lem_1288 i, ← matrix_linear_mem_lem_1366 (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem matrix_linear_eq_lem_12896 : G W S S.V fun _ _ _ S' => S'.V :=
  matrix_linear_prop_lem_874 matrix_linear_eq_lem_7804 r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [ArtinGaloisNs818.V, d.x, Set.range_comp])
theorem matrix_linear_eq_lem_10158 (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := abs_eq_lem_572 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_12896 S matrix_linear_eq_lem_7804 r) n
theorem matrix_linear_eq_lem_10796 : G W S S.P fun _ _ _ S' => S'.P :=
  matrix_linear_prop_lem_874 matrix_linear_eq_lem_7804 r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [ArtinGaloisNs818.P, d.y, Set.image_insert_eq, matrix_linear_mem_lem_1402, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => submodule_prod_eventually_lem _))
theorem matrix_linear_eq_lem_772 : G W S S.IsMatrixLinearNeZeroPred50 fun _ _ _ S' => S'.IsMatrixLinearNeZeroPred50 := by
  refine matrix_linear_prop_lem_874 matrix_linear_eq_lem_7804 r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [ArtinGaloisNs818.IsMatrixLinearNeZeroPred50, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, matrix_linear_mem_lem_1366 (val_ne_zero_lem_68 d.lam.2) (m i)]
theorem submodule_abs_eq_lem_10 (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => matrix_linear_eq_lem_10158 S matrix_linear_eq_lem_7804 r _
  | succ n ih => exact fun a => matrix_linear_eq_lem_5272 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_10158 S matrix_linear_eq_lem_7804 r _) (matrix_linear_eq_lem_13162 matrix_linear_eq_lem_7804 r (ih _) a)

end
end MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
namespace MatrixLinearNs2160.MatrixLinearNs2412
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open MatrixLinearNs534 Filter Submodule
theorem mvpoly_poly_ideal_mem_lem_2 (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝕜) : IsMatrixLinearEventuallyPred32 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok matrixLinearDef_580 => by
  haveI := polynomial_rings_mem_lem_342 (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, ideal_zmod_eventually_lem, hτ⟩ := ok.fr
  obtain ⟨g₀, matrixLinearDef_936⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.matrix_linear_eq_of_mvpoly_poly_lem_274.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := matrixLinearDef_580.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := matrix_linear_eq_lem_10158 S matrix_linear_eq_lem_7804 r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(matrix_linear_eq_lem_8648 W r Ω Ω).2 _ _ _ f₁, (matrix_linear_eq_lem_8648 W r Y Y).2 _ _ _ f₂, (matrix_linear_eq_lem_8648 W r R R).2 _ _ _ f₃,
    matrix_linear_eventually_lem_164 (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ matrixLinearDef_936),
    matrix_linear_eventually_lem_170 r ideal_zmod_eventually_lem, matrix_linear_eventually_lem_170 r ok.matrix_linear_eq_of_mvpoly_poly_lem_274.1, matrix_linear_eventually_lem_170 r matrixLinearDef_936, r.mem R g₀, matrix_linear_eventually_lem_170 r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (matrix_linear_eq_lem_7804 W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (matrix_linear_eq_lem_7804 W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (matrix_linear_eq_lem_7804 W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (matrix_linear_eq_lem_8648 W r Y R).1 fd, (V ν.d).2,
    (V _).le (matrix_linear_eq_lem_4508 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_10796 S matrix_linear_eq_lem_7804 r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (abs_eq_lem_572 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_10796 S matrix_linear_eq_lem_7804 r) j).2,
    (matrix_linear_eq_lem_772 S matrix_linear_eq_lem_7804 r).le (V _) ok.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.1, (V _).le (matrix_linear_eq_lem_4508 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_772 S matrix_linear_eq_lem_7804 r) (V _)) ok.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2,
    (eventually_all_finite c).2 fun j k => (matrix_linear_eq_lem_13162 matrix_linear_eq_lem_7804 r (matrix_linear_eq_lem_4508 matrix_linear_eq_lem_7804 r (V _) (submodule_abs_eq_lem_10 S matrix_linear_eq_lem_7804 r n a)) _).le
      (matrix_linear_eq_lem_4508 matrix_linear_eq_lem_7804 r (V j) (submodule_abs_eq_lem_10 S matrix_linear_eq_lem_7804 r n a)) (matrixLinearDef_580.artin_galois_exists_of_submodule_lem j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (submodule_abs_eq_lem_10 S matrix_linear_eq_lem_7804 r n a).2]
    with p h1 h2 h3 h4 sumDef_290 ul complexAnalyticDef_138 coreArithmeticDef_2634 h_step_hyp_5022 witt_subspace_eq_lem_2366 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 v6 h_step_hyp_39770 h_step_hyp_6034 h_eq_hyp_2184 _ _ _ _ _ _
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (PolynomialRingsNs1156 (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := val_iff_lem_400 x
    rw [submodule_prod_eventually_lem, mvpoly_poly_eq_lem_1986.2]; exact congrArg _ (S.φ.commutes x)
  let S' : ArtinGaloisNs818 ν (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) (PolynomialRingsNs1156 (W R p)) := ⟨matrixLinearDef_666 _ ∘ S.t, matrixLinearDef_666 _ ∘ S.y, matrixLinearDef_666 _ ∘ S.x, matrixLinearDef_666 _ ∘ S.m, ⟨β, cm⟩, matrixLinearDef_666 _ S.lam,
    ⟨⟨fun g => matrixLinearDef_180 β (g / matrixLinearDef_666 _ (matrix_linear_eq_lem_128 D (S.φ ∘ S.z))), fun x y => by rw [add_div, matrix_linear_eq_lem_13606]⟩, fun x g => by
      show matrixLinearDef_180 β (x • g / _) = x • matrixLinearDef_180 β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← artin_galois_eq_lem_9718, cm]⟩⟩
  have d : ConvexMeasureNs1340 W S p S' := ⟨rfl, rfl, mvpoly_poly_eq_lem_1986.2, ⟨rfl, ul⟩, fun g m => by
    show matrixLinearDef_180 β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← matrix_linear_exists_lem_1198 sumDef_290, ← matrix_linear_mem_lem_1366 m (val_ne_zero_lem_26 sumDef_290), (polynomial_rings_eq_lem_4406 _ (mul_mem m (val_ne_zero_lem_26 sumDef_290))).2]⟩
  have e2 : Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) ∘ S'.t) S'.y = matrixLinearDef_666 _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [submodule_prod_eventually_lem _, rfl]
  have matrix_linear_eq_lem_9940 : S'.z = matrixLinearDef_666 _ ∘ S.z := by rw [ArtinGaloisNs818.z, e2]; exact funext fun i => submodule_prod_eventually_lem _
  have h_step_hyp_43616 : matrix_linear_eq_lem_128 D' (S'.φ ∘ S'.z) = matrixLinearDef_666 _ (matrix_linear_eq_lem_128 D (S.φ ∘ S.z)) := by
    rw [matrix_linear_eq_lem_128, matrix_linear_eq_lem_128, matrix_det_eq_lem_374 (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (witt_subspace_eq_lem_2366 j)).1, matrix_linear_eq_lem_9940]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (witt_subspace_eq_lem_2366 j)).2)
  have mvpoly_poly_le_of_submodule_lem := fun U x => ((matrix_linear_eq_lem_7804 W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨tower ok.tow.1, tower ok.tow.2.1, tower ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨linear_recurrence_eq_lem_844, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => complexAnalyticDef_138 ?_, matrix_linear_le_lem_1238 S' d, primeSpectrumIdealPrimeDef_4 S' d⟩,
    ⟨matrixLinearDef_580.le, fun j k => v6 j k S' d, matrixLinearDef_666 _ Δ, ?_, h_step_hyp_5022, fun g m => ?_⟩, rfl, rfl, rfl, h_eq_hyp_2184 S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [matrix_linear_eq_lem_9940]; exact f'
  · rw [h_step_hyp_43616]; exact sumDef_290
  · rw [h_step_hyp_43616]; rfl
  · rw [d.x, Set.range_comp (matrixLinearDef_666 _), ← linear_recurrence_eq_lem_486.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← matrix_linear_mem_lem_1402]; exact submodule_le_lem_6 (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, submodule_prod_eventually_lem]; exact submodule_le_lem_6 (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact linear_recurrence_eq_lem_500.2 ok.top
  · show span _ (Set.range (matrixLinearDef_666 _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← linear_recurrence_eq_lem_320.1, ok.bas.2.1, core_arithmetic_eq_lem_14748]
  · exact (v1 S' d).ge (submodule_le_lem_6 (ok.bas.2.2 l))
  · obtain ⟨g, m1, log_sum_prod_exists_lem, rfl⟩ := mvpoly_poly_le_of_submodule_lem _ _ (((v3 j k).1 S' d).le m)
    rw [(linear_recurrence_eq_lem_372.2 g log_sum_prod_exists_lem).2, submodule_prod_eventually_lem]
    exact ((v3 j k).2 S' d).ge (submodule_le_lem_6 (ok.int.2 j k g m1))
  · rw [← d.τ _ coreArithmeticDef_2634, z, LinearMap.zero_apply]
  · exact (h_step_hyp_39770 S' d).ge (submodule_le_lem_6 d1)
  · obtain ⟨g, m1, log_sum_prod_exists_lem, rfl⟩ := mvpoly_poly_le_of_submodule_lem _ _ ((h_eq_hyp_2184 S' d).le m)
    rw [← matrix_linear_mem_lem_1366 (val_ne_zero_lem_68 h_step_hyp_5022) log_sum_prod_exists_lem]
    exact (h_step_hyp_6034 S' d).ge (submodule_le_lem_6 (d3 g m1))
end MatrixLinearNs2160.MatrixLinearNs2412
