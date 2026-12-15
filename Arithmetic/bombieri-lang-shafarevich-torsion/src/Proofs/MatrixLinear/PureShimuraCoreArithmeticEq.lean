import Proofs.MatrixLinear.PureShimuraLinIndepCard
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace WittSubspaceNs26
open PureShimura.L
variable {n : ℕ} {D : PolynomialRingsNs280} {U U' : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}

theorem core_arithmetic_eq_lem_24950 (γ δ : matrixLinearDef_768 n) (v : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction (γ * δ) v = arithmeticAction γ (arithmeticAction δ v) := by
  change artinGaloisDef_1108 ℝ (γ * δ) *ᵥ v = artinGaloisDef_1108 ℝ γ *ᵥ artinGaloisDef_1108 ℝ δ *ᵥ v
  rw [matrix_eq_lem_940, mulVec_mulVec]
theorem core_arithmetic_eq_lem_248 (v : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction 1 v = v := by
  change artinGaloisDef_1108 ℝ 1 *ᵥ v = v
  rw [matrix_eq_lem_1670, one_mulVec]
theorem matrix_linear_eq_lem_8040 (γ : matrixLinearDef_768 n) : (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ := by
  have : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ := by ext i j; simp [submoduleMatrixMatrixDef_2, submoduleDef_162]
  rw [this]; rfl
theorem polynomial_rings_mem_lem_546 (Γ : Subgroup (matrixLinearDef_768 n)) (S : Set (IsPolynomialRingsEqPred490 n ℝ)) : S ⊆ abelian_heights_le_lem_94 Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (core_arithmetic_eq_lem_248 v).symm⟩
theorem mvpoly_poly_val_exists_lem_10 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hx : x ∈ D.X) : arithmeticAction γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem matrix_mem_lem_114 (hx : x ∈ D.X) : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx
theorem matrix_eq_lem_522 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (A *ᵥ a) = submoduleMatrixMatrixDef_2 A *ᵥ matrix_linear_prop_of_prime_lem_26 a := by
  funext i; simp [matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, mulVec, dotProduct]
theorem matrix_linear_eq_of_matrix_lem_974 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ submoduleDef_248 a := by
  funext i; simp [submoduleDef_248, mulVec, dotProduct]
theorem matrix_eq_lem_2154 (a : IsPolynomialRingsEqPred490 D.n ℚ) : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a) = submoduleMatrixMatrixDef_2 (ad D.L ℚ a) := by
  ext p q; simp [ad, matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, Matrix.sum_apply]
theorem matrix_linear_mem_lem_958 (a b : IsPolynomialRingsEqPred490 D.n ℚ) : matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 b = ((a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct]
theorem matrix_linear_iff_lem_1258 {V : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n ℚ} (h : a ∈ V) : matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 V := Submodule.subset_span ⟨a, h, rfl⟩
theorem submodule_iff_lem_134 {V V' : MatrixLinearNs1520 n} (h : V ≤ V') : matrixLinearDef_666 V ≤ matrixLinearDef_666 V' := Submodule.span_mono (Set.image_mono h)
theorem submodule_mem_lem_98 {V : MatrixLinearNs1520 n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (matrix_linear_prop_of_prime_lem_26 a) ∈ W) {v : IsPolynomialRingsEqPred490 n ℝ} (core_arithmetic_eq_lem_15176 : v ∈ matrixLinearDef_666 V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) core_arithmetic_eq_lem_15176
theorem matrix_linear_mem_lem_2298 (h : D.ArtinGaloisNs1668 U y) {v : IsPolynomialRingsEqPred490 D.n ℝ} (core_arithmetic_eq_lem_15176 : v ∈ matrixLinearDef_666 U) : ad D.L ℝ y *ᵥ v ∈ matrixLinearDef_666 U :=
  submodule_mem_lem_98 (ad D.L ℝ y).mulVecLin _ h.2.2 core_arithmetic_eq_lem_15176
theorem submodule_mem_lem_222 (h : D.ArtinGaloisNs1668 U y) {v : IsPolynomialRingsEqPred490 D.n ℝ} (core_arithmetic_eq_lem_15176 : v ∈ matrixLinearDef_666 U) : matrixDef_210 D.L y *ᵥ v ∈ matrixLinearDef_666 U := by
  rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem core_arithmetic_eq_lem_15176 (Submodule.smul_mem _ _ (matrix_linear_mem_lem_2298 h (matrix_linear_mem_lem_2298 h core_arithmetic_eq_lem_15176)))
theorem abelian_heights_eq_lem_404 (h : D.ConvexMeasureNs1540 U y) : D.ArtinGaloisNs1668 U y := ⟨h.1, h.2.1, fun a ha => by
  rw [matrix_eq_lem_1910]
  exact neg_mem (submodule_mem_lem_98 (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, matrix_eq_lem_2154, ← matrix_eq_lem_522]; exact matrix_linear_iff_lem_1258 (h.2.1 a ha b hb)) h.2.2)⟩
theorem submodule_eq_zero_lem_40 (h : y ∈ D.X) : D.ArtinGaloisNs1668 ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 by funext i; simp [matrix_linear_prop_of_prime_lem_26], mulVec_zero]; exact zero_mem _⟩
theorem matrix_linear_mem_lem_1500 (h : y ∈ D.X) : y ∈ D.submoduleAbsDef U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem closed_eq_lem_28 (h : x - y ∈ matrixLinearDef_666 U) : D.submoduleAbsDef U x = D.submoduleAbsDef U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem closed_eq_lem_18 (h : IsClosed D.X) : IsClosed (D.submoduleAbsDef U y) :=
  h.inter ((matrixLinearDef_666 U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem matrix_linear_mem_lem_2632 (u v : IsPolynomialRingsEqPred490 D.n ℝ) : u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ v = -(u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ v) := by
  rw [PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem matrix_linear_eq_zero_lem_1240 (h : y ∈ D.X) : (D.exp_norm_exists_lem_6 y).PosDef := (matrix_mem_lem_114 h).2
theorem matrix_linear_eq_zero_lem_812 (h : D.ArtinGaloisNs1668 U y) {w : IsPolynomialRingsEqPred490 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (matrix_linear_eq_zero_lem_1240 h.1).dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 w) fun e => ne (funext fun i => by simpa [matrix_linear_prop_of_prime_lem_26] using congrFun e i)
  have z := submodule_mem_lem_98 (Matrix.toLinearMap₂' ℝ (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', matrix_linear_mem_lem_958, o a ha]; simp) (submodule_mem_lem_222 h (matrix_linear_iff_lem_1258 hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, matrix_linear_mem_lem_2632, z, neg_zero] at p
  exact p.false
theorem matrix_linear_eq_lem_7278 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) {N : ℕ} (d : D.SchemesCurvesNs30 U N) : D.SchemesCurvesNs30 (U.map (submoduleDef_162 γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, ?_⟩
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have e : (N : ℚ) • submoduleDef_248 a - submoduleDef_248 (γ.1 *ᵥ b) = artinGaloisDef_1108 ℚ γ *ᵥ ((N : ℚ) • submoduleDef_248 (γ⁻¹.1 *ᵥ a) - submoduleDef_248 b) := by
    rw [mulVec_sub, mulVec_smul, matrix_linear_eq_of_matrix_lem_974, matrix_linear_eq_of_matrix_lem_974, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
  rw [e, ← o v core_arithmetic_eq_lem_15176, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ artinGaloisDef_1108 ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, det_ne_zero_lem_166 h]
theorem mvpoly_poly_eq_lem_4 (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (o : D.ArtinGaloisNs1668 U y) :
    D.ArtinGaloisNs1668 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) ∧ arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) ∧
      D.finrankDef_12 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) = D.finrankDef_12 U y := by
  obtain ⟨a, b, c, -⟩ := complex_analytic_eq_lem_634 D D _ U y ((lv D 1).2 γ h) o
  rw [matrix_linear_eq_lem_8040] at a b c
  exact ⟨a, b, c⟩
theorem matrix_linear_mem_lem_124 {v : IsPolynomialRingsEqPred490 D.n ℝ} (core_arithmetic_eq_lem_15176 : v ∈ matrixLinearDef_666 U) : arithmeticAction γ v ∈ matrixLinearDef_666 (U.map (submoduleDef_162 γ).mulVecLin) := by
  rw [← matrix_linear_eq_lem_8040]
  exact submodule_mem_lem_98 (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← matrix_eq_lem_522]; exact matrix_linear_iff_lem_1258 ⟨a, ha, rfl⟩) core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_lem_5996 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (alg : ArtinGaloisStruct436) : F.IsAbsIffPred14 := by
  rintro D _ κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 b rfl
  have abs_lt_lem_58 : ∀ U y, D.ConvexMeasureNs1540 U y → IsAbsExistsPred6 D.L D.y₀ U = D.submoduleAbsDef U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.PolynomialRingsNs272 S ↔ ∃ U y, D.ConvexMeasureNs1540 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← abs_lt_lem_58 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [abs_lt_lem_58 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (core_arithmetic_le_lem_6338 D ⊥ p (submodule_eq_zero_lem_40 hp)).2.2.2.2.1
  have le : ∀ U, D.ConvexMeasureNs1540 U p → D.submoduleAbsDef (D.submoduleDef_14 p) p ⊆ D.submoduleAbsDef U p := fun U a v h => ⟨h.1, submodule_iff_lem_134 (V := D.submoduleDef_14 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.ConvexMeasureNs1540 U y → p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) p ∧
      arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef (U.map (submoduleDef_162 γ).mulVecLin) p ∧ D.finrankDef_12 (U.map (submoduleDef_162 γ).mulVecLin) p = D.finrankDef_12 U y := by
    rintro U y a ⟨γ, hγ, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨o, e⟩ := (val_fld_3436 D U y (abelian_heights_eq_lem_404 a)).1 v core_arithmetic_eq_lem_15176
    obtain ⟨c, d, f⟩ := mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, matrix_linear_mem_lem_124 (by simpa using add_mem core_arithmetic_eq_lem_15176.2 a.2.2)⟩, by rw [← d, closed_eq_lem_28 core_arithmetic_eq_lem_15176.2], f.trans e⟩
  have matrixLinearDef_510 := fun U y (a : D.ConvexMeasureNs1540 U y) => (alg D 3 κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y (abelian_heights_eq_lem_404 a)).2
  have polynomial_rings_mem_lem_312 : p ∈ D.matrixLinearDef_428 p := polynomial_rings_mem_lem_546 _ _ (matrix_linear_mem_lem_1500 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, polynomial_rings_mem_lem_312⟩, fun S h => ?_⟩, matrixLinearDef_510 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c core_arithmetic_eq_lem_15176)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (core_arithmetic_eq_lem_24950 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ polynomial_rings_mem_lem_312)
    exact ⟨_, c, f.trans ((matrixLinearDef_510 U y a).symm.trans ((congrArg _ e.symm).trans (matrixLinearDef_510 _ _ am))),
      matrix_linear_eq_lem_7278 (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3)) (((val_fld_3436 D _ p (abelian_heights_eq_lem_404 am)).2.1 U (abelian_heights_eq_lem_404 a) (le U a)).2 e.le)⟩
end WittSubspaceNs26

end PureShimura
