import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_iff_lem_232 (h : y ∈ D.X) {a : IsPolynomialRingsEqPred490 D.n ℚ} : a ∈ D.cen (D.submoduleDef_14 y) ↔ CoreArithmeticNs3214 D y a := by
  refine ⟨fun e => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 e) y (matrix_linear_eq_lem_13516 h).2.2, fun e => matrix_linear_iff_lem_1120.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [matrix_linear_eq_lem_128, b, c, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ matrixLinearDef_666 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := matrix_linear_iff_lem_1258.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, show ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.submoduleDef_14 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [matrix_eq_lem_1910, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem matrix_linear_eq_lem_12402 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) : PolynomialRingsNs16 := by
  refine fun D => ⟨fun U t y x convexMeasureDef_126 le ne hx p => lt_of_le_of_ne (sInf_le ⟨(matrix_linear_eq_lem_13516 convexMeasureDef_126.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (matrix_linear_iff_lem_238.2 le hx.2) (matrix_linear_eq_lem_13516 convexMeasureDef_126.1.1).2.2
  · have c := matrix_linear_iff_lem_1120.1 ((matrix_linear_iff_lem_232 hx.1).2 (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _)))
    have k : ∀ w ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) :=
      matrix_linear_mem_of_submodule_lem_232 fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((val_fld_3346 D U y).2 convexMeasureDef_126).1 x hx).2 ⊥ (WittSubspaceNs26.submodule_eq_zero_lem_40 hx.1).2.1 fun w hw => ?_)
    have := matrix_linear_eq_lem_10982 hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (core_arithmetic_le_lem_6338 D _ y (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hy))).1
    exact ⟨N, _, matrix_linear_eq_lem_13516 hy, (matrix_linear_eq_lem_13516 hy).2.1, d⟩
  · have artinGaloisDef_260 := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ artinGaloisDef_260
    obtain ⟨c1, -, -, c2, -⟩ := complex_analytic_eq_lem_634 D D _ U y is (abelian_heights_eq_lem_404 a)
    rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 a.2.2⟩, ?_, WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.submoduleDef_14 y ≤ U := sInf_le a.2
    have e : matrixLinearDef_666 U ⊓ D.pp y = matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l))
      have := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (W := matrixLinearDef_666 (D.submoduleDef_14 y)) (fun z hz w hw => submodule_iff_lem_144 (b z hz w hw)) y a.2.2 _
        (matrix_linear_mem_of_submodule_lem_232 (abelian_heights_eq_lem_404 a).2.2 w hw.1)
      rw [matrix_linear_eq_lem_10982 hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, finrankDef_12, finrankDef_12, e]

theorem core_arithmetic_eq_lem_20128 {κ : Type} {a b : κ → ℂ} (h : ConvexMeasureNs1122 a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem matrix_linear_lt_lem_352 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : PolynomialRingsNs736 := by
  classical
  intro D C k y ⟨hy, matrix_linear_le_lem_842, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, C.SchemesCurvesNs244 (RingEquiv.refl ℂ) x (arithmeticAction γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have val_lt_lem_128 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.SchemesCurvesNs244 σ x x' v → ConvexMeasureNs1122 (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, matrix_linear_le_lem_842, hζ, fun i j => core_arithmetic_eq_lem_20128 ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (core_arithmetic_eq_lem_20128 (val_lt_lem_128 σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have ideal_zmod_eventually_lem : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero ideal_zmod_eventually_lem hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ ideal_zmod_eventually_lem]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (core_arithmetic_eq_lem_20128 (val_lt_lem_128 σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => polynomial_rings_le_lem_1128 (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
