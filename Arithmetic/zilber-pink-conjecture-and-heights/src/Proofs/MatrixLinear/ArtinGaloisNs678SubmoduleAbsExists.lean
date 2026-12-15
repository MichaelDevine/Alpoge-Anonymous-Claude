import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.MatrixLinear.GEuclideanPlaneR2
import Proofs.AbelianHeights.ArtinGaloisNs678AbelianHeights730
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem submodule_abs_exists_lem_42 {A : AbelianHeightsNs14 (g + r) ℚ} (h : IsTensorLiouvilleExistsPred10 A) :
    A ∈ Submodule.span ℚ {x | IsTensorLiouvilleExistsPred10 x ∧ ∃ B : AbelianHeightsNs14 (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ combinatoricsGraphDef_32 B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : AbelianHeightsNs14 (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have abelianHeightsDef_260 : PolynomialRingsNs660 (combinatoricsGraphDef_32 W) := by
    ext (i | i) (j | j) <;> simp [W, combinatoricsGraphDef_32, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have complexAnalyticDef_38 : ∀ j, combinatoricsGraphDef_32 W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, combinatoricsGraphDef_32, low, diagonal_map]
  have complexAnalyticDef_128 : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have CombinatoricsGraphNs80 := J_squared (Fin (g + r)) ℚ
  have matrixLinearDef_888 : combinatoricsGraphDef_32 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • combinatoricsGraphDef_32 W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left abelianHeightsDef_260]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, complexAnalyticDef_38, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • combinatoricsGraphDef_32 W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, CombinatoricsGraphNs80, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨abelianHeightsDef_260, 1, fun j => by rw [complexAnalyticDef_38, one_smul]⟩, W, complexAnalyticDef_128, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold PolynomialRingsNs660
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, CombinatoricsGraphNs80, ← mul_assoc, CombinatoricsGraphNs80]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : AbelianHeightsNs14 (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : AbelianHeightsNs14 (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : AbelianHeightsNs14 (g + r) ℤ) a b), k p q, k q p]
  · rw [show combinatoricsGraphDef_32 (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = combinatoricsGraphDef_32 (J (Fin (g + r)) ℤ) *
      combinatoricsGraphDef_32 (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), matrixLinearDef_888]
    congr 1
    ext x y
    simp [combinatoricsGraphDef_32, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open OptimalSubvarieties.MatrixLinearNs1842.G in
theorem matrix_exists_lem_154 (l : coreArithmeticDef_1042) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), MatrixLinearNs466 𝔥 2 ∧ (∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 T T)) ∧
    ∀ S ∈ absDef_574 g r, ∀ S' ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 S S') → S' ∈ OptimalSubvarieties.submoduleAbsDef ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.val_fld_3830 g r).2.1
  let d : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => mvpoly_poly_eq_lem_12 fun _ => a, fun a b => matrix_linear_eq_lem_8482 fun s t => by simp only [matrix_linear_eq_lem_12376, matrix_linear_eq_lem_1220]; split_ifs <;> simp⟩,
      fun c a => matrix_linear_eq_lem_8482 fun s t => by simp only [matrix_linear_eq_zero_lem_876, matrix_linear_eq_lem_1220]; split_ifs <;> simp⟩
  have matrixLinearDef_510 : ∀ a b, d (a * b) = d a * d b := fun a b => matrix_linear_eq_lem_8482 fun s t => by
    change artin_galois_le_lem_2234 s t (mvpoly_poly_eq_lem_12 fun _ => a * b) = artin_galois_le_lem_2234 s t ((mvpoly_poly_eq_lem_12 fun _ => a) * mvpoly_poly_eq_lem_12 fun _ => b)
    rw [matrix_linear_lt_lem_386, matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220]; split_ifs <;> simp
  have gb : ∀ {S S' : ArtinGaloisNs1088 (g + r)}, S ∈ absDef_574 g r → S' ∈ absDef_574 g r →
      zmodDef_96 S S' ∈ absDef_574 _ _ ∧ matrixLinearDef_1292 (zmodDef_96 S S') = mvpoly_poly_eq_lem_12 fun j => cond j (matrixLinearDef_1292 S') (matrixLinearDef_1292 S) := fun x y =>
    ⟨((l.val_fld_366 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.val_fld_366 _ r _ r).1 _ _).2.2 (((l.val_fld_366 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨matrixLinearDef_438 (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, matrixLinearDef_510, matrixLinearDef_510]⟩),
    ⟨1, matrix_linear_eq_lem_12654, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, mvpoly_poly_iff_lem_178.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', mvpoly_poly_iff_lem_178.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (submodule_abs_exists_lem_42 ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, mvpoly_poly_eq_lem_12 fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.EuclideanPlaneR2 g r).surjective x
      obtain ⟨y, rfl⟩ := (G.EuclideanPlaneR2 g r).surjective y
      have k : ∀ s t x y, |mvpoly_poly_eq_lem_12 (fun _ => B) (matrixLinearDef_166 s x) (matrixLinearDef_166 t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show mvpoly_poly_eq_lem_12 (fun _ => B) (matrixLinearDef_166 s x) (matrixLinearDef_166 t y) = _ from congrFun (congrFun (matrix_linear_eq_lem_1220 s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact matrix_linear_eq_lem_3138 _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.polynomial_rings_ne_zero_lem_164.1 ((p1 a).1 h)
    exact (G.polynomial_rings_ne_zero_lem_164 (g := g + g) (r := r + r)).2 ⟨c, matrix_linear_eq_lem_6046 (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, matrix_linear_eq_lem_3138 _ (map_zero f)]
    exact ⟨_, mvpoly_poly_iff_lem_178.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := mvpoly_poly_iff_lem_178.1 h.2.2 f
    rw [(gb hS hS').2, matrix_linear_eq_lem_3138 _ (map_zero f)] at e
    have k : ∀ s, (cond s (matrixLinearDef_1292 S') (matrixLinearDef_1292 S)).map f = a := fun s =>
      ((matrix_linear_eq_lem_1220 s s _).trans (if_pos rfl)).symm.trans ((congrArg (artin_galois_le_lem_2234 s s) e).trans ((matrix_linear_eq_lem_1220 s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (matrixLinearDef_1292 S').map f = a from k true, show (matrixLinearDef_1292 S).map f = a from k false, sub_self]
    exact zero_mem _
theorem matrix_linear_le_lem_894 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : IsMultiplicativeSpectrumPoint (g + r)) (X : ℝ), MatrixLinearNs1276 γ →
    N ≤ X → ∀ T ∈ absDef_574 g r, IsCoreArithmeticExistsPred424 𝔲 X T (arithmeticAction γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := matrix_exists_lem_154 l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.val_fld_366 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [core_arithmetic_eq_lem_248] at d2
  obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 (g := g + g) (r := r + r) ArtinGaloisNs516 δ 𝔥
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := matrix_linear_dvd_lem_14 ArtinGaloisNs516 l d1 val_lt_lem_128
  refine ⟨h_step_hyp_41076, 2, hX, d2 T hT T hT ▸ (witt_subspace_eq_lem_2272 _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := matrix_linear_eq_lem_3084 l hγ
  have m := polynomial_rings_mem_lem_578 ArtinGaloisNs516 l i h1
  have e := matrix_linear_eq_lem_4446 ArtinGaloisNs516 l i h1
  rw [inv_inv] at e
  generalize arithmeticAction γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((matrix_linear_dvd_lem_14 ArtinGaloisNs516 l (matrix_linear_eq_lem_3084 l d1) (artin_galois_eq_lem_822 δ val_lt_lem_128)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, matrix_linear_eq_lem_4446 ArtinGaloisNs516 l d1 (((l.val_fld_366 g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((matrix_linear_dvd_lem_14 ArtinGaloisNs516 l hγ (tensor_liouville_prop_lem_220 ArtinGaloisNs516 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (matrixLinearDef_1292 T₀)]
  exact add_mem (linear_recurrence_iff_lem_90 bot_le (hh T₀ h₀.1 S' m b).2) (linear_recurrence_iff_lem_90 le_sup_right h₀.2)
theorem matrix_linear_prop_of_card_lem_14 (g r M : ℕ) : ∃ (m : ℕ) (I : MatrixLinearNs1768 g r M m), m = 4 * (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : tensorLiouvilleDef_74 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (tensorLiouvilleDef_74 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem matrix_linear_le_lem_956 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
end
