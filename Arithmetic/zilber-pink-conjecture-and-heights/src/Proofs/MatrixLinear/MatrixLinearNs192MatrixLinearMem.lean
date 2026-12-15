import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix OptimalSubvarieties.ArtinGaloisNs2432 OptimalSubvarieties.LT.CoreArithmeticNs2556 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem matrix_linear_mem_lem_116 (A A' : AbelianHeightsNs14 (g₁ + r₁) ℚ) (B B' : AbelianHeightsNs14 (g + r) ℚ) : ⁅matrixLinearDef_806 A B, matrixLinearDef_806 A' B'⁆ = matrixLinearDef_806 ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12]; rfl
theorem matrix_linear_exists_lem_1470 (h4 : IsDetIffPred6) {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} (h : zmodDef_96 s T ∈ absDef_574 _ _)
    (P : AbelianHeightsNs14 (g₁ + r₁) ℚ → AbelianHeightsNs14 (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (mvpolyPolyIdealDef_138 : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (logSuppCoeffDef : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((matrixLinearDef_1292 s).map f) ((matrixLinearDef_1292 T).map f)) :
    ∀ Z ∈ submoduleDef_14 (zmodDef_96 s T), ∃ A B, P A B ∧ Z = matrixLinearDef_806 A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = matrixLinearDef_806 A B}
      zero_mem' := ⟨0, 0, p0, matrix_linear_eq_zero_lem_1142.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, matrix_abs_lt_lem_58 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, mvpolyPolyIdealDef_138 c _ _ a, matrix_abs_eq_zero_lem_8 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, matrix_linear_mem_lem_116 ..⟩ }
  have k : submoduleDef_14 (zmodDef_96 s T) ≤ 𝔥 := sInf_le (convex_measure_iff_lem_52.2 fun f => ⟨_, _, logSuppCoeffDef f, by
    rw [core_arithmetic_eq_lem_20520 h4 s T h, core_arithmetic_eq_lem_9640 _ f.map_zero]⟩)
  exact fun Z IsConvexMeasureExistsPred82 => k IsConvexMeasureExistsPred82

theorem matrix_linear_eq_lem_1068 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (A : AbelianHeightsNs14 (g₁ + r₁) ℂ) (B : AbelianHeightsNs14 (g + r) ℂ) :
    ev (zmodDef_96 s T) (matrixLinearDef_806 A B) = zmodDef_96 (ev s A) (ev T B) := by
  have h : -zmodDef_96 s T = zmodDef_96 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [core_arithmetic_eq_lem_14372, add_neg_cancel, add_neg_cancel, core_arithmetic_eq_lem_7782, fromBlocks_zero]; rfl)
  simp only [mvpoly_poly_eq_lem_994, h, core_arithmetic_eq_lem_1160, core_arithmetic_eq_lem_13836, core_arithmetic_eq_lem_14372]
theorem submodule_exists_lem_80 {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def IsIdealAbsExistsPred (g₁ r₁ g r : ℕ) : ArtinGaloisNs1088 (g₁ + r₁) × ArtinGaloisNs1088 (g + r) →ₗ[ℂ] ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r)) where
  toFun p := zmodDef_96 p.1 p.2
  map_add' p q := (core_arithmetic_eq_lem_14372 ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def submoduleAbsDef_2 (g₁ r₁ g r : ℕ) : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] ArtinGaloisNs1088 (g₁ + r₁) where
  toFun X := X.submatrix (fun i => convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) fun i => convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem matrix_linear_eq_lem_10718 (a : ArtinGaloisNs1088 (g₁ + r₁)) (b : ArtinGaloisNs1088 (g + r)) : submoduleAbsDef_2 g₁ r₁ g r (zmodDef_96 a b) = a := by
  ext i j
  show zmodDef_96 a b (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl j)) = a i j
  simp [zmodDef_96]

theorem matrix_linear_eq_lem_12450 (l : coreArithmeticDef_1042) : IsMatrixLinearExistsPred388 := by
  intro g₁ r₁ g r s hs T hT
  have h := (matrix_linear_iff_lem_672 s T).2 ⟨hs, hT⟩
  have ad := ((l.val_fld_3830 _ _).2.2 _ h).1
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := core_arithmetic_eq_lem_22472 l.val_fld_5166 _ s T ad
  refine ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ?_⟩
  have a := matrix_linear_exists_lem_1470 l.val_fld_5166 h (fun A _ => A ∈ submoduleDef_14 s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (convex_measure_iff_lem_52.1 ((l.val_fld_3830 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (zmodDef_96 s T) (toC (matrixLinearDef_806 A B)) = zmodDef_96 (ev s (toC A)) (ev T (toC B)) :=
    fun A B => matrix_linear_eq_lem_4702 A B ▸ matrix_linear_eq_lem_1068 s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, matrixLinearDef_806 A B ∈ submoduleDef_14 (zmodDef_96 s T)}
      zero_mem' := ⟨0, by rw [matrix_linear_eq_zero_lem_1142]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← matrix_abs_lt_lem_58]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← matrix_abs_eq_zero_lem_8]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← matrix_linear_mem_lem_116]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : submoduleDef_14 s ≤ 𝔥 := sInf_le (convex_measure_iff_lem_52.2 fun f => ⟨(matrixLinearDef_1292 T).map f, by
    rw [← core_arithmetic_eq_lem_9640 _ f.map_zero, ← core_arithmetic_eq_lem_20520 l.val_fld_5166 s T h]; exact convex_measure_iff_lem_52.1 ad.2.2 f⟩)
  have c : (submodule_abs_mem_lem_20 (submoduleDef_14 (zmodDef_96 s T)) (zmodDef_96 s T)).map (submoduleAbsDef_2 g₁ r₁ g r) = submodule_abs_mem_lem_20 (submoduleDef_14 s) s := by
    rw [submodule_abs_mem_lem_20, Submodule.map_span, submodule_abs_mem_lem_20]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, IsConvexMeasureExistsPred82, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z IsConvexMeasureExistsPred82
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (matrix_linear_eq_lem_10718 _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (matrix_linear_eq_lem_10718 _ _)⟩
  have d : submodule_abs_mem_lem_20 (submoduleDef_14 (zmodDef_96 s T)) (zmodDef_96 s T) ≤ LinearMap.range (IsIdealAbsExistsPred g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, IsConvexMeasureExistsPred82, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z IsConvexMeasureExistsPred82
    exact ⟨(_, _), (e A B).symm⟩)
  have := submodule_exists_lem_80 (submodule_abs_mem_lem_20 (submoduleDef_14 (zmodDef_96 s T)) (zmodDef_96 s T)) (submoduleAbsDef_2 g₁ r₁ g r) (IsIdealAbsExistsPred g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (submodule_abs_mem_lem_20 𝔨 T) (le_antisymm (fun X ⟨x1, core_arithmetic_le_lem_5742⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (matrix_linear_eq_lem_10718 u v).symm.trans core_arithmetic_le_lem_5742
      exact ⟨v, (linear_recurrence_eq_lem_320 v).2 x1, rfl⟩) (by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨(linear_recurrence_eq_lem_320 v).1 core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_10718 0 v⟩))
  rw [c] at this
  exact this

end OptimalSubvarieties.MatrixLinearNs192
