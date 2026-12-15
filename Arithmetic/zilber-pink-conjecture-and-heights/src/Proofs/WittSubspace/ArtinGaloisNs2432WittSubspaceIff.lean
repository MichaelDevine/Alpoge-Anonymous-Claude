import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776
import Proofs.PolynomialRings.CArtinGaloisEqPart2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs2432
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.LT.CoreArithmeticNs2556
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem witt_subspace_iff_lem_60 (h4 : IsDetIffPred6) (𝔮 𝔟 val_fld_1926 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : val_fld_1926 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ val_fld_1926, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = matrixLinearDef_806 A A') ∧
      ∀ X, ConvexMeasureNs1540 𝔥 X ↔ ∃ T T', X = zmodDef_96 T T' ∧ ConvexMeasureNs1540 𝔮 T ∧ ConvexMeasureNs1540 val_fld_1926 T' ∧ T' ∈ submoduleAbsDef 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ val_fld_1926, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = matrixLinearDef_806 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, matrix_linear_eq_zero_lem_1142.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, rfl⟩
        exact ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, _, add_mem a2 polynomial_rings_eq_lem_4406, add_sub_add_comm A' B' A B ▸ add_mem a3 polynomial_rings_eq_lem_3516,
          fun j => by rw [add_mulVec, add_mulVec, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690], matrix_abs_lt_lem_58 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, val_fld_1926.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, polynomial_rings_le_lem_1128], matrix_abs_eq_zero_lem_8 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 mvpoly_poly_eq_lem_1986, _, val_fld_1926.lie_mem a2 polynomial_rings_eq_lem_4406, ?_,
          fun j => (z _ (hq a2) _ (hq polynomial_rings_eq_lem_4406) j).trans (z _ a1 _ mvpoly_poly_eq_lem_1986 j).symm, by
            rw [Ring.lie_def, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ polynomial_rings_eq_lem_3516) ((𝔟.mem_normalizer_iff _).1 (hn (hq polynomial_rings_eq_lem_4406)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, polynomial_rings_le_lem_1128⟩ : ∃ Y ∈ core_arithmetic_le_lem 𝔮, ∃ Y' ∈ core_arithmetic_le_lem val_fld_1926, Y' - Y ∈ core_arithmetic_le_lem 𝔟 ∧ matrixLinearDef_1292 X = matrixLinearDef_806 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ core_arithmetic_le_lem 𝔮, ∃ Y' ∈ core_arithmetic_le_lem val_fld_1926, Y' - Y ∈ core_arithmetic_le_lem 𝔟 ∧ M = matrixLinearDef_806 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, matrix_linear_eq_zero_lem_1142.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, matrix_linear_eq_lem_4702 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩
        exact ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, _, add_mem a2 polynomial_rings_eq_lem_4406, add_sub_add_comm A' B' A B ▸ add_mem a3 polynomial_rings_eq_lem_3516, matrix_abs_lt_lem_58 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (core_arithmetic_le_lem 𝔮).smul_mem c a1, _, (core_arithmetic_le_lem val_fld_1926).smul_mem c a2, smul_sub c A' A ▸ (core_arithmetic_le_lem 𝔟).smul_mem c a3, matrix_abs_eq_zero_lem_8 ..⟩
    obtain ⟨T, T', rfl⟩ := core_arithmetic_eq_lem_17920 h4 h.1 polynomial_rings_le_lem_1128
    obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_8598 ((core_arithmetic_eq_lem_20520 h4 T T' h.1).symm.trans polynomial_rings_le_lem_1128)
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrix_linear_iff_lem_672 T T').1 h.1
    exact ⟨T, T', rfl, ⟨mvpoly_poly_eq_lem_1986, hP, a1⟩, ⟨polynomial_rings_eq_lem_4406, fun A hA => hP A (hq hA), a2⟩, polynomial_rings_eq_lem_4406, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (matrix_linear_iff_lem_672 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, convex_measure_iff_lem_52.2 fun f => ⟨_, convex_measure_iff_lem_52.1 a1.2.2 f, _, convex_measure_iff_lem_52.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (matrixLinearDef_1292 T') (matrixLinearDef_1292 T) ▸ convex_measure_iff_lem_52.1 a3.2 f, fun j => ?_, by
        rw [core_arithmetic_eq_lem_20520 h4 T T' hm, core_arithmetic_eq_lem_9640 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, mvpoly_poly_eq_lem_1986, A', polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A mvpoly_poly_eq_lem_1986
      exact ⟨matrix_linear_iff_lem_270.2 ⟨c1, (hP A' (hq polynomial_rings_eq_lem_4406)).1⟩, c, (matrix_linear_iff_lem_36 c).2 ⟨c2, fun j => (polynomial_rings_exists_lem_690 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ absDef_574 g r, (matrixLinearDef_1292 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (convex_measure_iff_lem_120 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (convex_measure_iff_lem_120 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem witt_subspace_mem_of_submodule_lem_18 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def IsAbsExistsPred118 (γ : IsMultiplicativeSpectrumPoint G) (N : ℕ) (A : AbelianHeightsNs14 G ℚ) : Prop :=
  ∃ B : AbelianHeightsNs14 G ℤ, (∀ i j, |B i j| ≤ N) ∧ combinatoricsGraphDef_32 B = combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1
theorem artinGaloisDef_752 (γ : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := by
  rw [← OptimalSubvarieties.matrix_eq_lem_772, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem submodule_matrix_abs_mem_lem (γ : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
  rw [← OptimalSubvarieties.matrix_eq_lem_772, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem submodule_abs_mem_lem_56 {γ : IsMultiplicativeSpectrumPoint G} {𝔩 h_step_hyp_27536 : Lie G} {N : ℕ} (c : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) (h : MatrixLinearNs1724 h_step_hyp_27536.toSubmodule N) (A : AbelianHeightsNs14 G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | IsAbsExistsPred118 γ N A} := by
  have e : ∀ X, combinatoricsGraphDef_32 γ.1 * (combinatoricsGraphDef_32 γ⁻¹.1 * X * combinatoricsGraphDef_32 γ.1) * combinatoricsGraphDef_32 γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, submodule_matrix_abs_mem_lem, mul_one, ← mul_assoc, submodule_matrix_abs_mem_lem, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ h_step_hyp_27536.toSubmodule | ∃ B : AbelianHeightsNs14 G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      combinatoricsGraphDef_32 γ⁻¹.1 * X * combinatoricsGraphDef_32 γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | IsAbsExistsPred118 γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← OptimalSubvarieties.matrix_mem_lem_264, e]; exact x), B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← OptimalSubvarieties.matrix_mem_lem_264, mul_assoc, mul_assoc, artinGaloisDef_752, mul_one, ← mul_assoc, artinGaloisDef_752, one_mul] at this

theorem witt_subspace_prop_of_submodule_abs_lem (l : coreArithmeticDef_1042) {𝔮 𝔟 val_fld_1926 : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ)
    (hP : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) (hb : 𝔟 ≤ 𝔮) (hq : val_fld_1926 ≤ 𝔮)
    (h_iff_hyp_74 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ val_fld_1926, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = matrixLinearDef_806 A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (artin_galois_le_lem_2234 : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | IsAbsExistsPred118 γ R A})
    (sq : ∀ A ∈ val_fld_1926, A ∈ Submodule.span ℚ {A ∈ val_fld_1926 | IsAbsExistsPred118 γ R A}) : MatrixLinearNs466 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.val_fld_366 g r g r).2.1 γ γ hγ hγ
  have hα := ((l.val_fld_346 g r).2.2.1 γ hγ).1.2
  have hβ := ((l.val_fld_346 g r).2.2.1 _ (OptimalSubvarieties.matrix_linear_eq_lem_3084 l hγ)).1.2
  have e2 : combinatoricsGraphDef_32 δ.1 = matrixLinearDef_806 (combinatoricsGraphDef_32 γ.1) (combinatoricsGraphDef_32 γ.1) := by rw [e1]; exact core_arithmetic_eq_lem_9640 _ Int.cast_zero _ _
  have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_32 δ⁻¹.1 = matrixLinearDef_806 (combinatoricsGraphDef_32 γ⁻¹.1) (combinatoricsGraphDef_32 γ⁻¹.1) := by
    rw [OptimalSubvarieties.matrix_mem_lem_264 δ, e2]; exact Matrix.inv_eq_left_inv (by rw [core_arithmetic_eq_lem_15854, artinGaloisDef_752, matrix_linear_eq_lem_7930])
  have gen : ∀ A A', IsAbsExistsPred118 γ N A → IsAbsExistsPred118 γ N A' → IsAbsExistsPred118 δ N (matrixLinearDef_806 A A') := by
    rintro A A' ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ ⟨B', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
    refine ⟨matrixLinearDef_806 B B', fun x y => ?_, by
      rw [e2, matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, ← polynomial_rings_eq_lem_4406, ← polynomial_rings_exists_lem_690]; exact core_arithmetic_eq_lem_9640 _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g r g r).surjective x
    obtain ⟨v, rfl⟩ := (coreArithmeticDef_2812 g r g r).surjective y
    rw [core_arithmetic_eq_lem_15326]
    rcases u with u | u <;> rcases v with v | v
    exacts [mvpoly_poly_eq_lem_1986 u v, by simp, by simp, polynomial_rings_eq_lem_3516 u v]
  have up : ∀ A, IsAbsExistsPred118 γ R A → IsAbsExistsPred118 γ N A := fun A ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ => ⟨B, fun i j => (mvpoly_poly_eq_lem_1986 i j).trans (by exact_mod_cast h1), polynomial_rings_eq_lem_4406⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | IsAbsExistsPred118 δ N X}
  let d1 : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => matrixLinearDef_806 A A, fun _ _ => (matrix_abs_lt_lem_58 ..).symm⟩, fun _ _ => (matrix_abs_eq_zero_lem_8 ..).symm⟩
  let d2 : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => matrixLinearDef_806 A 0, fun _ _ => by rw [matrix_abs_lt_lem_58, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, matrix_abs_eq_zero_lem_8, smul_zero]⟩
  have linear_recurrence_eq_lem_486 : ∀ A ∈ val_fld_1926, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show matrixLinearDef_806 B B ∈ U from Submodule.subset_span ⟨(h_iff_hyp_74 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have linear_recurrence_eq_lem_476 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → IsAbsExistsPred118 γ N A → A ∈ U.comap d2 := fun A a z s =>
    show matrixLinearDef_806 A 0 ∈ U from Submodule.subset_span ⟨(h_iff_hyp_74 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [combinatoricsGraphDef_32]⟩⟩
  have linear_recurrence_eq_lem_500 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, IsAbsExistsPred118 γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => linear_recurrence_eq_lem_476 B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (artin_galois_le_lem_2234 A a)
    obtain ⟨B₀, matrix_linear_eq_lem_4104, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : artinGaloisDef_1040 (g + r) := .inl (Fin.natAdd g j)
    let φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((convex_measure_iff_lem_120 (combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine witt_subspace_mem_of_submodule_lem_18 φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ matrix_linear_eq_lem_4104, e, zero_smul])) ?_ (artin_galois_le_lem_2234 A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩
    refine linear_recurrence_eq_lem_476 _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ matrix_linear_eq_lem_4104))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ matrix_linear_eq_lem_4104, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (matrix_linear_eq_lem_12938 _ _)) (t _ _ (matrix_linear_eq_lem_12938 _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ combinatoricsGraphDef_634 k k).symm, ← c2, ← combinatoricsGraphDef_634]
    ext x y
    simp [combinatoricsGraphDef_32]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (h_iff_hyp_74 X).1 x
  rw [show matrixLinearDef_806 A A' = matrixLinearDef_806 A' A' - matrixLinearDef_806 (A' - A) 0 by rw [matrix_abs_lt_lem_12, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (linear_recurrence_eq_lem_486 A' a') (linear_recurrence_eq_lem_500 _ b fun j => by rw [sub_mulVec, z, sub_self])

end OptimalSubvarieties.ArtinGaloisNs2432

namespace ArtinGaloisNs298.S
open MatrixLinearNs2372 OptimalSubvarieties Matrix MvPolynomial
open OptimalSubvarieties.C (matrix_linear_eq_lem_3008)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

theorem weighted_homog_prop_of_mvpoly_poly_lem_56 {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem matrix_abs_le_of_card_lem_2 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (primeSpectrumIdealPrimeDef : IsMvpolyPolyExistsPred220) : IsMvpolyPolySubmoduleExistsPred8 := by
  intro g M lv r R scheme_eq_lem_284 𝔮 𝔟 val_fld_1926 val_fld_1400 γ a sl ha hγ hs
  have hR : ContainsSpecialLinear R := (lv.absProdDef_2.E 95).mono scheme_eq_lem_284.1
  have b := coreArithmeticDef_2492 g r M _ _ (artinGaloisDef_1108 g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := coreArithmeticDef_2492 (g + g) (r + r) M _ _ (artinGaloisDef_1108 (g + g) M (lv.convex_measure_eventually_lem_2.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, h_step_hyp_47594, h_iff_hyp_74⟩ := OptimalSubvarieties.ArtinGaloisNs2432.witt_subspace_iff_lem_60 l.val_fld_5166 𝔮 𝔟 val_fld_1926 ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_iff_hyp_74 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (mvpoly_poly_eq_lem_1986 g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs val_fld_1926 (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 le_rfl)
  have polynomial_rings_not_lem_24 : g + r + (g + r) ≤ E 10 R := CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (Le.add (.coreArithmeticDef_56 scheme_eq_lem_284.2) (.coreArithmeticDef_56 scheme_eq_lem_284.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := primeSpectrumIdealPrimeDef (g + g) M lv.convex_measure_eventually_lem_2 (r + r) (E 10 R) ⟨CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 scheme_eq_lem_284.1, by omega⟩ 𝔥 _ a₂
    (OptimalSubvarieties.ArtinGaloisNs2432.witt_subspace_prop_of_submodule_abs_lem l hγ ha.2.1 sl.le.1 sl.le.2.2.1 h_step_hyp_47594 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 10 R) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (n0.add n0)))
      (OptimalSubvarieties.ArtinGaloisNs2432.submodule_abs_mem_lem_56 c1 s1) (OptimalSubvarieties.ArtinGaloisNs2432.submodule_abs_mem_lem_56 c2 s2))
  clear n0
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at hμ p1 p2
  have IsMatrixLinearLePred76 := fun p p' => ((l.val_fld_366 g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := zmodDef_96 p p' ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 (g + g) (r + r) M) (OptimalSubvarieties.submoduleAbsDef 𝔥 (zmodDef_96 a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨witt_subspace_eq_lem_336, k, core_arithmetic_exists_lem_182⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, weighted_homog_prop_of_mvpoly_poly_lem_56 (by rw [Sum.elim_comp_map]; exact core_arithmetic_exists_lem_182)⟩
    rw [aeval_rename]
    exact witt_subspace_eq_lem_336 _ x h1 fun i => h2 _
  · rw [core_arithmetic_ne_zero_lem_70, Set.forall_mem_image, TensorLiouvilleUltraNs, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨IsMatrixLinearLePred76 p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_iff_hyp_74 z).1 (a₂.artin_galois_iff_lem_678.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → OptimalSubvarieties.co M p k * OptimalSubvarieties.co M p' k' = s * (OptimalSubvarieties.co M x k * OptimalSubvarieties.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', matrix_linear_eq_lem_9940⟩ := b.sep p' hp' y a2.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, matrix_linear_eq_lem_9940 ▸ a2, e2 ▸ matrix_linear_eq_lem_9940 ▸ a3⟩
  · rintro ⟨δ, hδ, δ', prop_fld_1140, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 prop_fld_1140).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (IsMatrixLinearLePred76 _ _ ⟨a1.1, a2.1⟩) _ (IsMatrixLinearLePred76 p p' ⟨hp, hp'⟩) (matrix_linear_eq_lem_3008 ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.artin_galois_iff_lem_678.2 ((h_iff_hyp_74 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end ArtinGaloisNs298.S
