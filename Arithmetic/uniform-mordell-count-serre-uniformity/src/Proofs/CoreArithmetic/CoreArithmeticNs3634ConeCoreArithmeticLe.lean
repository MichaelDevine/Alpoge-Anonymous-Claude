module

public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}

theorem core_arithmetic_le_of_closed_lem (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 z' u) :
    norm_integral_eq_of_measurable_lem (proj 𝒦 z) ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := convex_measure_le_of_closed_lem h hc z
  have h₁ := (convex_measure_le_of_closed_lem h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (abs_le_lem_606 (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [convex_measure_eq_zero_lem_728 (proj 𝒦 z')]

theorem core_arithmetic_eq_of_closed_lem_2 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, tensorLiouvilleDef_126 z v ≤ tensorLiouvilleDef_126 u v)
    (e' : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 z u) : proj 𝒦 z = u := by
  have short := core_arithmetic_le_of_closed_lem h hc e
  rw [convex_measure_mem_lem_500 (h.convex_measure_eq_of_closed_lem hc) hu] at short
  have sum_ne_zero_of_abs_lem := (convex_measure_le_of_closed_lem h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem core_arithmetic_eq_of_closed_lem (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_integral_eq_of_measurable_lem z ^ 2 = norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [abs_le_lem_16, (convex_measure_le_of_closed_lem h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction convexMeasureDef_312 X] [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X] {Δ : Type}

def convexMeasureDef_714 (Z : towerBound → Δ) (J : Finset CombinatoricsGraphNs16) : Subgroup convexMeasureDef_312 :=
  artin_galois_exists_of_submodule_lem (Setoid.ker Z) ⊓ (convexMeasureDef_252 J).subgroupOf (SchemesCurvesNs400 CombinatoricsGraphNs16)

theorem core_arithmetic_iff_lem_602 {Z : towerBound → Δ} {J : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312} : g ∈ convexMeasureDef_714 Z J ↔ convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 J :=
  and_congr convex_measure_iff_lem_130.symm Iff.rfl

theorem convex_measure_eq_lem_994 (Z : towerBound → Δ) (J : Finset CombinatoricsGraphNs16) : Finite (convexMeasureDef_714 Z J) :=
  haveI := convex_measure_eq_lem_6522 J
  Finite.of_injective (fun g : convexMeasureDef_714 Z J => (⟨g.1.1, g.2.2⟩ : convexMeasureDef_252 J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : convexMeasureDef_252 J => s.1) e))

theorem core_arithmetic_mem_of_disjoint_lem {I I₀ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₀) {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16))
    {y : X} (hy : ConvexMeasureConeNs26 I y) {A : Set X} (hA : ConvexMeasureNs650 A)
    (h : ∀ (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    absDef_484 Z y ∈ A := by
  let F : Finset CombinatoricsGraphNs16 → Set X := fun J => {v | ∀ g ∈ convexMeasureDef_714 Z (J \ I₀), g • v = v}
  have cc : ∀ J, ConvexMeasureNs650 (F J) := fun J => (closed_abs_mem_lem_4 _).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 _).2
  have anti : Antitone F := fun J J' matrix_eq_zero_lem_168 v core_arithmetic_eq_lem_15176 g hg =>
    core_arithmetic_eq_lem_15176 g (core_arithmetic_iff_lem_602.2 ((core_arithmetic_iff_lem_602.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff matrix_eq_zero_lem_168 le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun core_arithmetic_eq_lem_15176 g J hg r matrix_eq_zero_lem_168 => Set.mem_iInter.1 core_arithmetic_eq_lem_15176 J g (core_arithmetic_iff_lem_602.2 ⟨hg, ?_⟩),
      fun core_arithmetic_eq_lem_15176 => Set.mem_iInter.2 fun J g hg =>
        core_arithmetic_eq_lem_15176 g _ (core_arithmetic_iff_lem_602.1 hg).1 (core_arithmetic_iff_lem_602.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint matrix_eq_zero_lem_168]
  have lim := tendsto_eq_lem_24 cc anti ⟨0, Set.mem_iInter.2 fun J g _ => convex_measure_eq_zero_lem_972 g⟩ y
  rw [inter, disjoint_abs_eq_lem_2 hd IsConvexMeasureExistsPred82 hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := convex_measure_eq_lem_994 Z (J \ I₀)
  let _ := Fintype.ofFinite (convexMeasureDef_714 Z (J \ I₀))
  have : IsIsometricSMul (convexMeasureDef_714 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (convexMeasureDef_714 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun core_arithmetic_eq_lem_15176 g => core_arithmetic_eq_lem_15176 g.1 g.2, fun core_arithmetic_eq_lem_15176 g hg => core_arithmetic_eq_lem_15176 ⟨g, hg⟩⟩
  rw [fixed, ← card_eq_lem_222]
  refine core_arithmetic_mem_lem_402 _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (core_arithmetic_iff_lem_602.1 g.2).1 (core_arithmetic_iff_lem_602.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset CombinatoricsGraphNs16}

theorem core_arithmetic_eq_lem_4224 {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureNs352 W I y)
    (hy' : ConvexMeasureNs352 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (WittSubspaceNs122.core_arithmetic_le_lem_6 I).g⁻¹ • v = v := fun v => by rw [WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul]
  exact (convex_measure_eq_lem_6892 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem abs_le_lem_1110 {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureNs352 W I y) (u : W.M.F) :
    ConvexMeasureNs650 {w | ConvexMeasureNs352 W I w ∧ tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := closed_abs_eq_lem_14 (W := W) I
  have cont : Continuous fun w : W.M.F => tensorLiouvilleDef_126 (x ⊞₂ w) u :=
    cont_eq_lem_206.comp ((convex_measure_le_of_cont_lem_2.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.convex_measure_eq_of_closed_lem closed).convex w hw.1 w' hw'.1 t ht
  have polynomial_rings_eq_lem_2166 : x ⊞₂ polynomial_rings_eq_lem_2166 w w' t = polynomial_rings_eq_lem_2166 (x ⊞₂ w) (x ⊞₂ w') t := by
    refine convex_measure_eq_lem_4812 ht ?_ ?_
    · rw [core_arithmetic_eq_lem_4224 hN hx hw.1 mem, core_arithmetic_eq_lem_4224 hN hx hw.1 hw'.1, convex_measure_mem_lem_296 w w' ht]
    · rw [core_arithmetic_eq_lem_4224 hN hx mem hw'.1, core_arithmetic_eq_lem_4224 hN hx hw.1 hw'.1, convex_measure_eq_lem_434 w w' ht]
  have core_arithmetic_prop_lem_402 := cont_eq_lem_76 u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [polynomial_rings_eq_lem_2166, convex_measure_eq_lem_500 _ u, convex_measure_eq_lem_500 _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [convex_measure_eq_lem_500 _ u, convex_measure_eq_lem_500 _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem core_arithmetic_le_of_disjoint_lem_10 (hd : Disjoint I I') {Z' : towerBound → Δ} (hZ' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) {x y u : W.M.F}
    (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y)
    (hu : ∀ (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 (x ⊞₂ absDef_484 Z' y) u := by
  refine (core_arithmetic_mem_of_disjoint_lem hd.symm hZ' hy (abs_le_lem_1110 hN hx (hy.IsTensorLiouvilleLtPred hd) u) fun g J hg r matrix_eq_zero_lem_168 => ?_).2
  refine ⟨(hy.IsTensorLiouvilleLtPred hd).g r matrix_eq_zero_lem_168.symm, le_of_eq ?_⟩
  rw [← convex_measure_eq_lem_3466 g, convex_measure_eq_lem_3814, hx g J r matrix_eq_zero_lem_168.symm, hu g J hg r matrix_eq_zero_lem_168]

theorem core_arithmetic_eq_of_disjoint_lem_20 (hd : Disjoint I I') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y) :
    absDef_310 I (x ⊞₂ y) = x ⊞₂ absDef_564 y := by
  obtain ⟨cone, closed⟩ := closed_disjoint_abs_exists_lem (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := convex_measure_le_of_closed_lem closed_abs_eq_lem.1 closed_abs_eq_lem.2 y
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 x (absDef_564 y) = 0 := hN.convex_measure_eq_zero_lem_634 ⟨I, hx⟩ inv
  refine core_arithmetic_eq_of_closed_lem_2 cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · rw [← convex_measure_iff_lem_194 ()]
    exact core_arithmetic_le_of_disjoint_lem_10 hd (fun _ _ _ => rfl) hN hx hy fun g J _ r matrix_eq_zero_lem_168 => core_arithmetic_eq_lem_15176 g J r matrix_eq_zero_lem_168.symm
  · have h₁ := convex_measure_le_lem_3684 (x ⊞₂ y) x (absDef_564 y)
    have h₂ := convex_measure_le_lem_3684 x x y
    have h₃ := convex_measure_le_lem_3684 (absDef_564 y) x y
    rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_of_disjoint_lem_2 hd hN hx hy, convex_measure_eq_lem_500] at h₂
    rw [convex_measure_eq_lem_500 _ x, matrix_linear_eq_zero_lem_1342, convex_measure_eq_lem_500 _ y, convex_measure_eq_lem_500 (absDef_564 y)] at h₃
    rw [convex_measure_le_lem_3988, matrix_linear_eq_zero_lem_1342]
    change tensorLiouvilleDef_126 y (absDef_564 y) = norm_integral_eq_of_measurable_lem (absDef_564 y) ^ 2 at sq
    linarith

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
