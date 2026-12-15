module

public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2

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
  obtain ⟨hp, h₁, -⟩ := convex_measure_le_of_closed_lem h hc z
  obtain ⟨-, -, h₂', -⟩ := convex_measure_le_of_closed_lem h hc z'
  nlinarith [e _ hp, h₂' _ hp, convex_measure_eq_zero_lem_728 (proj 𝒦 z'),
    (le_abs_self _).trans (abs_le_lem_606 (proj 𝒦 z') (proj 𝒦 z))]

theorem core_arithmetic_eq_of_closed_lem_2 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, tensorLiouvilleDef_126 z v ≤ tensorLiouvilleDef_126 u v) (e' : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := convex_measure_le_of_closed_lem h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [abs_le_lem_16]; linarith [e _ hp, h₂ u hu, convex_measure_eq_lem_500 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem core_arithmetic_eq_of_closed_lem (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_integral_eq_of_measurable_lem z ^ 2 = norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [abs_le_lem_16]; linarith [(convex_measure_le_of_closed_lem h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction convexMeasureDef_312 X] [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X] {Δ : Type}

def convexMeasureDef_714 (Z : towerBound → Δ) (J : Finset CombinatoricsGraphNs16) : Subgroup convexMeasureDef_312 :=
  artin_galois_exists_of_submodule_lem (Setoid.ker Z) ⊓ (convexMeasureDef_252 J).subgroupOf (SchemesCurvesNs400 CombinatoricsGraphNs16)

theorem core_arithmetic_iff_lem_602 {Z : towerBound → Δ} {J : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312} :
    g ∈ convexMeasureDef_714 Z J ↔ convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 J := by
  rw [convexMeasureDef_714, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← convex_measure_iff_lem_130]; rfl

theorem convex_measure_eq_lem_994 (Z : towerBound → Δ) (J : Finset CombinatoricsGraphNs16) : Finite (convexMeasureDef_714 Z J) := by
  have := convex_measure_eq_lem_6522 J
  exact Finite.of_injective (fun g : convexMeasureDef_714 Z J => (⟨g.1.1, (core_arithmetic_iff_lem_602.1 g.2).2⟩ : convexMeasureDef_252 J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def convexMeasureDef_560 (Z : towerBound → Δ) (I₀ : Finset CombinatoricsGraphNs16) : Subgroup convexMeasureDef_312 where
  carrier := {g | ∃ J : Finset CombinatoricsGraphNs16, convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, h_lt_hyp_1028, h_step_hyp_36114, hgd⟩ ⟨J', h_le_hyp_14702, h_le_hyp_5754, h_nat_deg_le_hyp_12⟩ =>
    ⟨J ∪ J', show convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) = Z by rw [h_le_hyp_14702, h_lt_hyp_1028],
      (h_step_hyp_36114.mono Finset.subset_union_left).mul (h_le_hyp_5754.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, h_nat_deg_le_hyp_12⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.mvpoly_poly_eq_lem ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, h_lt_hyp_1028, h_step_hyp_36114, hgd⟩ => ⟨J,
    (congrArg (convex_measure_eq_lem_1760 g⁻¹) h_lt_hyp_1028).symm.trans (congrArg (convex_measure_eq_lem_1760 · Z) (inv_mul_cancel g)), h_step_hyp_36114.core_arithmetic_eq_lem_90, hgd⟩

private theorem abs_mem_lem_10 (H : Subgroup convexMeasureDef_312) {C : Set X} (hC : ConvexMeasureNs650 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : ConvexMeasureNs650 F := (closed_abs_mem_lem_4 (H : Set convexMeasureDef_312)).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 (H : Set convexMeasureDef_312)).2
  have hD : ConvexMeasureNs650 D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [convex_measure_eq_lem_5964 h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [convex_measure_eq_lem_1548 (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (abelian_heights_mem_of_submodule_lem_2 hF u) h hH]
  rw [← convex_measure_eq_lem_334 hF hfix
    (by simpa [convex_measure_mem_lem_500 hD hu] using (convex_measure_exists_lem_332 hD).dist_le_mul u (proj F u))]
  simpa using abelian_heights_mem_of_submodule_lem_2 hD (proj F u) 1 H.one_mem

theorem core_arithmetic_mem_of_disjoint_lem {I I₀ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₀) {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) {y : X} (hy : ConvexMeasureConeNs26 I y) {A : Set X} (hA : ConvexMeasureNs650 A)
    (h : ∀ (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    absDef_484 Z y ∈ A := by
  rw [← disjoint_abs_eq_lem_2 hd IsConvexMeasureExistsPred82 hy]
  convert abs_mem_lem_10 (convexMeasureDef_560 Z I₀) hA fun g ⟨J, h_lt_hyp_1028, h_step_hyp_36114, hgd⟩ => h g J h_lt_hyp_1028 h_step_hyp_36114 hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, h_lt_hyp_1028, h_step_hyp_36114, hgd⟩ => hz g J h_lt_hyp_1028 h_step_hyp_36114 hgd,
    fun hz g J h_lt_hyp_1028 h_step_hyp_36114 hgd => hz g ⟨J, h_lt_hyp_1028, h_step_hyp_36114, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset CombinatoricsGraphNs16}

theorem core_arithmetic_eq_lem_4224 {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureNs352 W I y)
    (hy' : ConvexMeasureNs352 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (convex_measure_eq_lem_6892 (B := ⟨1, I⟩) hN (by simpa [WittSubspaceNs122.ArtinGaloisNs2186] using hx) (by simpa [WittSubspaceNs122.MatrixLinearNs2764] using hy)
    (by simpa [WittSubspaceNs122.MatrixLinearNs2764] using hy')).1

theorem abs_le_lem_1110 {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureNs352 W I y)
    (u : W.M.F) : ConvexMeasureNs650 {w | ConvexMeasureNs352 W I w ∧ tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 (x ⊞₂ w) u} := by
  have hK := (closed_abs_eq_lem_14 (W := W) I).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_14 I).2
  refine ⟨(closed_abs_eq_lem_14 I).2.inter (isClosed_le continuous_const (cont_eq_lem_206.comp
    ((convex_measure_le_of_cont_lem_2.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ polynomial_rings_eq_lem_2166 w w' t = polynomial_rings_eq_lem_2166 (x ⊞₂ w) (x ⊞₂ w') t := convex_measure_eq_lem_4812 ht
    (by rw [core_arithmetic_eq_lem_4224 hN hx hw.1 hg, core_arithmetic_eq_lem_4224 hN hx hw.1 hw'.1, convex_measure_mem_lem_296 w w' ht])
    (by rw [core_arithmetic_eq_lem_4224 hN hx hg hw'.1, core_arithmetic_eq_lem_4224 hN hx hw.1 hw'.1, convex_measure_eq_lem_434 w w' ht])
  have := cont_eq_lem_76 u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [convex_measure_eq_lem_500 u (x ⊞₂ w), convex_measure_eq_lem_500 u (x ⊞₂ w'), convex_measure_eq_lem_500 u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem core_arithmetic_le_of_disjoint_lem_10 (hd : Disjoint I I') {Z' : towerBound → Δ} (hZ' : DependsOn Z' (I' : Set CombinatoricsGraphNs16))
    {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y)
    (hu : ∀ (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 (x ⊞₂ absDef_484 Z' y) u := by
  have hy' : ConvexMeasureNs352 W I y := hy.IsTensorLiouvilleLtPred hd
  refine (core_arithmetic_mem_of_disjoint_lem hd.symm hZ' hy (abs_le_lem_1110 hN hx hy' u) fun g J hg matrix_eq_zero_lem_168 hJI =>
    ⟨hy'.g matrix_eq_zero_lem_168 hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J matrix_eq_zero_lem_168 hJI.symm, ← hu g J hg matrix_eq_zero_lem_168 hJI, ← convex_measure_eq_lem_3814, convex_measure_eq_lem_3466]

theorem core_arithmetic_eq_of_disjoint_lem_20 (hd : Disjoint I I') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureConeNs26 I' y) : absDef_310 I (x ⊞₂ y) = x ⊞₂ absDef_564 y := by
  obtain ⟨hp, hyp, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := W.M.F)).1 closed_abs_eq_lem.2 y
  have hp' : ConvexMeasureConeNs26 ∅ (absDef_564 y) := fun g _ _ _ => hp g
  have h0 := convex_measure_eq_zero_of_disjoint_lem_2 (Finset.disjoint_empty_right I) hN hx hp'
  refine core_arithmetic_eq_of_closed_lem_2 (closed_disjoint_abs_exists_lem I).1 (closed_disjoint_abs_exists_lem I).2
    ((closed_disjoint_abs_exists_lem I).1.box _ hx _ fun g J matrix_eq_zero_lem_168 _ => hp g) (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · simpa [convex_measure_iff_lem_194] using core_arithmetic_le_of_disjoint_lem_10 (Z' := fun _ : towerBound => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ matrix_eq_zero_lem_168 hJI => core_arithmetic_eq_lem_15176 g J matrix_eq_zero_lem_168 hJI.symm
  · have := convex_measure_le_lem_3684 (x ⊞₂ absDef_564 y) x y; have := convex_measure_le_lem_3684 x x (absDef_564 y); have := convex_measure_le_lem_3684 y x (absDef_564 y)
    rw [convex_measure_le_lem_3988, h0, convex_measure_eq_lem_500 (x ⊞₂ absDef_564 y) x, convex_measure_eq_lem_500 (x ⊞₂ absDef_564 y) y,
      convex_measure_eq_lem_500 (x ⊞₂ y)] at *
    rw [convex_measure_eq_zero_lem_266, h0] at *
    linarith [convex_measure_eq_zero_of_disjoint_lem_2 hd hN hx hy, convex_measure_eq_lem_500 y x, show tensorLiouvilleDef_126 y (absDef_564 y) = norm_integral_eq_of_measurable_lem (absDef_564 y) ^ 2 from hyp]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
