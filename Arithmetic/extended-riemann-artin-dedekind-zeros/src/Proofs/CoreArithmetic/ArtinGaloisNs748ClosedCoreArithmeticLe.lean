module
public import Proofs.ConvexMeasure.ArtinGaloisNs748ConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

section Closed

variable {T : Closed2} {Λ : T.Sub Unit} (h : CoreArithmeticValuesNs T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.ConvexMeasureNs1594 Γ')
  (f : Γ →* Γ')

private theorem core_arithmetic_le_lem_2064 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i) := by
      rw [CoreArithmeticNs170.Sub.submodule_le_lem_2]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.convex_measure_prop_of_matrix_lem_4 g (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [CoreArithmeticNs170.Sub.submodule_le_lem_2 Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem core_arithmetic_eq_lem_2932 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (core_arithmetic_le_lem_2064 a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.convex_measure_mem_lem_4 g h₀
  have hle := core_arithmetic_le_lem_2064 a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.convex_measure_iff_lem_10 g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.val_iff_lem g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem core_arithmetic_mem_lem_1200 {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.prop_fld_1106 Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι (convex_measure_mem_lem_88 h ι)
  exact core_arithmetic_eq_lem_2932 a g hΛ hg ι hP hP

def coreArithmeticDef_1380 (hf : ∀ g, a.app (f g) Λ = Λ) : (T.core_arithmetic_prop_lem_1400 Λ h).ConvexMeasureNs1594 Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => core_arithmetic_mem_lem_1200 h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  convex_measure_prop_of_matrix_lem_4 g := a.convex_measure_prop_of_matrix_lem_4 (f g)
  convex_measure_eq_lem_4092 g := a.convex_measure_eq_lem_4092 (f g)
  tensorPower g := a.tensorPower (f g)

private theorem core_arithmetic_eq_lem_4548 (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : CoreArithmeticValuesNs T Λ₀) : CoreArithmeticValuesNs T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.prop_fld_1106 Unit hL
  have ho : T.o.pow Unit = T.o := PlacedTensorLiouville.Closed2.matrix_mem_lem_262 T.o
  have hφ : T.tensorPower φ (T.o.pow Unit) ∈ T.C Unit := T.submodule_lt_lem_10 φ _ PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976
  have hφ' : T.tensorPower (-φ) (T.o.pow Unit) ∈ T.C Unit := T.submodule_lt_lem_10 (-φ) _ PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976
  refine ⟨a.convex_measure_mem_lem_458 g hL, φ, ?_, ?_⟩
  · have e := (a.val_iff_lem g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.convex_measure_mem_lem_80, ho] at e
    exact e
  · have e := (a.val_iff_lem g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.convex_measure_mem_lem_80, ho] at e
    exact e

private theorem core_arithmetic_prop_lem_154 (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : CoreArithmeticValuesNs T (a.app g Λ₀)) :
    CoreArithmeticValuesNs T Λ₀ := by
  have e := core_arithmetic_eq_lem_4548 a g⁻¹ h₀
  rwa [a.convex_measure_mem_lem_4 g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.ConvexMeasureNs1594 Γ)
  (AlgClosureLoc2 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ M)

private theorem core_arithmetic_eq_lem_1390 (g : Γ) (z : M.F) : (AlgClosureLoc2.convexMeasureDef_370 g z).matrix_linear_eq_lem_3254 = AlgClosureLoc2.convexMeasureDef_370 g z.matrix_linear_eq_lem_3254 := by
  have hm : (AlgClosureLoc2.convexMeasureDef_370 g z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := by
    unfold FilteredRingGrading.integrable_integral_eq_of_tendsto_lem
    rw [show (AlgClosureLoc2.convexMeasureDef_370 g z).schemes_curves_eq_lem_2 = z.schemes_curves_eq_lem_2 from ConvexMeasureNs826.convex_measure_eq_lem_1608 (AlgClosureLoc2.hom g) (AlgClosureLoc2.matrixLinearDef_900 g Unit) z]
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [hm]
  apply FilteredRingGrading.convex_measure_le_lem_124 dense_univ
  intro c _
  simp [FilteredRingGrading.convex_measure_eq_zero_lem_412, ConvexMeasureNs826.ConvexMeasureNs1594.convex_measure_eq_lem_1106]

private theorem core_arithmetic_eq_lem_8330 (h_step_hyp_40868 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.IsPolynomialRingsExistsPred102 S) = B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.hom g).app κ S))
    (g : Γ) {n : B.T.toConvexMeasureNs1682.X} (hn : CoreArithmeticValuesNs B.T n.pt.1) (hn' : CoreArithmeticValuesNs B.T (a.convexMeasureDef_598 g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    mvpoly_poly_eq_lem_4 hn' ((B.core_arithmetic_prop_lem_1400 (a.convexMeasureDef_598 g n).pt.1 hn').norm_iff_lem.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y)) =
      a.convexMeasureDef_598 g (mvpoly_poly_eq_lem_4 hn ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn).norm_iff_lem.val_fld_6074 y)) := by
  set v₁ := (B.core_arithmetic_prop_lem_1400 n.pt.1 hn).norm_iff_lem with hv₁
  set v₂ := (B.core_arithmetic_prop_lem_1400 (a.convexMeasureDef_598 g n).pt.1 hn').norm_iff_lem with hv₂
  have hfy : (Set.range (AlgClosureLoc2.convexMeasureDef_370 g y).step).Finite := by
    have e : (AlgClosureLoc2.convexMeasureDef_370 g y).step = (AlgClosureLoc2.hom g).app Unit ∘ y.step := funext fun c => AlgClosureLoc2.convex_measure_eq_lem_1106 g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.prop_fld_572 y hy
  have l₂ := v₂.prop_fld_572 (AlgClosureLoc2.convexMeasureDef_370 g y) hfy
  have hmem : ∀ β : ℝ, B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn (B.IsPolynomialRingsExistsPred102 (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.submodule_lt_lem_10 (-β) _ (v₁.pure (y.step β)).1
  have h_closed_hyp_32 : ∀ β : ℝ, B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn' (B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.hom g).app Unit (y.step β)))) =
      a.app g (B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn (B.IsPolynomialRingsExistsPred102 (y.step β)))) := by
    intro β
    have hX := (B.prop_fld_224 (y.step β)).1
    have hX' := (B.prop_fld_224 ((AlgClosureLoc2.hom g).app Unit (y.step β))).1
    set E := max (IsMvpolyPolyCardExistsPred10 hn) (IsMvpolyPolyCardExistsPred10 hn')
    rw [← convex_measure_eq_lem_6616 hn hX (le_max_left _ _), ← convex_measure_eq_lem_6616 hn' hX' (le_max_right _ _), ← h_step_hyp_40868,
      PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
    have hXC : B.IsPolynomialRingsExistsPred102 (y.step β) ∈ B.T.C Unit := hX.1
    have h_step_hyp_22614 : B.T.tensorPower (-E) (B.IsPolynomialRingsExistsPred102 (y.step β)) ∈ B.T.C Unit := B.T.submodule_lt_lem_10 (-E) _ hXC
    have prop_fld_2238 : n.pt.1 ∈ B.T.C Unit := B.T.prop_fld_1106 Unit n.pt.2
    rw [a.tensorPower g (-β) _ ((B.T.C Unit).inf_mem prop_fld_2238 h_step_hyp_22614), a.convex_measure_prop_lem_8 g prop_fld_2238 h_step_hyp_22614, a.tensorPower g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.val_fld_6074 y).pt.1 ∈ B.T.C Unit := B.T.prop_fld_1106 Unit (v₁.val_fld_6074 y).pt.2
  have hℓ₂ : (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y)).pt.1 ∈ B.T.C Unit := B.T.prop_fld_1106 Unit (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y)).pt.2
  apply Chain2.ext
  apply Subtype.ext
  change (mvpoly_poly_eq_lem_4 hn' (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y))).pt.1 = a.app g (mvpoly_poly_eq_lem_4 hn (v₁.val_fld_6074 y)).pt.1
  have e₁ : (mvpoly_poly_eq_lem_4 hn' (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y))).pt.1 = (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y)).pt.1 := convex_measure_eq_lem_2320 hn' _
  have e₂ : (mvpoly_poly_eq_lem_4 hn (v₁.val_fld_6074 y)).pt.1 = (v₁.val_fld_6074 y).pt.1 := convex_measure_eq_lem_2320 hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn' (B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.convexMeasureDef_370 g y).step β))) ≤ _
    rw [ConvexMeasureNs826.ConvexMeasureNs1594.convex_measure_eq_lem_1106, h_closed_hyp_32 β]
    exact (a.val_iff_lem g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have mvpoly_poly_ideal_exists_lem_42 : (v₁.val_fld_6074 y).pt.1 ≤ a.app g⁻¹ (v₂.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn (B.IsPolynomialRingsExistsPred102 (y.step β))) ≤ _
      rw [← a.convex_measure_mem_lem_4 g (hmem β)]
      apply (a.val_iff_lem g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← h_closed_hyp_32 β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.tensorPower (-β) (IsConvexMeasureLePred106 hn' (B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.convexMeasureDef_370 g y).step β))) ≤ _ at hβ
      rwa [ConvexMeasureNs826.ConvexMeasureNs1594.convex_measure_eq_lem_1106] at hβ
    have e := (a.val_iff_lem g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr mvpoly_poly_ideal_exists_lem_42
    rwa [a.convex_measure_iff_lem_10 g hℓ₂] at e

theorem core_arithmetic_eq_lem_19570 (h_step_hyp_40868 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.IsPolynomialRingsExistsPred102 S) = B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.hom g).app κ S))
    (g : Γ) (n : B.T.toConvexMeasureNs1682.X) (z : M.F) : a.convexMeasureDef_598 g (convex_measure_eq_lem_4730 B n z) = convex_measure_eq_lem_4730 B (a.convexMeasureDef_598 g n) (AlgClosureLoc2.convexMeasureDef_370 g z) := by
  by_cases hn : CoreArithmeticValuesNs B.T n.pt.1
  · have hn' : CoreArithmeticValuesNs B.T (a.convexMeasureDef_598 g n).pt.1 := core_arithmetic_eq_lem_4548 a g hn
    rw [convex_measure_eq_lem_730 hn, convex_measure_eq_lem_730 hn']
    have h_eq_hyp_1016 : Isometry (AlgClosureLoc2.convexMeasureDef_370 g) := ConvexMeasureNs826.convex_measure_eq_lem_3730 (AlgClosureLoc2.hom g) (AlgClosureLoc2.matrixLinearDef_900 g Unit)
    have core_arithmetic_eq_lem_7230 : (fun y => mvpoly_poly_eq_lem_4 hn' ((B.core_arithmetic_prop_lem_1400 (a.convexMeasureDef_598 g n).pt.1 hn').norm_iff_lem.val_fld_6074 (AlgClosureLoc2.convexMeasureDef_370 g y))) =
        fun y => a.convexMeasureDef_598 g (mvpoly_poly_eq_lem_4 hn ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn).norm_iff_lem.val_fld_6074 y)) :=
      Continuous.ext_on FilteredRingGrading.abs_eq_lem_1412
        ((mvpoly_poly_eq_lem_4 hn').continuous.comp ((B.core_arithmetic_prop_lem_1400 (a.convexMeasureDef_598 g n).pt.1 hn').norm_iff_lem.cont_fld.comp h_eq_hyp_1016.continuous))
        ((a.convex_measure_eq_lem_5640 g).continuous.comp ((mvpoly_poly_eq_lem_4 hn).continuous.comp (B.core_arithmetic_prop_lem_1400 n.pt.1 hn).norm_iff_lem.cont_fld))
        (fun y hy => core_arithmetic_eq_lem_8330 B a AlgClosureLoc2 h_step_hyp_40868 g hn hn' y hy)
    unfold Place.nu_2
    rw [core_arithmetic_eq_lem_1390 AlgClosureLoc2 g z]
    exact (congrFun core_arithmetic_eq_lem_7230 z.matrix_linear_eq_lem_3254).symm
  · have hn' : ¬ CoreArithmeticValuesNs B.T (a.convexMeasureDef_598 g n).pt.1 := fun h' =>
      hn (core_arithmetic_prop_lem_154 a g (B.T.prop_fld_1106 Unit n.pt.2) h')
    unfold convex_measure_eq_lem_4730
    rw [dif_neg hn, dif_neg hn']

end Block

end ArtinDedekindLSeries.ArtinGaloisNs748
