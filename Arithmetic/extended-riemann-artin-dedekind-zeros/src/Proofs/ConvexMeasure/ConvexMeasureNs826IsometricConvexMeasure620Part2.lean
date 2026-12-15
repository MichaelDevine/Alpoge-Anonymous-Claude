module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs826
open CoreArithmeticNs3666
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : ConvexMeasureNs826.{u} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {ι : Type} [Fintype ι]

theorem convex_measure_prop_lem_620 (h : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A) (A B : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  unfold ConvexMeasureNs2062.convexMeasureDef_34
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, h, h,
    convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]

theorem inj_eq_lem_120 (h : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A) :
    Function.Injective (φ.app ι) := fun A B e =>
  ConvexMeasureNs2062.convex_measure_eq_lem_270 (by rw [← convex_measure_prop_lem_620 φ h, e, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548])

theorem convex_measure_eq_lem_2530 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem convex_measure_prop_lem_232 {ψ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} {𝒰 : Set (M.Sub Unit)} (hgen : M.ConvexMeasureGenNs 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A)
    (hψ : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.core_arithmetic_eq_lem_4674, ψ.core_arithmetic_eq_lem_4674, ha]
    | comap t _ ha => rw [φ.matrix_fld_26, ψ.matrix_fld_26, ha]
  have hA : A ∈ M.ConvexMeasureGenNs 𝒰 ι := hgen ▸ Set.mem_univ A
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [convex_measure_prop_lem_620 φ hφ, hw hB, convex_measure_prop_lem_620 ψ hψ, ConvexMeasureNs2062.convex_measure_le_lem_2826 B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)

theorem convex_measure_eq_lem_2520 (x y : M.F) : tensorLiouvilleDef_126 (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_7356 φ h x y

theorem convex_measure_iff_lem_26 (x : M.F) : (matrix_linear_prop_lem_2170 φ h x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_1608]

theorem convex_measure_iff_lem_266 {x y : M.F} : FilteredRingGrading.ConvexMeasureShiftNs (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h y) ↔ FilteredRingGrading.ConvexMeasureShiftNs x y := by
  unfold FilteredRingGrading.ConvexMeasureShiftNs
  rw [← convex_measure_eq_lem_1150, ← convex_measure_eq_zero_lem_734 φ h]
  exact (convex_measure_eq_lem_3730 φ h).injective.eq_iff

private theorem matrix_linear_prop_lem_1100 (S : M.Sub Unit) : FilteredRingGrading.propIndicator (φ.app Unit S) = matrix_linear_prop_lem_2170 φ h (FilteredRingGrading.propIndicator S) :=
  by unfold matrix_linear_prop_lem_2170; rw [FilteredRingGrading.convex_measure_eq_lem_568]; rfl

theorem convex_measure_prop_lem_716 {n n' x : M.F} (o : FilteredRingGrading.ConvexMeasureShiftNs n n') (k : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    FilteredRingGrading.WittSubspacePointsNs4 (matrix_linear_prop_lem_2170 φ h n) (matrix_linear_prop_lem_2170 φ h n') (matrix_linear_prop_lem_2170 φ h x) := by
  intro a
  have matrixLinearDef_800 := k a
  unfold FilteredRingGrading.ConvexMeasureShiftNs2 at matrixLinearDef_800 ⊢
  rw [convex_measure_eq_lem_6416, matrix_linear_prop_lem_1100 φ h, convex_measure_eq_lem_2520, convex_measure_eq_lem_2520]
  exact matrixLinearDef_800

theorem convex_measure_eq_lem_1350 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, matrix_linear_prop_lem_2170 φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := inj_eq_lem_120 φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have core_arithmetic_eq_lem_15176 : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, h]
  have hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = PlacedTensorLiouville.mass_2 (N.Sub Unit) := by
    unfold PlacedTensorLiouville.mass_2
    rw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, ← h, TopHomClass.map_top]
  have hs : ConvexMeasureRingNs g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      integrable_eq_fld := by simp only [core_arithmetic_eq_lem_15176]; exact y.integrable_eq_fld
      integrable_eq_fld_6 := by simp only [core_arithmetic_eq_lem_15176, hm]; exact y.integrable_eq_fld_6 }
  exact ⟨FilteredRingGrading.convexMeasureDef_16 g hs, FilteredRingGrading.ext (funext fun a => by rw [convex_measure_eq_lem_6416]; exact hg a)⟩
end Isometric

section Gen
variable (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem convex_measure_iff_lem_228 (A : (M.gen 𝒰).Sub ι) : matrixLinearDef_900 (M := M) ((M.convexMeasureDef_748 𝒰).app ι A) = matrixLinearDef_900 A := rfl

theorem convex_measure_iff_lem_78 {A : M.Sub ι} :
    A ∈ Set.range ((M.convexMeasureDef_748 𝒰).app ι) ↔ A ∈ M.ConvexMeasureGenNs 𝒰 ι := by
  rw [convex_measure_exists_lem_136]

theorem convex_measure_exists_lem_152 {A : M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) : A ∈ M.ConvexMeasureGenNs 𝒰 ι := convex_measure_mem_lem_376 h

variable {M 𝒰}
theorem convex_measure_exists_lem_426 {N : ConvexMeasureNs826.{u} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B) : ∃ A, CoreArithmeticNs170.ConvexMeasureNs104 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.core_arithmetic_eq_lem_4674 t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.tensorLiouvilleDef_10 t, .comap t hA, φ.matrix_fld_26 t A⟩

theorem convex_measure_eq_lem_3176 {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.convexMeasureDef_748 𝒰).app Unit V = U) :
    (M.gen 𝒰).ConvexMeasureGenNs 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← convex_measure_eq_lem_7020 (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine ConvexMeasureGenNs.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (convex_measure_mem_lem_338.inj_exists_lem e) ▸ convex_measure_mem_lem_376 (.gen hV)
end Gen

end PlacedTensorLiouville.ConvexMeasureNs826
