module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGen
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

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
  change matrixLinearDef_900 (M := N) (φ.app ι A ⊔ φ.app ι B) - matrixLinearDef_900 (M := N) (φ.app ι A ⊓ φ.app ι B) = matrixLinearDef_900 (A ⊔ B) - matrixLinearDef_900 (A ⊓ B)
  rw [← φ.matrix_linear_eq_lem_1716, ← φ.matrix_linear_eq_lem_1646, h, h]

theorem inj_eq_lem_120 (h : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A) : Function.Injective (φ.app ι) :=
  fun A B e => ConvexMeasureNs2062.convex_measure_eq_lem_270 (L := M.Sub ι) (by rw [← convex_measure_prop_lem_620 φ h, e, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548])

theorem convex_measure_eq_lem_2530 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.matrix_linear_eq_lem_10190 _ A

theorem convex_measure_prop_lem_232 {ψ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} {𝒰 : Set (M.Sub Unit)} (hgen : M.ConvexMeasureGenNs 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A) (hψ : ∀ A : M.Sub ι, matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [convex_measure_prop_lem_620 φ hφ, φ.matrix_linear_eq_lem_8108 h hB, convex_measure_prop_lem_620 ψ hψ, ConvexMeasureNs2062.convex_measure_le_lem_2826 B] at det_eq_lem_342
  linarith

variable (h : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
theorem convex_measure_eq_lem_2520 (x y : M.F) : tensorLiouvilleDef_126 (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_5552 (convex_measure_eq_lem_3730 φ h) (convex_measure_eq_zero_lem_734 φ h) x y
theorem convex_measure_iff_lem_26 (x : M.F) : (matrix_linear_prop_lem_2170 φ h x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ x
theorem convex_measure_iff_lem_266 {x y : M.F} : FilteredRingGrading.ConvexMeasureShiftNs (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h y) ↔ FilteredRingGrading.ConvexMeasureShiftNs x y := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, FilteredRingGrading.ConvexMeasureShiftNs, ← convex_measure_eq_lem_1150, ← convex_measure_eq_zero_lem_734 φ h, (convex_measure_eq_lem_3730 φ h).injective.eq_iff]
theorem convex_measure_prop_lem_716 {n n' x : M.F} (o : FilteredRingGrading.ConvexMeasureShiftNs n n') (k : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    FilteredRingGrading.WittSubspacePointsNs4 (matrix_linear_prop_lem_2170 φ h n) (matrix_linear_prop_lem_2170 φ h n') (matrix_linear_prop_lem_2170 φ h x) := by
  rw [((convex_measure_iff_lem_266 φ h).2 o).polynomial_rings_iff_lem_330, convex_measure_eq_lem_2520, convex_measure_eq_lem_2520]
  exact (o.polynomial_rings_iff_lem_330 x).1 k

theorem convex_measure_eq_lem_1350 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, matrix_linear_prop_lem_2170 φ h x = y := by
  choose s hs using hy
  have inj := inj_eq_lem_120 φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.matrix_linear_eq_lem_1646, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have IsSumZmodLePred8 : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [convex_measure_eq_lem_1920, h, one_mul, le_refl]
  have h_step_hyp_56262 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, h]
  have sum_mem_lem_2074 : PlacedTensorLiouville.mass_2 (M.Sub Unit) = PlacedTensorLiouville.mass_2 (N.Sub Unit) := by
    rw [PlacedTensorLiouville.mass_2, PlacedTensorLiouville.mass_2, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, ← h, φ.matrix_linear_eq_lem_13016]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, FilteredRingGrading.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 (L' := N.Sub Unit) mono IsSumZmodLePred8 dir]
    simp only [hs]
  · rw [CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_8 (L' := N.Sub Unit) mono IsSumZmodLePred8 anti.directed_le, φ.matrix_linear_eq_lem_13016]
    simp only [hs]
    exact y.top
  · rw [CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 (L' := N.Sub Unit) mono IsSumZmodLePred8 anti.directed_ge, φ.matrix_linear_eq_lem_9968]
    simp only [hs]
    exact y.bot
  · simpa only [h_step_hyp_56262] using y.integrable_eq_fld
  · simpa only [h_step_hyp_56262, sum_mem_lem_2074] using y.integrable_eq_fld_6
end Isometric

section Gen
variable (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem convex_measure_iff_lem_228 (A : (M.gen 𝒰).Sub ι) : matrixLinearDef_900 (M := M) ((M.convexMeasureDef_748 𝒰).app ι A) = matrixLinearDef_900 A := rfl
theorem convex_measure_iff_lem_78 {A : M.Sub ι} : A ∈ Set.range ((M.convexMeasureDef_748 𝒰).app ι) ↔ A ∈ M.ConvexMeasureGenNs 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem convex_measure_exists_lem_152 {A : M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) : A ∈ M.ConvexMeasureGenNs 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]⟩

variable {M 𝒰}
theorem convex_measure_exists_lem_426 {N : ConvexMeasureNs826.{u} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B) :
    ∃ A, CoreArithmeticNs170.ConvexMeasureNs104 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.matrix_linear_eq_lem_9968⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.matrix_linear_eq_lem_1646 A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.matrix_linear_eq_lem_1716 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.core_arithmetic_eq_lem_4674 t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.matrix_fld_26 t A⟩

theorem convex_measure_eq_lem_3176 {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.convexMeasureDef_748 𝒰).app Unit V = U) :
    (M.gen 𝒰).ConvexMeasureGenNs 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.convex_measure_iff_lem_78 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := convex_measure_exists_lem_426 (M.convexMeasureDef_748 𝒰) h hB
  exact ⟨B', hB', by rwa [convex_measure_prop_lem_620 _ (M.convex_measure_iff_lem_228 𝒰)] at d⟩
end Gen

end PlacedTensorLiouville.ConvexMeasureNs826
