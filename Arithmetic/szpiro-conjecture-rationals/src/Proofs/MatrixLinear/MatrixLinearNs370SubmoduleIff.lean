module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (O : M.Sub Unit)

def IsSubmoduleIffPred : M.W →ₗ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surj_eq_lem_48 : Function.Surjective (IsSubmoduleIffPred O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem submodule_iff_lem_150 {w : M.W} : IsSubmoduleIffPred O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem matrix_linear_iff_lem_408 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Stab f O) {w : M.W} (hw : IsSubmoduleIffPred O w = 0) : IsSubmoduleIffPred O (f.1 w) = 0 :=
  submodule_iff_lem_150.2 (hf ⟨_, submodule_iff_lem_150.1 hw, rfl⟩)

theorem matrix_linear_iff_lem_342 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (tensor_liouville_le_lem_2 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => IsSubmoduleIffPred O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => IsSubmoduleIffPred O (x i)) ∈ (tensor_liouville_le_lem_2 ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ sum_eq_of_has_deriv_lem fun _ => O).1 := by
    have h := (abs_le_lem_580 ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [convex_measure_eq_lem_6178, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => surj_eq_lem_48 O (y i)
    obtain rfl : (fun i => IsSubmoduleIffPred O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.submodule_matrix_iff_lem.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, submodule_iff_lem_150.2 ((matrix_linear_iff_lem_502 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem matrix_linear_eq_lem_10688 : tensor_liouville_le_lem_2 ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := surj_eq_lem_48 O (y ())
  exact matrix_linear_iff_lem_342.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem matrix_linear_iff_lem_606 {S T : M.Sub Unit} : tensor_liouville_le_lem_2 ⊤ O le_top Unit S ≤ tensor_liouville_le_lem_2 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := matrix_linear_iff_lem_342.1 (h (matrix_linear_iff_lem_342.2 ⟨x, hx, rfl⟩))
    refine Sub.submodule_matrix_iff_lem.2 ⟨a, ha, x - a, (submodule_iff_lem_150 (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_342.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.submodule_matrix_iff_lem.1 (h hx)
    refine matrix_linear_iff_lem_342.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (submodule_iff_lem_150 (w := b i)).2 hb, add_zero]

theorem matrix_linear_eq_lem_2260 {J : Sort*} (A : J → M.Sub Unit) :
    tensor_liouville_le_lem_2 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, tensor_liouville_le_lem_2 ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (tensor_liouville_le_lem_2 ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := surj_eq_lem_28 ⊤ O le_top Unit (⨆ j, tensor_liouville_le_lem_2 ⊤ O le_top Unit (A j))
  rw [← hT, matrix_linear_iff_lem_606]
  exact iSup_le fun j => matrix_linear_iff_lem_606.1 (hT ▸ le_iSup (fun j => tensor_liouville_le_lem_2 ⊤ O le_top Unit (A j)) j)

theorem matrix_linear_exists_lem_336 (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (tensor_liouville_le_lem_2 ⊤ O le_top Unit S) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [tensor_liouville_eq_lem_782, convex_measure_eq_lem_6178, inf_top_eq]
  exact sub_le_self _ (ConvexMeasureNs826.matrix_le_lem_220 _)

theorem MatrixStruct76 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Stab f O) :
    ∃ g : (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ w, g.1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1 w) := by
  obtain ⟨s, hs⟩ := (IsSubmoduleIffPred O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surj_eq_lem_48 O))
  have key : ∀ w, (IsSubmoduleIffPred O ∘ₗ f.1 ∘ₗ s) (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1 w) := fun w => by
    have h : IsSubmoduleIffPred O (s (IsSubmoduleIffPred O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using matrix_linear_iff_lem_408 hf h
  refine ⟨⟨IsSubmoduleIffPred O ∘ₗ f.1 ∘ₗ s, (tensor_liouville_le_lem_2 ⊤ O le_top _ (matrix_linear_prop_lem_2 f)).1, (tensor_liouville_le_lem_2 ⊤ O le_top _ (matrix_linear_prop_lem_2 f)).2, fun y => ?_⟩, key⟩
  rw [matrix_linear_iff_lem_342]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← matrix_linear_iff_lem_18.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := surj_eq_lem_48 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, matrix_linear_iff_lem_18.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem matrix_linear_exists_lem_588 {g g' : (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ w, g.1 (IsSubmoduleIffPred O w) = g'.1 (IsSubmoduleIffPred O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((surj_eq_lem_48 O).forall.2 h))

variable (O) in
theorem matrix_linear_eq_lem_5454 : ∃ Φ : coreArithmeticDef_2520 O →ₐ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ f w, (Φ f).1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1.1 w) := by
  choose φ h using fun f : coreArithmeticDef_2520 O => MatrixStruct76 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, matrix_linear_exists_lem_588 fun w => h 1 w⟩, fun f g => matrix_linear_exists_lem_588 fun w => ?_⟩, matrix_linear_exists_lem_588 fun w => ?_,
    fun f g => matrix_linear_exists_lem_588 fun w => ?_⟩ fun c f => matrix_linear_exists_lem_588 fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def matrixLinearDef_1040 : coreArithmeticDef_2520 O →ₐ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282 := (matrix_linear_eq_lem_5454 O).choose

theorem matrix_linear_eq_lem_12728 (f : coreArithmeticDef_2520 O) (w : M.W) : (matrixLinearDef_1040 O f).1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1.1 w) :=
  (matrix_linear_eq_lem_5454 O).choose_spec f w

theorem matrix_linear_eq_lem_8388 (f : coreArithmeticDef_2520 O) (S : M.Sub Unit) :
    (tensor_liouville_le_lem_2 ⊤ O le_top Unit S).matrixLinearDef_58 (matrixLinearDef_1040 O f) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (S.matrixLinearDef_58 f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_342.1 hz
    exact matrix_linear_iff_lem_342.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (matrix_linear_eq_lem_12728 f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := matrix_linear_iff_lem_342.1 hy
    exact ⟨_, matrix_linear_iff_lem_342.2 ⟨x, hx, rfl⟩, funext fun i => matrix_linear_eq_lem_12728 f _⟩

theorem matrix_linear_eq_zero_lem_336 (f : coreArithmeticDef_2520 O) : IsSubmoduleAbsExistsPred2 (matrixLinearDef_1040 O f) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (IsSubmoduleAbsExistsPred2 f.1) := by
  rw [IsSubmoduleAbsExistsPred2, ← matrix_linear_eq_lem_10688, matrix_linear_eq_lem_8388, IsSubmoduleAbsExistsPred2]

theorem matrix_linear_eq_zero_lem_732 {f : coreArithmeticDef_2520 O} (h : IsSubmoduleAbsExistsPred2 f.1 ≤ O) : matrixLinearDef_1040 O f = 0 :=
  matrix_linear_exists_lem_588 fun w => (matrix_linear_eq_lem_12728 f w).trans (submodule_iff_lem_150.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.IsPolynomialRingsExistsPred102 {f : coreArithmeticDef_2520 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (matrixLinearDef_1040 O f) (tensor_liouville_le_lem_2 ⊤ O le_top Unit T) :=
  (matrix_linear_eq_lem_8388 f T).trans_le ((tensor_liouville_le_lem_2 ⊤ O le_top Unit).mono h)
end PlacedTensorLiouville.MatrixLinearNs370
