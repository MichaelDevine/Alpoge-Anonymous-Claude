module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticLePart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (O : M.Sub Unit)

def IsSubmoduleIffPred : M.W →ₗ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surj_eq_lem_48 : Function.Surjective (IsSubmoduleIffPred O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem submodule_iff_lem_150 {w : M.W} : IsSubmoduleIffPred O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem matrix_linear_iff_lem_408 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Stab f O) {w : M.W} (hw : IsSubmoduleIffPred O w = 0) : IsSubmoduleIffPred O (f.1 w) = 0 :=
  submodule_iff_lem_150.2 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hf (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨_, submodule_iff_lem_150.1 hw, rfl⟩))

theorem matrix_linear_iff_lem_342 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (tensor_liouville_le_lem_2 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => IsSubmoduleIffPred O (x i)) = y := by
  have spec := (abs_le_lem_580 ⊤ O le_top).choose_spec ι S
  simp only [convex_measure_eq_lem_6178, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => surj_eq_lem_48 O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => IsSubmoduleIffPred O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      submodule_iff_lem_150.2 ((matrix_linear_iff_lem_502 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem matrix_linear_eq_lem_10688 : tensor_liouville_le_lem_2 ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surj_eq_lem_28 ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((tensor_liouville_le_lem_2 ⊤ O le_top Unit).monotone le_top))

theorem matrix_linear_iff_lem_606 {S T : M.Sub Unit} : tensor_liouville_le_lem_2 ⊤ O le_top Unit S ≤ tensor_liouville_le_lem_2 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_, fun h => CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := matrix_linear_iff_lem_342.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h (matrix_linear_iff_lem_342.2 ⟨x, hx, rfl⟩))
    have hxt : IsSubmoduleIffPred O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, submodule_iff_lem_150.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_342.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h hx)
    refine matrix_linear_iff_lem_342.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (submodule_iff_lem_150 (w := o i)).2 ho, add_zero]

theorem matrix_linear_eq_lem_2260 {J : Sort*} (A : J → M.Sub Unit) :
    tensor_liouville_le_lem_2 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, tensor_liouville_le_lem_2 ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (tensor_liouville_le_lem_2 ⊤ O le_top Unit)
      (fun X => (surj_eq_lem_28 ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := matrix_linear_iff_lem_606 (O := O) (S := S) (T := (surj_eq_lem_28 ⊤ O le_top Unit X).choose)
    rwa [(surj_eq_lem_28 ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem matrix_linear_exists_lem_336 (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (tensor_liouville_le_lem_2 ⊤ O le_top Unit S) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  have h₁ := ConvexMeasureNs826.matrix_le_lem_220 (S ⊓ sum_eq_of_has_deriv_lem fun _ : Unit => O)
  have h₂ := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_left : (S ⊓ sum_eq_of_has_deriv_lem fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [tensor_liouville_eq_lem_782]
  linarith

theorem MatrixStruct76 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Stab f O) :
    ∃ g : (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ w, g.1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hf (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (tensor_liouville_le_lem_2 ⊤ O le_top (Unit ⊕ Unit) (CoreArithmeticNs170.matrix_linear_prop_lem_2 f)).1, (tensor_liouville_le_lem_2 ⊤ O le_top (Unit ⊕ Unit) (CoreArithmeticNs170.matrix_linear_prop_lem_2 f)).2,
    fun y => matrix_linear_iff_lem_342.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show IsSubmoduleIffPred O (x (.inr ())) = φ (IsSubmoduleIffPred O (x (.inl ())))
    rw [hφ, CoreArithmeticNs170.matrix_linear_iff_lem_18.1 hx]
  · obtain ⟨a, ha⟩ := surj_eq_lem_48 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), CoreArithmeticNs170.matrix_linear_iff_lem_18.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem matrix_linear_exists_lem_588 {g g' : (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ w, g.1 (IsSubmoduleIffPred O w) = g'.1 (IsSubmoduleIffPred O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := surj_eq_lem_48 O q; exact h w)

variable (O) in
theorem matrix_linear_eq_lem_5454 : ∃ Φ : coreArithmeticDef_2520 O →ₐ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ f w, (Φ f).1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1.1 w) := by
  choose g hg using fun f : coreArithmeticDef_2520 O => MatrixStruct76 (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := matrix_linear_exists_lem_588 fun w => by rw [hg]; rfl
            map_mul' := fun a b => matrix_linear_exists_lem_588 fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (IsSubmoduleIffPred O w))
              rw [hg, hg]
              rfl
            map_zero' := matrix_linear_exists_lem_588 fun w => by rw [hg]; exact map_zero (IsSubmoduleIffPred O)
            map_add' := fun a b => matrix_linear_exists_lem_588 fun w => by
              rw [hg]
              show IsSubmoduleIffPred O (a.1.1 w + b.1.1 w) = (g a).1 (IsSubmoduleIffPred O w) + (g b).1 (IsSubmoduleIffPred O w)
              rw [map_add, hg, hg]
            commutes' := fun c => matrix_linear_exists_lem_588 fun w => by
              rw [hg]; exact map_smul (IsSubmoduleIffPred O) c w }, hg⟩

variable (O) in
def matrixLinearDef_1040 : coreArithmeticDef_2520 O →ₐ[K] (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top).toCoreArithmeticNs170.matrixLinearDef_1282 := (matrix_linear_eq_lem_5454 O).choose

theorem matrix_linear_eq_lem_12728 (f : coreArithmeticDef_2520 O) (w : M.W) : (matrixLinearDef_1040 O f).1 (IsSubmoduleIffPred O w) = IsSubmoduleIffPred O (f.1.1 w) :=
  (matrix_linear_eq_lem_5454 O).choose_spec f w

theorem matrix_linear_eq_lem_8388 (f : coreArithmeticDef_2520 O) (S : M.Sub Unit) :
    (tensor_liouville_le_lem_2 ⊤ O le_top Unit S).matrixLinearDef_58 (matrixLinearDef_1040 O f) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (S.matrixLinearDef_58 f.1) := by
  refine CoreArithmeticNs170.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hy
    obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_342.1 hz
    exact matrix_linear_iff_lem_342.2 ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨x, hx, rfl⟩, funext fun i => (matrix_linear_eq_lem_12728 f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := matrix_linear_iff_lem_342.1 hy
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hx'
    exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨_, matrix_linear_iff_lem_342.2 ⟨x, hx, rfl⟩, funext fun i => matrix_linear_eq_lem_12728 f (x i)⟩

theorem matrix_linear_eq_zero_lem_336 (f : coreArithmeticDef_2520 O) : IsSubmoduleAbsExistsPred2 (matrixLinearDef_1040 O f) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (IsSubmoduleAbsExistsPred2 f.1) := by
  unfold IsSubmoduleAbsExistsPred2
  rw [← matrix_linear_eq_lem_8388, matrix_linear_eq_lem_10688]

theorem matrix_linear_eq_zero_lem_732 {f : coreArithmeticDef_2520 O} (h : IsSubmoduleAbsExistsPred2 f.1 ≤ O) : matrixLinearDef_1040 O f = 0 := matrix_linear_exists_lem_588 fun w => by
  rw [matrix_linear_eq_lem_12728]
  exact submodule_iff_lem_150.2 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.IsPolynomialRingsExistsPred102 {f : coreArithmeticDef_2520 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (matrixLinearDef_1040 O f) (tensor_liouville_le_lem_2 ⊤ O le_top Unit T) := by
  show (tensor_liouville_le_lem_2 ⊤ O le_top Unit T).matrixLinearDef_58 (matrixLinearDef_1040 O f) ≤ _
  rw [matrix_linear_eq_lem_8388]
  exact (tensor_liouville_le_lem_2 ⊤ O le_top Unit).monotone h
end PlacedTensorLiouville.MatrixLinearNs370
