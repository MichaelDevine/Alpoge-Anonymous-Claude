import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 Polynomial
open scoped Classical

namespace CoreArithmeticNs3018

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def coreArithmeticDef_758 [MatrixLinearNs232 k K] (hL : ArtinGaloisStruct480) (X : Frame k K) (y : Place k K) : K →ₗ[k] k where
  toFun := X.tensor_liouville_le_lem_2 y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem sum_mem_of_abs_lem_2 (X : Frame k K) (c : k) (η : K)
    (hfin : {y : Place k K | y.suppSumProdDef 1 (X.x - algebraMap k K c)}.Finite) :
    matrixLinearDef_666 X c η = ∑ y ∈ hfin.toFinset, X.tensor_liouville_le_lem_2 y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.tensor_liouville_le_lem_2 y η) hfin

end CoreArithmeticNs3018

open CoreArithmeticNs3018 in
theorem core_arithmetic_eq_lem_13096 : IsArtinGaloisEqPred1568 := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, coreArithmeticDef_758 hC.val_fld_5768 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_mem_of_abs_lem_2 X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', h_step_hyp_54986⟩, -⟩ := hlift d 0
    have e1 : sumDef_80 X a η = sumDef_80 X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' h_step_hyp_54986 η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end Arithmetic2.Parshin.Val
