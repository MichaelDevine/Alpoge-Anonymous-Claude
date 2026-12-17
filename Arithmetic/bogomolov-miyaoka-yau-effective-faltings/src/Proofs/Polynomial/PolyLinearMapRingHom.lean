import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 Polynomial
open scoped Classical

namespace PolyLinearMapNs3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def linearMapDef_33 [AuxNs699 k K] (hL : algHomDef_197) (X : Frame k K) (y : aux_sym_9762 k K) : K →ₗ[k] k where
  toFun := X.aux_sym_81 y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem sum_eq_of_alg_hom_lem_8 (X : Frame k K) (c : k) (η : K)
    (hfin : {y : aux_sym_9762 k K | y.aux_decl_218 1 (X.x - algebraMap k K c)}.Finite) :
    aux_sym_4713 X c η = ∑ y ∈ hfin.toFinset, X.aux_sym_81 y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.aux_sym_81 y η) hfin

end PolyLinearMapNs3

open PolyLinearMapNs3 in
theorem aux_lem_16941 : auxDef_10048 := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, linearMapDef_33 hC.fld_2548 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_of_alg_hom_lem_8 X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', h_step_48678⟩, -⟩ := hlift d 0
    have e1 : aux_sym_1211 X a η = aux_sym_1211 X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' h_step_48678 η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end aux_sym_5167.AuxNs6225.Val
