import Proofs.WittSubspace.MatrixLinearNs2646WittSubspace586

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646

namespace WittSubspaceNs276

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]

def IsSubmoduleInjLePred (A : Subalgebra F E) (Ω : Finset E) : A →ₗ[F] (Ω → F) :=
  LinearMap.pi fun i : Ω => (Algebra.trace F E).comp ((LinearMap.mulLeft F (i : E)).comp A.val.toLinearMap)

theorem inj_prop_of_submodule_lem (A : Subalgebra F E) (Ω : Finset E)
    (h_mem_hyp_2074 : Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E)) :
    Function.Injective (IsSubmoduleInjLePred A Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra coeff_ne_zero_of_val_lem
  have ha0 : (a : E) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
  have witt_subspace_eq_zero_lem_174 : ∀ b ∈ Submodule.span F (Ω : Set E), Algebra.trace F E (b * a) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ha ⟨x, hx⟩
      simpa [IsSubmoduleInjLePred] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hinv : (a : E)⁻¹ ∈ A :=
    Subalgebra.inv_mem_of_algebraic A (Algebra.IsAlgebraic.isAlgebraic (R := F) (a : E))
  have h1 := witt_subspace_eq_zero_lem_174 _ (h_mem_hyp_2074 hinv)
  rw [inv_mul_cancel₀ ha0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
  exact (Module.finrank_pos (R := F) (M := E)).ne' (by exact_mod_cast h1)

end WittSubspaceNs276

open WittSubspaceNs276 in
theorem matrix_linear_eq_lem_88 : WittSubspaceNs276 := by
  intro F E γ _ _ _ _ _ A Ω _ h_mem_hyp_2074
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (IsSubmoduleInjLePred A Ω)
    (LinearMap.ker_eq_bot.mpr (inj_prop_of_submodule_lem A Ω h_mem_hyp_2074))
  classical
  refine ⟨fun ω => if h : ω ∈ Ω then (L (Pi.single ⟨ω, h⟩ 1) : E) else 0, fun z hz => ?_⟩
  funext k
  have hk : (⟨z k, hz k⟩ : A) = L (IsSubmoduleInjLePred A Ω ⟨z k, hz k⟩) := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hE := congrArg (fun a : A => (a : E)) hk
  simp only at hE
  have hsum : IsSubmoduleInjLePred A Ω ⟨z k, hz k⟩ = ∑ i, IsSubmoduleInjLePred A Ω ⟨z k, hz k⟩ i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hE, hsum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SetLike.val_smul, Pi.smul_apply]
  beta_reduce
  simp only [i.2, ↓reduceDIte]
  rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  rfl

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
