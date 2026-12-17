import Proofs.NumberField.NumberFieldPlaceTrace4

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212

namespace AuxNs1765

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]

def auxDef_6917 (A : Subalgebra F E) (Ω : Finset E) : A →ₗ[F] (Ω → F) :=
  LinearMap.pi fun i : Ω => (Algebra.trace F E).comp ((LinearMap.mulLeft F (i : E)).comp A.val.toLinearMap)

theorem injective_of_submodule_subalgebra_lem (A : Subalgebra F E) (Ω : Finset E)
    (h_step_26873 : Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E)) :
    Function.Injective (auxDef_6917 A Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra aux_sym_8036
  have ha0 : (a : E) ≠ 0 := fun h => aux_sym_8036 (Subtype.ext h)
  have aux_sym_6647 : ∀ b ∈ Submodule.span F (Ω : Set E), Algebra.trace F E (b * a) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ha ⟨x, hx⟩
      simpa [auxDef_6917] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hinv : (a : E)⁻¹ ∈ A :=
    Subalgebra.inv_mem_of_algebraic A (Algebra.IsAlgebraic.isAlgebraic (R := F) (a : E))
  have h1 := aux_sym_6647 _ (h_step_26873 hinv)
  rw [inv_mul_cancel₀ ha0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
  exact (Module.finrank_pos (R := F) (M := E)).ne' (by exact_mod_cast h1)

end AuxNs1765

open AuxNs1765 in
theorem aux_decl_175 : AuxNs1765 := by
  intro F E γ _ _ _ _ _ A Ω _ h_step_26873
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (auxDef_6917 A Ω)
    (LinearMap.ker_eq_bot.mpr (injective_of_submodule_subalgebra_lem A Ω h_step_26873))
  classical
  refine ⟨fun ω => if h : ω ∈ Ω then (L (Pi.single ⟨ω, h⟩ 1) : E) else 0, fun z hz => ?_⟩
  funext k
  have hk : (⟨z k, hz k⟩ : A) = L (auxDef_6917 A Ω ⟨z k, hz k⟩) := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hE := congrArg (fun a : A => (a : E)) hk
  simp only at hE
  have hsum : auxDef_6917 A Ω ⟨z k, hz k⟩ = ∑ i, auxDef_6917 A Ω ⟨z k, hz k⟩ i • Pi.single i (1 : F) := by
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

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
