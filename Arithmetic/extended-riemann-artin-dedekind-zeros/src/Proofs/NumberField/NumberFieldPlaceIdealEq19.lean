import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_sum_eq_of_complex_lem_2 {f : (Ideal (𝓞 K))⁰ → ℂ} (hf : Summable f) :
    ∑' I, f I = ∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}, f I := by
  classical
  let e : (Σ C : ClassGroup (𝓞 K), {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) ≃
      (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv (fun I => ClassGroup.mk0 I)
  have hs : Summable fun p => f (e p) := (e.summable_iff).mpr hf
  have h1 : ∀ C : ClassGroup (𝓞 K),
      Summable fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} => f I :=
    fun C => hf.comp_injective Subtype.val_injective
  rw [← e.tsum_eq, Summable.tsum_sigma' h1 hs, tsum_fintype]
  rfl

end aux_sym_9369

end AuxNs288
