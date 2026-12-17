import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open Height

namespace AuxNs3414

theorem i_sup_eq_lem_3 {F : Type} [Field F] {κ : Type} [Finite κ] (b : κ → F) {k : κ}
    (hk : b k = 1) (v : AbsoluteValue F ℝ) :
    ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) = ⨆ i, v (b i) := by
  have : Nonempty κ := ⟨k⟩
  refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun i => Finite.le_ciSup_of_le (.inr i) le_rfl)
  cases j with
  | inl _ => exact Finite.le_ciSup_of_le k (by simp [hk])
  | inr i => exact Finite.le_ciSup_of_le i le_rfl

end AuxNs3414

open AuxNs3414 in
theorem aux_lem_32621 : AuxNs3414 := by
  intro F _ _ κ _ b hb
  rcases hb with rfl | ⟨k, hk⟩
  · rw [logHeight_zero, logHeight_sumElim_zero_eq, logHeight_eq_zero_of_subsingleton]
  · have hb : b ≠ 0 := fun h => one_ne_zero (hk.symm.trans (congrFun h k))
    have hb' : Sum.elim (fun _ : Unit => (1 : F)) b ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_eq hb, mulHeight_eq hb']
    congr <;> ext1 v
    · exact i_sup_eq_lem_3 b hk v
    · exact i_sup_eq_lem_3 b hk v.val

end aux_sym_5167.AuxNs409.AuxNs3282
