import Proofs.General.AuxLemmas1318
import Proofs.NumberField.NumberFieldSubmoduleIdealEq3

section

noncomputable section
open NumberField Module AuxNs5023

namespace aux_sym_4781.aux_sym_2335.AuxNs6373

theorem aux_lem_29026 : auxDef_476 := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (AuxNs2405.AuxNs247.AuxNs806.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using AuxNs2405.AuxNs247.AuxNs806.aux_ne_zero_lem_821 l c,
        AuxNs2405.AuxNs247.AuxNs806.alg_hom_lem_134 _ l c⟩)
    (fun i j h => AuxNs2405.AuxNs247.AuxNs806.eq_of_alg_hom_lem_186 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end aux_sym_4781.aux_sym_2335.AuxNs6373
