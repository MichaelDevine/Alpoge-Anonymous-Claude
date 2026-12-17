import Proofs.NumberField.NumberFieldNnrealFinset7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs1164
variable {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem aux_sym_90 (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} (hs : ∀ v, s ≠ N v) : C.E.aux_sym_10349 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.aux_sym_378 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, C.E.cast v, C.aux_sym_9587 v, aux_sym_9362, AuxNs2799.aux_sym_118, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} (hs : ∀ v, s ≠ N v) : A.AuxNs1526 (C.aux_sym_347 s) := by
  have hp := aux_sym_90 C hs
  rw [AuxStruct6.AuxStruct209.aux_sym_347, ← C.E.aux_eq_lem_13012 hp]
  refine ⟨(C.E.aux_lem_23067.image (·.aux_sym_347 ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9634, C.E.aux_eq_lem_8791 _ hp.1]
  exact AuxStruct26.AuxNs457.map _ (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) _ _).1

theorem aux_lem_5670 (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} (hs : ∀ v, s ≠ N v) :
    aux_sym_10033.AuxNs2652 (C.aux_sym_347 s) (k * R) := by
  have hp := aux_sym_90 C hs
  have hR : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  rw [AuxStruct6.AuxStruct209.aux_sym_347, ← C.E.aux_eq_lem_13012 hp, ← hR]
  exact C.E.aux_lem_3719 hp.1

end AuxNs1164

theorem aux_lem_30595 : AuxNs1164 := fun _ _ _ _ _ _ C _ hs =>
    ⟨AuxNs1164.fin C hs, AuxNs1164.aux_lem_5670 C hs⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
