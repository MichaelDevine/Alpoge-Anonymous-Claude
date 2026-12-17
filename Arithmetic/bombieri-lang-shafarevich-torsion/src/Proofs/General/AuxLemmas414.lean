import Proofs.General.AuxLemmas565
import Proofs.General.AuxLemmas115

namespace aux_sym_5167.SharpSzpiroField
open AuxNs3019

def auxDef_8620 (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem aux_lem_30059 : szpiroFieldSharpConst_2 auxDef_8620 =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [szpiroFieldSharpConst_2, auxDef_8620, szpiroIndex_2, add_assoc (36 * m)]

theorem aux_lem_5919 : auxDef_11739 auxDef_8620 =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [auxDef_11739, auxDef_8620, aux_sym_1522, add_assoc (3 * m)]

theorem aux_lem_29608 (d t : ℕ) : aux_sym_4157.SharpInequalityAtInternal d (1 / ((t : ℝ) + 1)) (auxDef_8620 d t) := by
  rw [auxDef_8620]
  exact AuxNs1036.aux_lem_23177 d t

theorem aux_sym_4823 : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWithInternal C ∧ JInvariantHeightFieldSharpWithInternal C ∧ GeneralisedSzpiroFieldSharpWithInternal C := fun C hC => by
  rw [hC, ← aux_lem_30059]
  exact ⟨(aux_lem_22633 _ aux_lem_29608).1, (aux_lem_22633 _ aux_lem_29608).2,
    (aux_lem_19352 _ aux_lem_29608).1⟩

theorem aux_lem_7748 :
    weierstrassNumberFieldFinrankDef_30 fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← aux_lem_5919]
  exact (aux_lem_19352 _ aux_lem_29608).2

end aux_sym_5167.SharpSzpiroField
