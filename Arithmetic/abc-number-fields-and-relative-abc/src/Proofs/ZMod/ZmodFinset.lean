module

public import Proofs.Measure.MeasurableMeasureFinsetLe
public import Proofs.ZMod.ZmodLogFinsetLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs325

variable {q q' : ℕ}

theorem finset_lem_55 (q l : ℕ) : DependsOn (aux_sym_271 q l) (({aux_sym_225 q l} : Finset aux_sym_247) : Set aux_sym_247) :=
  fun ω ω' h => by simp only [aux_sym_271, h (aux_sym_225 q l) (by simp)]

def aux_sym_2394 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (AuxClass.size (aux_sym_225 q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zmodDef_169 q)
theorem aux_lem_7182 [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : aux_sym_1797) : aux_sym_271 q l ω = aux_sym_2394 h l (ω (aux_sym_225 q l)) := rfl

theorem aux_lem_11655 [NeZero q] (h : 2 ≤ q) (l : ℕ) : AuxNs2909 (aux_sym_271 q l) :=
  (aux_lem_25377 h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (aux_lem_18682 (Equiv.funUnique Unit _))

theorem aux_lem_18645 {l l' : ℕ} (ne : aux_sym_225 q l ≠ aux_sym_225 q' l') : Indep (aux_sym_271 q l) (aux_sym_271 q' l') :=
  of_finset_lem_76 (finset_lem_55 q l) (finset_lem_55 q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (aux_sym_7812 : ℕ) (q' aux_sym_4378 : ℕ)

def auxDef_83 (v : ℤ) (ω : aux_sym_1797) : aux_sym_1797 :=
  Function.update ω (aux_sym_225 q aux_sym_7812) ((aux_sym_2394 h aux_sym_7812).symm (aux_sym_271 q aux_sym_7812 ω - (v * (aux_sym_271 q' aux_sym_4378 ω).val : ℤ)))

theorem aux_eq_lem_13713 (v : ℤ) (ω : aux_sym_1797) :
    aux_sym_271 q aux_sym_7812 (auxDef_83 h aux_sym_7812 q' aux_sym_4378 v ω) = aux_sym_271 q aux_sym_7812 ω - (v * (aux_sym_271 q' aux_sym_4378 ω).val : ℤ) := by
  rw [aux_lem_7182 h, auxDef_83, Function.update_self, Equiv.apply_symm_apply]
theorem aux_eq_lem_11024 (v : ℤ) (ω : aux_sym_1797) {n : aux_sym_247} (hn : n ≠ aux_sym_225 q aux_sym_7812) : auxDef_83 h aux_sym_7812 q' aux_sym_4378 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem aux_eq_lem_11671 (ω : aux_sym_1797) : auxDef_83 h aux_sym_7812 q' aux_sym_4378 0 ω = ω := by
  simp [auxDef_83, aux_lem_7182 h]

variable {aux_sym_7812 q' aux_sym_4378} (ne : aux_sym_225 q aux_sym_7812 ≠ aux_sym_225 q' aux_sym_4378)
include ne
theorem aux_eq_lem_13233 (v : ℤ) (ω : aux_sym_1797) : aux_sym_271 q' aux_sym_4378 (auxDef_83 h aux_sym_7812 q' aux_sym_4378 v ω) = aux_sym_271 q' aux_sym_4378 ω := by
  rw [aux_sym_271, aux_eq_lem_11024 _ _ _ _ _ _ ne.symm, aux_sym_271]
theorem aux_eq_lem_7536 (v v' : ℤ) (ω : aux_sym_1797) :
    auxDef_83 h aux_sym_7812 q' aux_sym_4378 v (auxDef_83 h aux_sym_7812 q' aux_sym_4378 v' ω) = auxDef_83 h aux_sym_7812 q' aux_sym_4378 (v + v') ω := by
  rw [auxDef_83, aux_eq_lem_13713, aux_eq_lem_13233 h ne, auxDef_83, Function.update_idem, auxDef_83]
  congr 2
  push_cast
  ring

def auxDef_13157 (v : ℤ) : Equiv.Perm aux_sym_1797 where
  toFun := auxDef_83 h aux_sym_7812 q' aux_sym_4378 v
  invFun := auxDef_83 h aux_sym_7812 q' aux_sym_4378 (-v)
  left_inv ω := by rw [aux_eq_lem_7536 h ne, neg_add_cancel, aux_eq_lem_11671]
  right_inv ω := by rw [aux_eq_lem_7536 h ne, add_neg_cancel, aux_eq_lem_11671]

theorem aux_lem_15254 (v : ℤ) : Renaming (auxDef_13157 h ne v) {aux_sym_225 q aux_sym_7812, aux_sym_225 q' aux_sym_4378} := by
  refine ⟨fun ω => funext fun n => aux_eq_lem_11024 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have aux_sym_4936 : ω (aux_sym_225 q aux_sym_7812) = ω' (aux_sym_225 q aux_sym_7812) := congrFun e ⟨aux_sym_225 q aux_sym_7812, by simp⟩
  have aux_sym_7699 : ω (aux_sym_225 q' aux_sym_4378) = ω' (aux_sym_225 q' aux_sym_4378) := congrFun e ⟨aux_sym_225 q' aux_sym_4378, by simp⟩
  change auxDef_83 h aux_sym_7812 q' aux_sym_4378 v ω n = auxDef_83 h aux_sym_7812 q' aux_sym_4378 v ω' n
  by_cases hn : n.1 = aux_sym_225 q aux_sym_7812
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [auxDef_83, Function.update_self, aux_sym_271, aux_sym_4936, aux_sym_7699]
  · rw [aux_eq_lem_11024 _ _ _ _ _ _ hn, aux_eq_lem_11024 _ _ _ _ _ _ hn]
    exact congrFun e n

def auxDef_5217 (v : ℤ) : auxDef_4947 := ⟨auxDef_13157 h ne v, _, aux_lem_15254 h ne v⟩
theorem aux_eq_lem_12679 (v v' : ℤ) : auxDef_5217 h ne (v + v') = auxDef_5217 h ne v * auxDef_5217 h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (aux_eq_lem_7536 h ne v v' ω).symm)
theorem aux_eq_lem_15664 (v : ℤ) :
    aux_decl_574 (auxDef_5217 h ne v) (aux_sym_271 q aux_sym_7812) = fun ω => aux_sym_271 q aux_sym_7812 ω + (v * (aux_sym_271 q' aux_sym_4378 ω).val : ℤ) :=
  funext fun ω => (aux_eq_lem_13713 h aux_sym_7812 q' aux_sym_4378 (-v) ω).trans (by push_cast; ring)
theorem aux_eq_lem_6458 (v : ℤ) : aux_decl_574 (auxDef_5217 h ne v) (aux_sym_271 q' aux_sym_4378) = aux_sym_271 q' aux_sym_4378 :=
  funext fun ω => aux_eq_lem_13233 h ne (-v) ω
end Shift

end aux_sym_4249.aux_sym_1256.AuxNs325
