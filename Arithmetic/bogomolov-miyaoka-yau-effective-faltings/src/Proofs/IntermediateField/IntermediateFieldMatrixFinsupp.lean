import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs3
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank3
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMap
import Proofs.IntermediateField.IntermediateFieldPolyTrace2
import Proofs.IntermediateField.IntermediateFieldFilterNnreal6

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open scoped Classical

theorem aux_sym_3694 : auxDef_403 := by
  intro o aux_sym_9502 k K _ _ _ _ z g n₀ n₁ N s
  have re := aux_sym_7686 o.aux_sym_6199.aux_sym_5632 o.val.aux_sym_3699
  have aux_sym_1403 := aux_lem_19644 o.term.aux_sym_6674 (aux_lem_26790 o.aux_sym_6199.aux_sym_5632 o.val.aux_sym_3699 re)
    (aux_lem_24244 o.aux_sym_6199.aux_sym_5632 o.val o.val.aux_sym_8986 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (aux_sym_9502.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : aux_decl_303 n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : AuxNs5070 g n₀ n₁ → K | AuxNs364 X b ∧ ∀ w : aux_decl_303 n₀ n₁,
        AuxNs146 X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, aux_sym_7527 X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => aux_sym_7527 X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((aux_sym_1403 k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (AuxNs146.aux_sym_208 h1 i) _
        (AuxNs146.aux_sym_208 (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : aux_decl_303 n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end aux_sym_5167.aux_sym_7037
