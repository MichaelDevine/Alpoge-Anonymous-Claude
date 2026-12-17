import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module Height AuxNs409

theorem aux_lem_27377 : auxDef_430 := by
  intro Γ aux_sym_7565 Φ n N f aux_sym_4243
  obtain ⟨ν, P, cover⟩ := Γ.fld_1751 Φ.toAuxStruct314
  choose c hc using fun j l => aux_sym_7565 Φ (P j).toAuxStruct121 ((P j).u l) n N f aux_sym_4243
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α aux_sym_2970 pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (aux_sym_234 q)))
  have e : Φ.π (aux_sym_234 q) = aux_sym_234 (p 0 ≫ Φ.π) :=
    (congrArg aux_sym_234 aux_sym_2970.aux_sym_7162.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, aux_sym_9945, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ aux_sym_2970.aux_sym_7162.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.fld_1992 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g aux_sym_9945, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α aux_sym_2970 pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end aux_sym_5167.AuxNs2369.aux_sym_126
