import Proofs.NumberField.NumberFieldMatrixLog10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

variable {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k)

private theorem aux_lem_21197 : A.B.toAuxStruct53.AuxNs457 (AuxNs6798.lam E.z E.R) := by
  rw [AuxNs6798.lam, aux_sym_3244, ← Finset.inf_univ_eq_iInf]
  exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem aux_le_lem_6953 (v : Fin k) (i j : Fin 2) : |E.aux_sym_9587 v i j| ≤ E.H := by
  have le : (E.aux_sym_9587 v i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    simpa [h] using aux_le_lem_6953 E v i j
  simpa [zero] using E.one v

private theorem aux_le_lem_8514 (e : ℕ) : aux_sym_109 (AuxNs6798.co E.aux_sym_9587 E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.aux_sym_9587 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using aux_le_lem_6953 E v _ _
  have int : |AuxNs6798.co E.aux_sym_9587 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [AuxNs6798.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using AuxNs6798.le_of_matrix_lem_189 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem of_comap_lem_13 (comap : AuxNs2112) (lam : AuxNs603) : logFinsetSumDef_4 := by
  intro A k E e s hR he
  have hH := aux_sym_6723 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (AuxNs6798.co E.aux_sym_9587 E.R e) (AuxNs6798.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (aux_lem_21197 E) hN (aux_le_lem_8514 E e)
  rw [lam A E, ← AuxNs6798.aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one e, Fintype.card_fin, AuxNs6798.card_sum_eq_lem_5,
    ← aux_sym_10033.AuxStruct29.aux_sym_5734] at law
  have aux_sym_4418 := A.dg.nonpos _ (AuxStruct26.AuxNs457.map (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e)))
    (AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top _) (aux_lem_21197 E)))
  have aux_sym_5452 := AuxNs6798.aux_le_lem_7763 (e := e) (R := E.aux_sym_5734) (H := E.H) (m := E.aux_sym_5734) (by omega) le_rfl hR hH
  rw [AuxNs6798.aux_sym_2476, Real.log_pow] at aux_sym_5452
  push_cast at law aux_sym_5452
  rw [Real.log_pow] at law
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
