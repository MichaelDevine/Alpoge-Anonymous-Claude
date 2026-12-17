module
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq22
public import Proofs.Measure.MeasureTendstoNhdsLe7
public import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
open aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem aux_iff_lem_847 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ AuxStruct26.submoduleComapDef_6 A B (aux_sym_81 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((aux_lem_8555 A B h).choose_spec Unit S x).trans (by rw [aux_eq_lem_13057, aux_eq_lem_13057])
theorem aux_eq_lem_11287 (S : M.Sub Unit) : aux_sym_81 A B h Unit (S ⊓ A) = aux_sym_81 A B h Unit S :=
  AuxStruct328.aux_injective_lem_7 (AuxStruct26.Sub.ext fun x => ((aux_iff_lem_847 A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (aux_iff_lem_847 A B h S x).symm)
theorem aux_eq_lem_9741 : aux_sym_81 A B h Unit ⊤ = ⊤ := by rw [aux_lem_823]; exact aux_sym_3844.aux_eq_lem_11935 h Unit
theorem aux_eq_lem_12516 : aux_sym_81 A B h Unit ⊥ = ⊥ := by rw [aux_lem_823]; exact aux_sym_3844.aux_eq_lem_7548 h Unit
theorem aux_eq_lem_6425 (x : M.F) (a : ℝ) : (aux_decl_647 A B h x).step a = aux_sym_81 A B h Unit (x.step a) := AuxNs639.aux_sym_1662 _ a
theorem aux_lem_14780 {x : M.F} {R : ℝ} (hx : x.AuxNs381 R) : (aux_decl_647 A B h x).AuxNs381 R :=
  ⟨fun a ha => by rw [aux_eq_lem_6425, hx.low a ha, aux_eq_lem_9741],
    fun a ha => by rw [aux_eq_lem_6425, hx.high a ha, aux_eq_lem_12516]⟩
end Res

section Chain
variable (C : M.AuxNs3039)

theorem aux_iff_lem_502 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ AuxStruct26.submoduleComapDef_6 _ _ (C.auxDef_13070 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.aux_iff_lem_1051 Unit).choose_spec.2.2 S x).trans (by simp only [AuxStruct26.Sub.aux_eq_lem_16223])
def aux_decl_335 (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem aux_eq_lem_16004 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    aux_sym_47 M.W (aux_decl_335 K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [aux_sym_9294, aux_decl_335, hq]
theorem aux_iff_lem_1713 : ∃ ρ : ∀ j : Fin C.n, AuxNs368 (aux_sym_273 (C.c j.castSucc) ⊥ bot_le) C.aux_sym_8744, ∀ S H,
    C.auxDef_13070 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (aux_sym_81 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (aux_decl_335 K j) ≤ AuxStruct26.Sub.aux_decl_151 fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine AuxStruct26.Sub.aux_sym_46.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [aux_eq_lem_16004] using hy
    · simp only [aux_eq_lem_16004, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (aux_decl_335 K j) ≤ AuxStruct26.Sub.aux_decl_151 fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => iff_of_matrix_lem_13 bot_le C.aux_le_lem_2759 (aux_decl_335 K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun h_step_7039 j => le_trans (aux_sym_3130.1 fun x hx => ?_) h_step_7039, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (aux_iff_lem_847 _ _ _ S y).1 hy
    refine (aux_iff_lem_502 C S x).2 fun j' => ?_
    have hd := AuxStruct26.Sub.aux_sym_46.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - aux_sym_47 M.W (aux_decl_335 K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [aux_eq_lem_16004]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [aux_eq_lem_16004, hj] using hd)
  · refine aux_sym_3130.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((aux_iff_lem_502 C S x).1 hx j)
    have aux_sym_2433 : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        AuxStruct26.submoduleComapDef_6 _ _ H.1 := by
      intro j; refine aux_sym_3130.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (aux_iff_lem_847 _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), AuxStruct26.Sub.aux_sym_46.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [aux_eq_lem_16004, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [aux_eq_lem_16004, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => aux_sym_2433 j
end Chain

end aux_sym_4249.aux_sym_10033
