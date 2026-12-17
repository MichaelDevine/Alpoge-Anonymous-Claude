module
public import Proofs.Measure.MeasureMatrixFilter4

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace aux_sym_10005
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := AuxStruct26.Sub.ext h

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → A.M.W) : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [aux_sym_9294, aux_sym_2775, ← Equiv.eq_symm_apply]

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [aux_sym_9294, aux_sym_9362, aux_sym_2340]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → A.M.W) : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [aux_sym_9294, aux_sym_9362, aux_sym_8832]

theorem aux_sym_334 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem aux_iff_lem_229 {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (aux_decl_764 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux_decl_290 e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [AuxStruct26.Sub.aux_sym_206]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [aux_eq_lem_9130]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [aux_eq_lem_9130, Function.comp_def] using hy

theorem aux_iff_lem_1693 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_13923]

theorem aux_iff_lem_293 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (aux_sym_8652 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [AuxStruct26.Sub.aux_sym_206]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [aux_eq_lem_11123 (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, aux_eq_lem_11123 (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem i_inf_iff_lem {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toAuxStruct26.i_inf_mem_lem fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem aux_iff_lem_857 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [aux_sym_10033.aux_sym_3244, i_inf_iff_lem]; refine forall_congr' fun j => ?_
  change aux_sym_4249.aux_sym_47 A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [aux_sym_47]

theorem aux_iff_lem_1678 {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (aux_sym_5050 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := AuxStruct26.Sub.aux_sym_46

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem aux_eq_lem_1975 : aux_decl_290 (Equiv.refl ι) S = S := aux_eq_lem_3783 fun x => by rw [aux_iff_lem_1709]; rfl

theorem aux_eq_lem_8751 (e : ι ≃ κ) (f : κ ≃ μ) : aux_decl_290 (e.trans f) S = aux_decl_290 f (aux_decl_290 e S) := aux_eq_lem_3783 fun x => by rw [aux_iff_lem_1709, aux_iff_lem_1709, aux_iff_lem_1709]; rfl

theorem aux_eq_lem_13609 {e : ι ≃ κ} (h : aux_decl_290 e S = T) : aux_decl_290 e.symm T = S := by
  subst h
  exact aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_1709, aux_iff_lem_1709, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem aux_eq_lem_14011 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    aux_decl_290 (e.sumCongr f) (aux_decl_764 S T) = aux_decl_764 (aux_decl_290 e S) (aux_decl_290 f T) := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_1709, aux_iff_lem_1709]
  rfl

theorem aux_eq_lem_11146 : aux_decl_290 (Equiv.sumComm ι κ) (aux_decl_764 S T) = aux_decl_764 T S := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229]
  exact and_comm

theorem aux_eq_lem_11392 : aux_decl_290 (Equiv.sumAssoc ι κ μ) (aux_decl_764 (aux_decl_764 S T) V) = aux_decl_764 S (aux_decl_764 T V) := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229, and_assoc]
  rfl

def auxDef_12302 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem aux_eq_lem_1702 : aux_decl_290 (auxDef_12302 ι κ μ) (aux_decl_764 S (aux_decl_764 T V)) = aux_decl_764 T (aux_decl_764 S V) := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229]
  exact and_left_comm

theorem aux_eq_lem_12032 [IsEmpty κ] : aux_decl_290 (Equiv.sumEmpty ι κ) (aux_decl_764 S T) = S := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem aux_eq_lem_13290 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := aux_eq_lem_3783 fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem aux_eq_lem_9513 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 (Sum.elim U U') = aux_decl_764 (aux_sym_10033.aux_sym_3244 U) (aux_sym_10033.aux_sym_3244 U') := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_857, aux_iff_lem_229, aux_iff_lem_857, aux_iff_lem_857, Sum.forall]
  rfl

theorem aux_eq_lem_13813 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : aux_decl_290 e (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 (U ∘ e.symm) := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_857, aux_iff_lem_857]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem aux_eq_lem_13057 (U : A.M.Sub Unit) : aux_sym_10033.aux_sym_3244 (fun _ : Unit => U) = U := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_857]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem aux_eq_lem_12432 : aux_sym_10033.aux_sym_3244 (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_857, aux_sym_334]
  exact ⟨fun h => funext fun i => congrFun (aux_sym_334.1 (h i)) (), by rintro rfl j; exact aux_sym_334.2 rfl⟩

def auxDef_6433 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem aux_eq_lem_11510 (n : ℕ) : aux_decl_290 (auxDef_6433 ι n) (aux_decl_764 S (aux_sym_5050 n S)) = aux_sym_5050 (n + 1) S := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_1678, aux_iff_lem_1678, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem aux_lem_3432 : flat (aux_decl_290 (Equiv.sumSumSumComm ι κ μ ν) (aux_decl_764 Q (aux_decl_764 V T'))) = aux_decl_764 (flat Q) T' := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_1693, aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_1693]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem aux_eq_lem_12841 : aux_sym_8652 (aux_decl_290 (Equiv.sumSumSumComm ι κ μ ν) (aux_decl_764 Q (aux_decl_764 V T'))) = aux_decl_764 (aux_sym_8652 Q) V := aux_eq_lem_3783 fun x => by
  rw [aux_iff_lem_293, aux_iff_lem_229, aux_iff_lem_293]
  constructor
  · rintro ⟨z, hz⟩
    rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, aux_sym_6589⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact aux_sym_6589
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem matrix_eq_lem_273 : aux_sym_2340 (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (aux_sym_2340 ι κ) 0 0 (aux_sym_2340 μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [aux_sym_2340, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem matrix_eq_lem_36 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    aux_sym_2340 κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, aux_sym_2340, Matrix.fromRows_apply_inl]

end aux_sym_10005
end aux_sym_279
end aux_sym_4249
