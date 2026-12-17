module
public import Proofs.Measure.MeasureIntegrablePoly4
public import Proofs.Matrix.MatrixSubmoduleLinearMap47
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (G : AuxStruct56 M)

private theorem aux_mem_lem_2775 {f : M.toAuxStruct26.subalgebraDef_25} {A : M.Sub Unit} {w : M.W} (hw : w ∈ aux_sym_241 A) :
    f.1 w ∈ aux_sym_241 (A.linearMapDef_4 f) :=
  AuxStruct26.Sub.aux_iff_lem_152.2 ⟨fun _ => w, hw, rfl⟩

theorem aux_mem_lem_338 {f : M.toAuxStruct26.subalgebraDef_25} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, aux_decl_375 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ aux_sym_241 (G.aux_decl_218 i)) : f.1 w ∈ aux_sym_241 S :=
  aux_lem_11169 ((G.i_sup_eq_lem_32 f i).trans_le (iSup₂_le h)) (aux_mem_lem_2775 hw)

theorem aux_mem_lem_1773 {f : M.toAuxStruct26.subalgebraDef_25} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, aux_decl_375 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ aux_sym_241 (G.aux_sym_117 i)) : f.1 w ∈ aux_sym_241 S :=
  aux_lem_11169 ((G.i_sup_lt_lem_5 f i).trans_le (iSup₂_le h)) (aux_mem_lem_2775 hw)

theorem aux_le_lem_3436 (S : M.Sub Unit) : aux_decl_375 (0 : M.toAuxStruct26.subalgebraDef_25) ≤ S :=
  (aux_iff_lem_715.2 rfl).trans_le bot_le

theorem aux_le_lem_5324 {i l : ℤ} (h : i ≤ l) : aux_decl_375 (G.π l) ≤ G.aux_decl_218 i := G.aux_le_lem_8385 h
theorem aux_le_lem_7510 {i l : ℤ} (h : l < i) : aux_decl_375 (G.π l) ≤ G.aux_sym_117 i := G.aux_le_lem_8084 h

theorem aux_mem_lem_2244 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ aux_sym_241 (G.aux_decl_218 i) :=
  aux_lem_11169 (G.aux_le_lem_8385 le_rfl) (aux_mem_lem_2775 trivial)

theorem aux_mem_lem_126 {i : ℤ} {w : M.W} (hw : w ∈ aux_sym_241 (G.aux_decl_218 (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ aux_sym_241 S :=
  aux_mem_lem_338 G (fun l hl => by rw [G.aux_sym_8686 i l (by omega)]; exact aux_le_lem_3436 S) hw

theorem aux_mem_lem_2613 {i : ℤ} {S : M.Sub Unit} (h₁ : G.aux_sym_117 i ≤ S) (h₂ : S ≤ G.aux_sym_117 (i + 1))
    {w : M.W} (hw : w ∈ aux_sym_241 S) : (G.π i).1 w ∈ aux_sym_241 S := by
  have aux_sym_5108 : (1 - G.π i).1 w ∈ aux_sym_241 S := by
    refine aux_lem_11169 h₁ (aux_mem_lem_1773 G (i := i + 1) (fun l hl => ?_) (aux_lem_11169 h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.aux_sym_8686 i l hl.ne', sub_zero]
      exact G.aux_le_lem_8084 hl
    · rw [G.idem, sub_self]
      exact aux_le_lem_3436 _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw aux_sym_5108

theorem sum_eq_of_finset_lem_90 (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.aux_eq_lem_7251]

theorem finset_sum_mem_lem_74 (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ aux_sym_241 (G.aux_decl_218 T ⊔ G.aux_sym_117 (-T)) := by
  refine aux_lem_11169 (A := aux_decl_375 _) ?_ (aux_mem_lem_2775 trivial)
  rw [G.i_sup_eq_lem_30]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sum_eq_of_finset_lem_90 G]
  split_ifs with hl
  · rw [sub_self]
    exact aux_le_lem_3436 _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.aux_le_lem_8084 h).trans le_sup_right
    · exact (G.aux_le_lem_8385 (by simp_all)).trans le_sup_left

def aux_sym_9380 (aux_sym_9554 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.aux_decl_218 T ⊔ G.aux_sym_117 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.aux_decl_218 i ⊓ aux_sym_9554 i

variable {aux_sym_9554 : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_of_finset_lem_86 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ aux_sym_241 (aux_sym_9554 i)) :
    w ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (aux_lem_11169 le_sup_left (finset_sum_mem_lem_74 G T w))
    (aux_lem_11169 le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact aux_lem_11169 (Finset.le_sup (f := fun i => G.aux_decl_218 i ⊓ aux_sym_9554 i) hi) ⟨aux_mem_lem_2244 G i w, h i hi⟩

theorem sum_mem_of_finset_lem_27 (h₁ : ∀ i, G.aux_sym_117 i ≤ aux_sym_9554 i) (h₂ : ∀ i, aux_sym_9554 i ≤ G.aux_sym_117 (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ aux_sym_241 (G.aux_decl_218 (i + 1)) ∨ f j ∈ aux_sym_241 (aux_sym_9554 i) ∨ b j = c i) :
    (G.aux_sym_262 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := by
  refine mem_of_finset_lem_86 G fun i hi => ?_
  have hπ : (G.π i).1 ((G.aux_sym_262 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.toAuxStruct26.subalgebraDef_25 => g.1 (∑ j, f j)) (G.aux_eq_lem_7838 c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (aux_mem_lem_126 G hj _)
  · exact Submodule.smul_mem _ _ (aux_mem_lem_2613 G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem le_of_finset_lem_30 {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    aux_sym_6360 (s.sup A) ≤ ∑ j ∈ s, aux_sym_6360 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1398]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (aux_le_lem_6733 _ _).trans (by gcongr)

theorem finset_sum_le_lem_111 :
    aux_sym_6360 (aux_sym_9380 G aux_sym_9554 T) ≤
      aux_sym_6360 (G.aux_decl_218 T) + aux_sym_6360 (G.aux_sym_117 (-T)) + ∑ i ∈ Finset.Ico (-T) T, aux_sym_6360 (G.aux_decl_218 i ⊓ aux_sym_9554 i) :=
  (aux_le_lem_6733 _ _).trans (add_le_add (aux_le_lem_6733 _ _) (le_of_finset_lem_30 _ _))

end aux_sym_4249.aux_sym_1256.AuxNs1007
