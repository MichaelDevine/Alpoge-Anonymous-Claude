module

public import Proofs.Measure.MeasureIntegrablePoly
public import Proofs.Matrix.MatrixSubmoduleLinearMap14
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (G : AuxStruct56 M)

theorem aux_mem_lem_338 {f : M.toAuxStruct26.subalgebraDef_25} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, aux_decl_375 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ aux_sym_241 (G.aux_decl_218 i)) : f.1 w ∈ aux_sym_241 S :=
  (G.i_sup_eq_lem_32 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem aux_mem_lem_1773 {f : M.toAuxStruct26.subalgebraDef_25} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, aux_decl_375 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ aux_sym_241 (G.aux_sym_117 i)) : f.1 w ∈ aux_sym_241 S :=
  (G.i_sup_lt_lem_5 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem aux_le_lem_3436 (S : M.Sub Unit) : aux_decl_375 (0 : M.toAuxStruct26.subalgebraDef_25) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem aux_le_lem_5324 {i l : ℤ} (h : i ≤ l) : aux_decl_375 (G.π l) ≤ G.aux_decl_218 i := le_iSup₂ (f := fun l (_ : l ≥ i) => aux_decl_375 (G.π l)) l h
theorem aux_le_lem_7510 {i l : ℤ} (h : l < i) : aux_decl_375 (G.π l) ≤ G.aux_sym_117 i := le_iSup₂ (f := fun l (_ : l < i) => aux_decl_375 (G.π l)) l h

theorem aux_mem_lem_2244 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ aux_sym_241 (G.aux_decl_218 i) := aux_le_lem_5324 G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem aux_mem_lem_126 {i : ℤ} {w : M.W} (hw : w ∈ aux_sym_241 (G.aux_decl_218 (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ aux_sym_241 S :=
  aux_mem_lem_338 G (fun l hl => by rw [G.aux_sym_8686 i l (by omega)]; exact aux_le_lem_3436 S) hw

theorem aux_mem_lem_2613 {i : ℤ} {S : M.Sub Unit} (h₁ : G.aux_sym_117 i ≤ S) (h₂ : S ≤ G.aux_sym_117 (i + 1)) {w : M.W}
    (hw : w ∈ aux_sym_241 S) : (G.π i).1 w ∈ aux_sym_241 S := by
  have : (1 - G.π i).1 w ∈ aux_sym_241 S := aux_mem_lem_1773 G (fun l hl => by
    rcases eq_or_ne i l with rfl | aux_sym_8036
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact aux_le_lem_3436 S
    · rw [sub_mul, one_mul, G.aux_sym_8686 i l aux_sym_8036, sub_zero]; exact (aux_le_lem_7510 G (by omega)).trans h₁) (aux_lem_11169 h₂ hw)
  simpa using sub_mem hw this

theorem sum_eq_of_finset_lem_90 (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.aux_sym_8686 i l h

theorem finset_sum_mem_lem_74 (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ aux_sym_241 (G.aux_decl_218 T ⊔ G.aux_sym_117 (-T)) := by
  have : (fun _ => w) ∈ (G.aux_decl_218 T ⊔ G.aux_sym_117 T).1 := by rw [(G.aux_lem_330 T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, aux_sym_6589, h⟩ := AuxStruct26.Sub.aux_iff_lem_4.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (aux_mem_lem_338 G (fun l hl => ?_) (aux_iff_lem_1499.1 hu))
    (aux_mem_lem_1773 G (fun l hl => ?_) (aux_iff_lem_1499.1 aux_sym_6589))
  · rw [sub_mul, one_mul, sum_eq_of_finset_lem_90, ite_eq_right (by simp; omega), sub_zero]
    exact (aux_le_lem_5324 G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_eq_of_finset_lem_90]
    split_ifs with h
    · rw [sub_self]; exact aux_le_lem_3436 _
    · rw [sub_zero]
      exact (aux_le_lem_7510 G (by simp at h; omega)).trans le_sup_right

def aux_sym_9380 (aux_sym_9554 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.aux_decl_218 T ⊔ G.aux_sym_117 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.aux_decl_218 i ⊓ aux_sym_9554 i

variable {aux_sym_9554 : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_of_finset_lem_86 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ aux_sym_241 (aux_sym_9554 i)) : w ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := aux_lem_11169 le_sup_left (finset_sum_mem_lem_74 G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := sum_mem fun i hi =>
    aux_lem_11169 ((Finset.le_sup (f := fun i => G.aux_decl_218 i ⊓ aux_sym_9554 i) hi).trans le_sup_right) ⟨aux_mem_lem_2244 G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem sum_mem_of_finset_lem_27 (h₁ : ∀ i, G.aux_sym_117 i ≤ aux_sym_9554 i) (h₂ : ∀ i, aux_sym_9554 i ≤ G.aux_sym_117 (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ aux_sym_241 (G.aux_decl_218 (i + 1)) ∨ f j ∈ aux_sym_241 (aux_sym_9554 i) ∨ b j = c i) :
    (G.aux_sym_262 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 T) := by
  refine mem_of_finset_lem_86 G fun i hi => ?_
  have e : (G.π i).1 ((G.aux_sym_262 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.aux_eq_lem_7838 c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (aux_mem_lem_126 G hj _)
  · exact Submodule.smul_mem _ _ (aux_mem_lem_2613 G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem le_of_finset_lem_30 {J : Type} (s : Finset J) (A : J → M.Sub Unit) : aux_sym_6360 (s.sup A) ≤ ∑ j ∈ s, aux_sym_6360 (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_eq_zero_lem_1398.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (aux_le_lem_6733 _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_le_lem_111 : aux_sym_6360 (aux_sym_9380 G aux_sym_9554 T) ≤ aux_sym_6360 (G.aux_decl_218 T) + aux_sym_6360 (G.aux_sym_117 (-T)) + ∑ i ∈ Finset.Ico (-T) T, aux_sym_6360 (G.aux_decl_218 i ⊓ aux_sym_9554 i) :=
  (aux_le_lem_6733 _ _).trans (add_le_add (aux_le_lem_6733 _ _) (le_of_finset_lem_30 _ _))

end aux_sym_4249.aux_sym_1256.AuxNs1007
