module
public import Proofs.Metric.DistNnrealFinsetEqZero3
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Galois.GaloisNumberFieldDistLe45

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem eq_of_nnreal_lem_532 {h : AuxStruct6 L} {Δ : ι → Type} (Z : ∀ j, aux_sym_1797 → Γ j) (Z' : ∀ j, aux_sym_1797 → Δ j)
    (hP : AuxNs2970 fun j => aux_sym_352 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    aux_sym_4646 h.W (fun j => aux_sym_352 (Z j) (Z' j)) t = aux_sym_4646 h.W Z t ⊞₂ aux_sym_4646 h.W Z' t := by
  classical
  haveI := h.toExt.aux_lem_6289
  have hc := Ext.aux_lem_1820 h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • aux_sym_9505 h.W (Z j)) (fun j => t j • aux_sym_9505 h.W (Z' j)) y
  have hx : ∀ y, AuxNs3846 (x y) ∧ aux_sym_34 (Sum.rec (motive := fun x => aux_sym_1797 → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (aux_lem_3602 (aux_lem_15041 (hi j).1)), (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (aux_lem_3602 (aux_lem_15041 (hi j).2.1)), (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 (hi j).2.1)⟩
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_31417 hP hi) hx
  unfold aux_sym_4646
  have hb := h_step_11735.aux_sym_8544 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine aux_eq_lem_11186 fun j _ => ?_
  show t j • aux_sym_9505 h.W (aux_sym_352 (Z j) (Z' j)) = t j • aux_sym_9505 h.W (Z j) ⊞₂ t j • aux_sym_9505 h.W (Z' j)
  rw [(aux_sym_9780 (hi j)).1, aux_sym_7451]

theorem of_nnreal_lem_165 {h : AuxStruct6 L} (Z : ∀ j, aux_sym_1797 → Γ j) (aux_sym_5944 : AuxNs2970 Z) (t : ι → ℝ≥0) :
    AuxNs6591 h (aux_sym_4646 h.W Z t) := by
  classical
  obtain ⟨g, I, hI, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have aux_sym_4717 : g • aux_sym_4646 h.W Z t = aux_sym_4646 h.W (fun j => aux_decl_574 g (Z j)) t := by
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun j _ => ?_
    rw [nnreal_eq_lem_4, aux_sym_7913 g (aux_sym_5944.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : aux_sym_1917 aux_sym_247) (J : Finset aux_sym_247), p.AuxNs6217 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • aux_sym_9505 h.W (aux_decl_574 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨aux_sym_1917.aux_sym_256, ∅, aux_sym_1917.aux_lem_14245, fun _ _ => Finset.disjoint_empty_left _, h.W.aux_sym_7334⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, aux_sym_5952, h_step_38071⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => aux_sym_5952 j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680, h_step_38071]
      · have hon : (aux_sym_1917.F (Setoid.ker (aux_decl_574 g (Z a)))).AuxNs6217 (I a) :=
          aux_sym_1917.aux_lem_28911 ((iff_of_finset_lem_54).1 (h_step_32633 a))
        have h_step_12154 : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have aux_sym_9897 := hon.aux_sym_226 h_step_12154
        have hd : Disjoint (I a) J := (aux_sym_5952 a ha).symm
        refine ⟨((aux_sym_1917.F (Setoid.ker (aux_decl_574 g (Z a)))).aux_sym_226 (t a)).add p, I a ∪ J, aux_sym_9897.add hp hd, ?_, ?_⟩
        · intro j hj
          have h_step_6138 : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI h_step_6138, hJ' j hj⟩
        · rw [h.W.add _ _ _ _ aux_sym_9897 hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, h_step_38071,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, h_step_38071⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have aux_sym_7039 : p.AuxNs392 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, aux_sym_7039.move (g⁻¹).2, ?_⟩
  rw [← aux_eq_lem_8788 (W := h.W) g⁻¹ aux_sym_7039, h_step_38071]
  have : aux_sym_4646 h.W (fun j => aux_decl_574 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • aux_sym_9505 h.W (aux_decl_574 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← aux_sym_4717, inv_smul_smul]

end

variable {h : AuxStruct6 L}

end aux_sym_9833.Field.AuxNs305
