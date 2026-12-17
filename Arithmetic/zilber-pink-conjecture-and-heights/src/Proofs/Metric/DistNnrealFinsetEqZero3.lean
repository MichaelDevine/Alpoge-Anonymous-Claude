module

public import Proofs.General.NnrealEqZero4
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Finset.FinsetSumProd15
public import Proofs.Metric.DistNnrealLe20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.DistNnrealNs6
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

section

variable {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem aux_eq_zero_lem_2168 : AuxNs5943 {x : W.M.F | x.aux_sym_181 = 0} where
  zero := aux_sym_6440.aux_sym_8397
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [aux_sym_6440.aux_sym_1080, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [aux_sym_6440.aux_eq_lem_2289, hx, hy, add_zero]

theorem dist_le_of_nnreal_lem_32 {Δ : ι → Type} (Z : ∀ j, aux_sym_1797 → Γ j) (Z' : ∀ j, aux_sym_1797 → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (aux_sym_9505 W (Z j)) (aux_sym_9505 W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (aux_sym_4646 W Z t) (aux_sym_4646 W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold aux_sym_4646
  refine (dist_sum_le_of_finset_lem_2 Finset.univ _ _).trans ?_
  have h_step_12338 : ∀ j, dist (t j • aux_sym_9505 W (Z j)) (t j • aux_sym_9505 W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have aux_sym_6653 : 0 ≤ dist (aux_sym_9505 W (Z j)) (aux_sym_9505 W (Z' j)) := dist_nonneg
    have aux_sym_1270 : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have aux_sym_9449 : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • aux_sym_9505 W (Z j)) (t j • aux_sym_9505 W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => h_step_12338 j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem eq_of_nnreal_lem_532 {A : aux_sym_279} {Δ : ι → Type} (Z : ∀ j, aux_sym_1797 → Γ j) (Z' : ∀ j, aux_sym_1797 → Δ j)
    (hP : AuxNs2970 fun j => aux_sym_352 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    aux_sym_4646 A.toAuxStruct53 (fun j => aux_sym_352 (Z j) (Z' j)) t = aux_sym_4646 A.toAuxStruct53 Z t ⊞₂ aux_sym_4646 A.toAuxStruct53 Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • aux_sym_9505 A.toAuxStruct53 (Z j)) (fun j => t j • aux_sym_9505 A.toAuxStruct53 (Z' j)) y
  have hx : ∀ y, AuxNs3846 (x y) ∧ aux_sym_34 (Sum.rec (motive := fun x => aux_sym_1797 → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨aux_lem_17726 ?_, (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 (hi j).1)⟩
      rw [aux_sym_6440.aux_sym_1080, show aux_sym_6440.aux_sym_181 (aux_sym_9505 A.toAuxStruct53 (Z j)) = 0 from
        (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨aux_lem_17726 ?_, (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 (hi j).2.1)⟩
      rw [aux_sym_6440.aux_sym_1080, show aux_sym_6440.aux_sym_181 (aux_sym_9505 A.toAuxStruct53 (Z' j)) = 0 from
        (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_31417 hP hi) hx
  unfold aux_sym_4646
  have hb := h_step_11735.aux_sym_8544 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine aux_eq_lem_11186 fun j _ => ?_
  show t j • aux_sym_9505 A.toAuxStruct53 (aux_sym_352 (Z j) (Z' j)) =
    t j • aux_sym_9505 A.toAuxStruct53 (Z j) ⊞₂ t j • aux_sym_9505 A.toAuxStruct53 (Z' j)
  rw [(aux_sym_9780 (hi j)).1, aux_sym_7451]

theorem of_nnreal_lem_165 {A : aux_sym_279} (Z : ∀ j, aux_sym_1797 → Γ j) (aux_sym_5944 : AuxNs2970 Z) (t : ι → ℝ≥0) :
    AuxNs6591 A (aux_sym_4646 A.toAuxStruct53 Z t) := by
  classical
  obtain ⟨g, I, hI, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have aux_sym_4717 : g • aux_sym_4646 A.toAuxStruct53 Z t = aux_sym_4646 A.toAuxStruct53 (fun j => aux_decl_574 g (Z j)) t := by
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun j _ => ?_
    rw [nnreal_eq_lem_4, aux_sym_7913 g (aux_sym_5944.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : aux_sym_1917 aux_sym_247) (J : Finset aux_sym_247), p.AuxNs6217 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • aux_sym_9505 A.toAuxStruct53 (aux_decl_574 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨aux_sym_1917.aux_sym_256, ∅, aux_sym_1917.aux_lem_14245, fun _ _ => Finset.disjoint_empty_left _, A.toAuxStruct53.aux_sym_7334⟩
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
        · rw [A.toAuxStruct53.add _ _ _ _ aux_sym_9897 hp hd, A.toAuxStruct53.scale _ _ h0 ⟨I a, hon⟩, h_step_38071,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, h_step_38071⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have aux_sym_7039 : p.AuxNs392 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, aux_sym_7039.move (g⁻¹).2, ?_⟩
  rw [← aux_eq_lem_8788 (W := A.toAuxStruct53) g⁻¹ aux_sym_7039, h_step_38071]
  have : aux_sym_4646 A.toAuxStruct53 (fun j => aux_decl_574 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • aux_sym_9505 A.toAuxStruct53 (aux_decl_574 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← aux_sym_4717, inv_smul_smul]

end

variable {A : aux_sym_279}

end aux_sym_9833.DistNnrealNs6
