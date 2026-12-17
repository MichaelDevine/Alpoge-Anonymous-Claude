module
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasureZmodPrimeLe61
public import Proofs.Measure.MeasureZmodPrime84
public import Proofs.Measure.MeasurableMeasureZmod25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

def listDef_49 {α : Type} (l : List α) (u : α → aux_sym_3096 p W.M) : aux_sym_3096 p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem eq_of_list_lem_54 {α : Type} (a : α) (l : List α) (u : α → aux_sym_3096 p W.M) :
    listDef_49 (a :: l) u = u a ⊞₂ listDef_49 l u := rfl

private theorem aux_eq_zero_lem_922 (s : OnePoint (aux_sym_7932 p)) : (0 : aux_sym_3096 p W.M).aux_sym_347 s = 0 := by
  simpa using AuxNs4528.aux_eq_lem_6979 (0 : aux_sym_3096 p W.M) s 0

private theorem aux_eq_zero_lem_739 : (0 : aux_sym_3096 p W.M).AuxNs1207 ∧ (0 : aux_sym_3096 p W.M).aux_sym_92 = 0 := by
  have h := AuxNs4528.aux_eq_lem_6298 (ξ := (0 : aux_sym_3096 p W.M)) (a := 0)
  simp only [aux_sym_10020.nnreal_eq_zero_lem_2, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [AuxNs4528.AuxNs1207, h], by simp [AuxNs4528.aux_sym_92, h]⟩

private theorem sum_le_of_nnreal_list_lem (aux_sym_5944 : AuxNs2909 Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → aux_sym_3096 p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p) (aux_sym_6465 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (h_step_51065 : ∀ k ∈ l, auxDef_13596 p (aux_sym_10075 (c k) (U k)))
    (hT : ∀ k ∈ l, ZmodNnrealStruct2 S n (U k) Z 0 (c k) (T k)) :
    (listDef_49 l T).AuxNs1207 ∧ (listDef_49 l T).aux_sym_92 ≤ (l.map fun k => (T k).aux_sym_92).sum ∧
      (∀ g : auxDef_4947, aux_decl_574 g Z = Z → AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) (listDef_49 l T) = listDef_49 l T) ∧
      (∀ v : AuxNs269, (listDef_49 l T).aux_sym_347 (AuxNs269.aux_sym_283 p v) = zmodDef_159 S n (nnrealListSumDef l c U) Z v) ∧
      ∀ ξ : aux_sym_3096 p W.M, (l.map fun k => aux_sym_6129 ξ (T k)).sum ≤ aux_sym_6129 ξ (listDef_49 l T) := by
  induction l with
  | nil =>
    obtain ⟨h_step_10919, h0d⟩ := aux_eq_zero_lem_739 (p := p) (W := W)
    refine ⟨h_step_10919, by simp [listDef_49, h0d], fun g _ => aux_sym_6440.aux_eq_zero_lem_473 _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [eq_of_measurable_nnreal_lem_6 S aux_sym_5944 [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact aux_eq_zero_lem_922 _
    · simp [listDef_49]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have h_step_1791 : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨h_step_38259, h_step_5647, h_step_45618, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => aux_sym_6465 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => h_step_51065 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have h_step_31216 := hT a ha
    rw [eq_of_list_lem_54]
    refine ⟨h_step_31216.aux_sym_4288.box h_step_38259, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ listDef_49 l T).aux_sym_235 ≤ (T a).aux_sym_235 + (listDef_49 l T).aux_sym_235 := AuxNs4528.aux_le_lem_6423 _ _
      have h1 : (T a ⊞₂ listDef_49 l T).aux_sym_92 ≤ (T a).aux_sym_92 + (listDef_49 l T).aux_sym_92 := by
        unfold AuxNs4528.aux_sym_92
        rw [← ENNReal.toReal_add h_step_31216.aux_sym_4288 h_step_38259]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h_step_31216.aux_sym_4288, h_step_38259⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have h_step_27897 : ∀ y : W.M.F, aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit) y = g • y := fun y => rfl
      rw [aux_sym_9833.MeasurableMeasureNs101.aux_eq_lem_2898, h_step_45618 g hg]
      congr 1
      exact AuxNs4528.aux_eq_lem_763 _ _ fun t => by rw [AuxNs4528.aux_eq_lem_14799, h_step_27897]; exact h_step_31216.fix t g hg
    · intro v
      have h_step_1239 : primeSumDef p n (aux_sym_10075 (c a) (U a)) (nnrealListSumDef l c U) = 0 := by
        rw [sum_eq_of_measurable_nnreal_lem_6 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_1791 k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (of_measurable_nnreal_lem_25 (hc a ha) (h_step_1791 a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact eq_zero_of_nnreal_lem_57 (aux_sym_6465 a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have aux_sym_2555 : 0 ≤ aux_sym_6129 (T a) (listDef_49 l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact aux_le_lem_5971 aux_sym_5944.1 h_step_31216.fix (hT k (hsub k hk)).pos
      have aux_sym_8343 := h_step_31216.fld_2704 (h_step_51065 a ha) v
      have h_step_28198 : aux_sym_6129 ((T a).aux_sym_347 (AuxNs269.aux_sym_283 p v)) ((listDef_49 l T).aux_sym_347 (AuxNs269.aux_sym_283 p v)) ≤ aux_sym_6129 (T a) (listDef_49 l T) := by
        rw [aux_sym_8343, ihn v, aux_eq_lem_2989 S (of_measurable_nnreal_lem_25 (hc a ha) (h_step_1791 a ha) (hUI a ha))
          (of_measurable_nnreal_lem_13 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_1791 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) aux_sym_5944 v, h_step_1239]
        exact aux_sym_2555
      have hR : zmodDef_159 S n (nnrealListSumDef (a :: l) c U) Z v =
          zmodDef_159 S n (aux_sym_10075 (c a) (U a)) Z v ⊞₂ zmodDef_159 S n (nnrealListSumDef l c U) Z v := by
        simp only [eq_of_measurable_nnreal_lem_6 S aux_sym_5944 (a :: l) hc h_step_1791 hUI v,
          eq_of_measurable_nnreal_lem_6 S aux_sym_5944 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_1791 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [AuxNs4528.aux_eq_lem_11007 _ _ _ h_step_28198, aux_sym_8343, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := aux_sym_10020.aux_lem_27896 ξ (T a) (listDef_49 l T)
      linarith

theorem sum_le_of_nnreal_list_lem_2 (aux_sym_5944 : AuxNs2909 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    (aux_sym_6465 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, nnrealDef_51 n (c k))
    (h_step_51065 : ∀ k ∈ l, auxDef_13596 p (aux_sym_10075 (c k) (U k))) {T : ι → aux_sym_3096 p W.M}
    (hT : ∀ k ∈ l, ZmodNnrealStruct2 S n (U k) Z 0 (c k) (T k)) :
    (listDef_49 l T).AuxNs1207 ∧ (listDef_49 l T).aux_sym_92 ≤ (l.map fun k => (T k).aux_sym_92).sum ∧
      (∀ s, aux_sym_34 Z ((listDef_49 l T).aux_sym_347 s)) ∧
      (∀ v : AuxNs269, (listDef_49 l T).aux_sym_347 (AuxNs269.aux_sym_283 p v) = zmodDef_159 S n (nnrealListSumDef l c U) Z v) ∧
      ∀ ξ : aux_sym_3096 p W.M, (l.map fun k => aux_sym_6129 ξ (T k)).sum ≤ aux_sym_6129 ξ (listDef_49 l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := sum_le_of_nnreal_list_lem S aux_sym_5944 l hl hU hUI aux_sym_6465 hc h_step_51065 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (listDef_49 l T).aux_sym_347 s = aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit) ((listDef_49 l T).aux_sym_347 s) := rfl
    _ = (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) (listDef_49 l T)).aux_sym_347 s := (AuxNs4528.aux_eq_lem_14799 _ _ _ _).symm
    _ = (listDef_49 l T).aux_sym_347 s := by rw [hh g hg]

end aux_sym_10207.AuxNs829.AuxNs6437
