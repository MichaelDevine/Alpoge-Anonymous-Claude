module
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasureZmodPrimeLe61
public import Proofs.Measure.MeasureZmodPrimeLe54

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem sum_le_of_nnreal_list_lem_3 (hW : aux_sym_9833.auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    (aux_sym_6465 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, nnrealDef_51 n (d k))
    (hgd : ∀ k ∈ l, nnrealDef_23 p (aux_sym_9676 (U k)) (aux_sym_10075 (d k) (U k))) {v : ℤ} {τ : ι → aux_sym_3096 p W.M}
    (hτ : ∀ k ∈ l, ZmodNnrealStruct2 S n (U k) Z v (d k) (τ k)) {w : aux_sym_3096 p W.M} (hw : w.AuxNs1207) :
    (l.map fun k => aux_sym_6129 (τ k) w).sum ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (zmodDef_159 S n (nnrealListSumDef l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : auxDef_3059 n (nnrealListSumDef ([] : List ι) d U) := of_measurable_nnreal_lem_13 (p := p) [] (by simp) (by simp) (by simp)
    have hz : zmodDef_159 S n (nnrealListSumDef ([] : List ι) d U) Z (some v) = 0 := by
      have h := eq_of_nnreal_lem_439 S h0 0 aux_sym_5944 (some v)
      have e : (0 : ℝ≥0) • nnrealListSumDef ([] : List ι) d U = nnrealListSumDef ([] : List ι) d U := by simp [nnrealListSumDef]
      rw [e] at h
      simpa using h
    rw [hz, AuxNs4528.aux_eq_zero_lem_1836]
    simp
  | cons a l ih =>
    have aux_sym_8854 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have aux_sym_10627 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_step_31216 : auxDef_3059 n (aux_sym_10075 (d a) (U a)) := of_measurable_nnreal_lem_25 (hd a aux_sym_10627) (hU a aux_sym_10627).measurableSet (hUI a aux_sym_10627)
    have h_step_16490 : auxDef_3059 n (nnrealListSumDef l d U) := of_measurable_nnreal_lem_13 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : nnrealListSumDef (a :: l) d U = aux_sym_10075 (d a) (U a) + nnrealListSumDef l d U := by simp [nnrealListSumDef]
    have aux_sym_903 : zmodDef_159 S n (nnrealListSumDef (a :: l) d U) Z (some v) =
        zmodDef_159 S n (nnrealListSumDef l d U) Z (some v) ⊞₂ zmodDef_34 S n (aux_sym_10075 (d a) (U a)) Z v := by
      rw [hsum, aux_eq_lem_12746 S h_step_31216 h_step_16490 aux_sym_5944, aux_sym_7494]
      rfl
    have h_step_8739 : aux_sym_6129 (zmodDef_159 S n (nnrealListSumDef l d U) Z (some v)) (zmodDef_34 S n (aux_sym_10075 (d a) (U a)) Z v) = 0 := by
      have h1 := aux_eq_lem_2989 S h_step_16490 h_step_31216 aux_sym_5944 (some v)
      rw [show zmodDef_34 S n (aux_sym_10075 (d a) (U a)) Z v = zmodDef_159 S n (aux_sym_10075 (d a) (U a)) Z (some v) from rfl, h1,
        sum_eq_of_measurable_nnreal_lem_3 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_step_31216]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact eq_zero_of_nnreal_lem_57 (aux_sym_6465 k (hsub k hk) a aux_sym_10627 fun h => aux_sym_8854 (h ▸ hk)) _ _
    have hpos : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (nnrealListSumDef l d U) Z (some v))) (τ a) :=
      (hτ a aux_sym_10627).pos _ ((aux_lem_4526 S h_step_16490 aux_sym_5944 (some v)).aux_lem_32935 aux_sym_5944.1)
    have h_step_45986 := aux_le_lem_8048 S hW (hU a aux_sym_10627) (hUI a aux_sym_10627) aux_sym_5944 (hd a aux_sym_10627) (hgd a aux_sym_10627) (hτ a aux_sym_10627) hw
      (z₀ := zmodDef_159 S n (nnrealListSumDef l d U) Z (some v)) (by rw [h_step_8739]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => aux_sym_6465 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, aux_sym_903]
    linarith

theorem sum_le_of_nnreal_list_lem_4 (hW : aux_sym_9833.auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    (aux_sym_6465 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, nnrealDef_51 n (d k)) (hfd : ∀ k ∈ l, AuxNs3837 p (aux_sym_10075 (d k) (U k)))
    (hgd : ∀ k ∈ l, nnrealDef_23 p (aux_sym_9676 (U k)) (aux_sym_10075 (d k) (U k))) {v : ℤ} {τ : ι → aux_sym_3096 p W.M}
    (hτ : ∀ k ∈ l, ZmodNnrealStruct2 S n (U k) Z v (d k) (τ k)) {w : aux_sym_3096 p W.M} (hw : w.AuxNs1207) :
    (l.map fun k => aux_sym_6129 (τ k) w).sum ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p none) (zmodDef_159 S n (nnrealListSumDef l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : auxDef_3059 n (nnrealListSumDef ([] : List ι) d U) := of_measurable_nnreal_lem_13 (p := p) [] (by simp) (by simp) (by simp)
    have hz : zmodDef_159 S n (nnrealListSumDef ([] : List ι) d U) Z none = 0 := by
      have h := eq_of_nnreal_lem_439 S h0 0 aux_sym_5944 none
      have e : (0 : ℝ≥0) • nnrealListSumDef ([] : List ι) d U = nnrealListSumDef ([] : List ι) d U := by simp [nnrealListSumDef]
      rw [e] at h
      simpa using h
    rw [hz, AuxNs4528.aux_eq_zero_lem_1836]
    simp
  | cons a l ih =>
    have aux_sym_8854 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have aux_sym_10627 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_step_31216 : auxDef_3059 n (aux_sym_10075 (d a) (U a)) := of_measurable_nnreal_lem_25 (hd a aux_sym_10627) (hU a aux_sym_10627).measurableSet (hUI a aux_sym_10627)
    have h_step_16490 : auxDef_3059 n (nnrealListSumDef l d U) := of_measurable_nnreal_lem_13 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : nnrealListSumDef (a :: l) d U = aux_sym_10075 (d a) (U a) + nnrealListSumDef l d U := by simp [nnrealListSumDef]
    have aux_sym_903 : zmodDef_159 S n (nnrealListSumDef (a :: l) d U) Z none =
        zmodDef_159 S n (nnrealListSumDef l d U) Z none ⊞₂ zmodDef_173 S n (aux_sym_10075 (d a) (U a)) Z := by
      rw [hsum, aux_eq_lem_12746 S h_step_31216 h_step_16490 aux_sym_5944, aux_sym_7494]
      rfl
    have h_step_8739 : aux_sym_6129 (zmodDef_159 S n (nnrealListSumDef l d U) Z none) (zmodDef_173 S n (aux_sym_10075 (d a) (U a)) Z) = 0 := by
      have h1 := aux_eq_lem_2989 S h_step_16490 h_step_31216 aux_sym_5944 none
      rw [show zmodDef_173 S n (aux_sym_10075 (d a) (U a)) Z = zmodDef_159 S n (aux_sym_10075 (d a) (U a)) Z none from rfl, h1,
        sum_eq_of_measurable_nnreal_lem_3 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_step_31216]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact eq_zero_of_nnreal_lem_57 (aux_sym_6465 k (hsub k hk) a aux_sym_10627 fun h => aux_sym_8854 (h ▸ hk)) _ _
    have hpos : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (nnrealListSumDef l d U) Z none)) (τ a) :=
      (hτ a aux_sym_10627).pos _ ((aux_lem_4526 S h_step_16490 aux_sym_5944 none).aux_lem_32935 aux_sym_5944.1)
    have h_step_45986 := le_of_zmod_nnreal_lem_11 S hW (hU a aux_sym_10627) (hUI a aux_sym_10627) aux_sym_5944 (hd a aux_sym_10627) (hfd a aux_sym_10627) (hgd a aux_sym_10627) (hτ a aux_sym_10627) hw
      (z₀ := zmodDef_159 S n (nnrealListSumDef l d U) Z none) (by rw [h_step_8739]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => aux_sym_6465 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, aux_sym_903]
    have aux_sym_2202 : AuxNs269.aux_sym_283 p none = OnePoint.infty := rfl
    rw [aux_sym_2202] at ih'
    rw [aux_sym_2202]
    linarith

end aux_sym_10207.AuxNs829.AuxNs6437
