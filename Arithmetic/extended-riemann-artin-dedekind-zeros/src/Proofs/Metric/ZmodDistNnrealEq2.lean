module

public import Proofs.ZMod.ZmodNnrealEq3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

section aux_sym_1917
variable {w : aux_sym_9833.AuxNs1686} {Γ Δ Δ' : Type} [Fintype Γ]

theorem aux_eq_lem_8669 {β : aux_sym_1797 → Δ} (hβ : Loc β) {Z : aux_sym_1797 → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') :
    aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ (y ⊞₂ y') = (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ y) ⊞₂ y' :=
  (dist_eq_lem_62 h (aux_lem_13361 hβ) (aux_sym_9660 hβ) hy hy').2

theorem list_eq_lem_30 {ι : Type} (P : ι → AuxStruct302 w Γ) {B B' : aux_sym_1797 → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add aux_sym_256).Y B = ((l.map P).foldr add aux_sym_256).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, list_eq_lem_30 P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem dist_list_le_lem_2 {ι : Type} {β : aux_sym_1797 → Δ} (hβ : Loc β) (P : ι → AuxStruct302 w Γ) {B B' : aux_sym_1797 → Γ}
    (hB : AuxNs2909 B) (hB' : AuxNs2909 B') (h_step_6508 : Indep β B) (h_step_3096 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ ((l.map P).foldr add aux_sym_256).Y B)
          (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ ((l.map P).foldr add aux_sym_256).Y B') ≤
        dist (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ (P i₀).Y B) (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ (0 : w.A.M.F)) (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨aux_sym_5033, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : AuxStruct302 w Γ := (l.map P).foldr add aux_sym_256 with h_step_29834
    show dist (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (aux_sym_9505 w.A.toAuxStruct53 β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        list_eq_lem_30 P l fun j hj => hP j fun hji => aux_sym_5033 (hji ▸ hj)
      rw [aux_eq_lem_8669 hβ h_step_6508 ((P i).fix B hB) (R.fix B hB),
        aux_eq_lem_8669 hβ h_step_3096 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      simp
    · rw [aux_sym_7494 ((P i).Y B), aux_sym_7494 ((P i).Y B'),
        aux_eq_lem_8669 hβ h_step_6508 (R.fix B hB) ((P i).fix B hB),
        aux_eq_lem_8669 hβ h_step_3096 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      simpa using dist_list_le_lem_2 hβ P hB hB' h_step_6508 h_step_3096 i₀ hP l hnd

end aux_sym_1917

section Frame
variable {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)]

theorem dist_le_of_zmod_lem_10 (h_step_26397 : e.AuxNs1035 a Q) (J' : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α)))
    (h_step_42737 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π)))) {Δ : Type} {β : aux_sym_1797 → Δ} (hβ : Loc β) {B B' : aux_sym_1797 → Box (e.aux_sym_4055 a Q)}
    (hB : AuxNs2909 B) (hB' : AuxNs2909 B') (h_step_6508 : Indep β B) (h_step_3096 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (h_step_25159 : B' = fun o => auxDef_2243 e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((aux_sym_7421 e h_step_26397 J' h_step_42737).Y B ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β)
        ((aux_sym_7421 e h_step_26397 J' h_step_42737).Y B' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) ≤
      dist ((J' (e.up π₀)).Y (aux_sym_76 (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) := by
  set F := aux_sym_9505 w.A.toAuxStruct53 β with h_step_55963
  set P : Pl → AuxStruct302 w (Box (e.aux_sym_4055 a Q)) := fun π => add (aux_sym_254 (proj (e.up π)) (aux_lem_12811 _) (J' (e.up π)))
    (aux_sym_254 (zmodDef_76 e a π) (aux_lem_18844 e h_step_26397 π) (h_step_42737 π)) with h_step_28935
  set I : h_step_43816 → AuxStruct302 w (Box (e.aux_sym_4055 a Q)) := fun i =>
    aux_sym_254 (proj (e (Sum.inr i))) (aux_lem_12811 _) (J' (e (Sum.inr i))) with hId
  have h_step_34781 : aux_sym_7421 e h_step_26397 J' h_step_42737 = add (aux_decl_1011 P) (aux_decl_1011 I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have aux_sym_8976 : ∀ π, (fun o => zmodDef_76 e a π (B' o)) = fun o => zmodDef_76 e a π (B o) := by
    intro π; funext o
    simp only [h_step_25159, zmodDef_76]
    rw [aux_eq_lem_15786 e _ (hc o)]
  have aux_sym_10764 : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [h_step_25159]
    rw [aux_eq_lem_2386]
    simp [hπ]
  have h_step_47806 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [h_step_25159]
    rw [aux_eq_lem_14732]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (h_step_42737 π).Y (fun o => zmodDef_76 e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (h_step_42737 π).Y (fun o => zmodDef_76 e a π (B' o))
    rw [aux_sym_10764 π hπ, aux_sym_8976 π]
  have hI : (aux_decl_1011 I).Y B = (aux_decl_1011 I).Y B' :=
    list_eq_lem_30 I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [h_step_47806 i]
  rw [aux_sym_7494 _ F, aux_sym_7494 _ F, h_step_34781]
  show dist (F ⊞₂ ((aux_decl_1011 P).Y B ⊞₂ (aux_decl_1011 I).Y B)) (F ⊞₂ ((aux_decl_1011 P).Y B' ⊞₂ (aux_decl_1011 I).Y B')) ≤ _
  rw [aux_eq_lem_8669 hβ h_step_6508 ((aux_decl_1011 P).fix B hB) ((aux_decl_1011 I).fix B hB),
    aux_eq_lem_8669 hβ h_step_3096 ((aux_decl_1011 P).fix B' hB') ((aux_decl_1011 I).fix B' hB'), hI]
  refine le_trans (dist_lem_19 _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (dist_list_le_lem_2 hβ P hB hB' h_step_6508 h_step_3096 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := aux_sym_254 (proj (e.up π₀)) (aux_lem_12811 _) (J' (e.up π₀)) with aux_sym_6465
  set V := aux_sym_254 (zmodDef_76 e a π₀) (aux_lem_18844 e h_step_26397 π₀) (h_step_42737 π₀) with h_step_9243
  have hV : V.Y B = V.Y B' := by
    show (h_step_42737 π₀).Y (fun o => zmodDef_76 e a π₀ (B o)) = (h_step_42737 π₀).Y (fun o => zmodDef_76 e a π₀ (B' o))
    rw [aux_sym_8976 π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [aux_eq_lem_8669 hβ h_step_6508 (U.fix B hB) (V.fix B hB), aux_eq_lem_8669 hβ h_step_3096 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (dist_lem_19 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, aux_sym_7494 F, aux_sym_7494 F]
  have h_step_45126 : (fun o => B' o (e.up π₀)) = aux_sym_76 (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [h_step_25159, aux_sym_76, Function.comp]
    rw [aux_eq_lem_2386]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [h_step_45126]

end Frame

end aux_sym_10207.aux_sym_5838.AuxNs6233
