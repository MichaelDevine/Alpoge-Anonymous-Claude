module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureZmodNnreal24
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs43

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_4249.aux_sym_1256.aux_sym_1069

private theorem aux_lem_21894 {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, aux_sym_1797 → Γ α}
    (hY : AuxNs2970 Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, aux_sym_1797 → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : AuxNs2970 X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.aux_lem_24768
  let I' : κ → Finset aux_sym_247 := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : AuxNs2970 fun k => aux_decl_574 g (X k) := by
    refine of_finset_lem_367 (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have aux_sym_398 : Loc fun ω => ∀ k, X k ω = c k := (Loc.aux_decl_151 hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, aux_decl_574 g (X k) ω = c k) = aux_decl_574 g (fun ω => ∀ k, X k ω = c k) from rfl,
    aux_eq_lem_7317 g aux_sym_398] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => aux_decl_574 g (X k) ω = c k) = aux_decl_574 g (fun ω => X k ω = c k) from rfl]
  exact aux_eq_lem_7317 g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem sum_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h_step_10233 : AuxNs2909 (aux_sym_352 B' Z)) :
    aux_sym_6129 ((zmodDef_145 e J u).Y (fun o => zmodDef_292 (B' o) (Z o))) (aux_sym_9505 w.A.toAuxStruct53 B') =
      ∑ π, aux_sym_6129 ((zmodDef_145 AuxNs4137.auxDef_8470 (fun i => J (AuxNs4137.auxDef_1851 e π i)) u).Y
          (fun o => zmodDef_292 (fun i => B' o (AuxNs4137.auxDef_1851 e π i)) (fun i => Z o (AuxNs4137.auxDef_1851 e π i))))
          (aux_sym_9505 w.A.toAuxStruct53 fun o i => B' o (AuxNs4137.auxDef_1851 e π i)) +
        ∑ i : h_step_43816, aux_sym_6129 ((J (e (Sum.inr i))).Y (fun o => zmodDef_292 (B' o) (Z o) (e (Sum.inr i))))
          (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : aux_sym_1797 → Box Q := fun o => zmodDef_292 (B' o) (Z o) with h_step_49860
  have hV : AuxNs2909 V := AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ h_step_10233
  have hS : AuxNs2909 fun o => e.aux_sym_4519 u (V o) := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) _ hV
  set aux_sym_2741 : ∀ α, aux_sym_1797 → ZMod (Q α) := fun α o => e.aux_sym_4519 u (V o) α with hXs
  have h_step_53 := aux_iff_lem_1763.1 (show AuxNs2909 fun ω α => aux_sym_2741 α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (aux_sym_2741 α) with h_step_5469
  have h_step_14239 : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (aux_sym_2741 α) (x α) := fun α =>
    ⟨aux_lem_17726 ((J α).mean _ (h_step_53.1 α)), (J α).fix _ (h_step_53.1 α)⟩
  obtain ⟨𝒦, h_step_11735, h_step_36453, -⟩ := aux_mem_lem_1470 h_step_53.2 h_step_14239
  have h_step_24901 : (zmodDef_145 e J u).Y V = aux_sym_4518 Finset.univ x := rfl
  let aux_sym_7739 : Pl ⊕ h_step_43816 → w.A.M.F := fun k =>
    Sum.elim (fun π => aux_sym_4518 Finset.univ fun i : Fin 2 => x (AuxNs4137.auxDef_1851 e π i)) (fun i => x (e (Sum.inr i))) k
  have h_step_15376 : ∀ k, aux_sym_7739 k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact h_step_11735.aux_mem_lem_868 fun i _ => h_step_36453 _
    | inr i => exact h_step_36453 _
  have hreg : aux_sym_4518 Finset.univ x = aux_sym_4518 Finset.univ aux_sym_7739 := by
    refine h_step_11735.eq_of_finset_sum_lem_3 (fun α _ => h_step_36453 α) (fun k _ => h_step_15376 k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [aux_sym_7739, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [h_step_11735.sum_lem_175 hz fun i _ => h_step_36453 _]
    rfl
  let h_step_18115 : Pl ⊕ h_step_43816 → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (AuxNs4137.auxDef_1851 e π i))) ×
      (∀ i : Fin 2, ZMod (N (AuxNs4137.auxDef_1851 e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let h_step_54834 : ∀ k, aux_sym_1797 → h_step_18115 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (AuxNs4137.auxDef_1851 e π i)), (fun i => Z o (AuxNs4137.auxDef_1851 e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let h_step_40567 : Pl ⊕ h_step_43816 → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (AuxNs4137.auxDef_1851 e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let aux_sym_8534 : ∀ k, aux_sym_1797 → h_step_40567 k := fun k => match k with
    | .inl π => fun o i => B' o (AuxNs4137.auxDef_1851 e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have h_step_53170 : AuxNs2909 fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact aux_lem_17925 h_step_10233 f
  have hY := (aux_iff_lem_1763.1 h_step_53170).2
  have h_step_46249 : Loc (aux_sym_352 B' Z) := h_step_10233.1
  have h_step_45649 : ∀ k, auxDef_10189 (h_step_54834 k) (aux_sym_352 B' Z) := by
    intro k ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω (AuxNs4137.auxDef_1851 e π i))) =
        ((fun i => B' ω' (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω' (AuxNs4137.auxDef_1851 e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have h_step_54154 : ∀ k, Loc (h_step_54834 k) := fun k => h_step_46249.aux_decl_1006 (h_step_45649 k)
  have h_step_6856 : AuxNs2970 h_step_54834 := by
    refine aux_lem_21894 hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) h_step_54834 h_step_54154 ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (AuxNs4137.auxDef_1851 e π i) = B' ω' (AuxNs4137.auxDef_1851 e π i) ∧
          Z ω (AuxNs4137.auxDef_1851 e π i) = Z ω' (AuxNs4137.auxDef_1851 e π i) := fun i => by
        have := h (AuxNs4137.auxDef_1851 e π i) (by simp [AuxNs4137.auxDef_1851])
        simpa using this
      show ((fun i => B' ω (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω (AuxNs4137.auxDef_1851 e π i))) =
        ((fun i => B' ω' (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω' (AuxNs4137.auxDef_1851 e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have h_step_45434 : ∀ k, auxDef_10189 (aux_sym_8534 k) (h_step_54834 k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω (AuxNs4137.auxDef_1851 e π i))) =
        ((fun i => B' ω' (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω' (AuxNs4137.auxDef_1851 e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have h_step_23733 : AuxNs2970 aux_sym_8534 := AuxNs2970.aux_lem_11121 h_step_6856 h_step_45434
  have h_step_16020 : ∀ k, Loc (aux_sym_8534 k) := fun k => (h_step_54154 k).aux_decl_1006 (h_step_45434 k)
  have h_step_43326 : aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_4518 Finset.univ fun k => aux_sym_9505 w.A.toAuxStruct53 (aux_sym_8534 k) := by
    rw [aux_sym_9833.finset_eq_lem_162 w.A h_step_23733 h_step_16020]
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have h_step_53465 : ∀ π, ¬ e.auxDef_12998 (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_step_4766 : ∀ i, ¬ e.auxDef_12998 (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_step_37938 : ¬ AuxNs4137.auxDef_8470.auxDef_12998 (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have h_step_46747 : ∀ π, (zmodDef_145 AuxNs4137.auxDef_8470 (fun i => J (AuxNs4137.auxDef_1851 e π i)) u).Y
      (fun o => zmodDef_292 (fun i => B' o (AuxNs4137.auxDef_1851 e π i)) (fun i => Z o (AuxNs4137.auxDef_1851 e π i))) =
      aux_sym_7739 (Sum.inl π) := by
    intro π
    refine aux_eq_lem_11186 fun i _ => ?_
    show (J (AuxNs4137.auxDef_1851 e π i)).Y _ = (J (AuxNs4137.auxDef_1851 e π i)).Y (aux_sym_2741 (AuxNs4137.auxDef_1851 e π i))
    congr 1
    funext o
    fin_cases i
    · exact (aux_sym_6449.zmod_eq_lem_116 AuxNs4137.auxDef_8470 u _ ()).trans (aux_sym_6449.zmod_eq_lem_116 e u (V o) π).symm
    · exact (aux_sym_6449.aux_eq_lem_869 AuxNs4137.auxDef_8470 u _ 1 h_step_37938).trans
        (aux_sym_6449.aux_eq_lem_869 e u (V o) (e.lo π) (h_step_53465 π)).symm
  have h_step_47806 : ∀ i, (J (e (Sum.inr i))).Y (fun o => zmodDef_292 (B' o) (Z o) (e (Sum.inr i))) = aux_sym_7739 (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (aux_sym_2741 (e (Sum.inr i)))
    congr 1
    funext o
    exact (aux_sym_6449.aux_eq_lem_869 e u (V o) (e (Sum.inr i)) (h_step_4766 i)).symm
  have h_step_35884 : ∀ π, AuxNs2909 fun o => zmodDef_292 (fun i => B' o (AuxNs4137.auxDef_1851 e π i))
      (fun i => Z o (AuxNs4137.auxDef_1851 e π i)) := fun π =>
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := fun i => Q (AuxNs4137.auxDef_1851 e π i))
      (N := fun i => N (AuxNs4137.auxDef_1851 e π i))) _ (AuxNs4137.aux_lem_33160 e h_step_10233 π)
  have h_step_1174 := (aux_iff_lem_1763.1 (show AuxNs2909 fun ω α => V ω α from hV)).1
  have hx : ∀ k, (aux_sym_7739 k).aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (h_step_54834 k) (aux_sym_7739 k) := by
    intro k
    cases k with
    | inl π =>
      rw [← h_step_46747 π]
      refine ⟨AuxStruct302.mean _ _ (h_step_35884 π), (AuxStruct302.fix _ _ (h_step_35884 π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω (AuxNs4137.auxDef_1851 e π i))) =
        ((fun i => B' ω' (AuxNs4137.auxDef_1851 e π i)), (fun i => Z ω' (AuxNs4137.auxDef_1851 e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show zmodDef_292 _ _ = zmodDef_292 _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← h_step_47806 i]
      refine ⟨AuxStruct302.mean _ _ (h_step_1174 _), (AuxStruct302.fix _ _ (h_step_1174 _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show zmodDef_292 (B' ω) (Z ω) (e (Sum.inr i)) = zmodDef_292 (B' ω') (Z ω') (e (Sum.inr i))
      simp only [zmodDef_292, h'.1, h'.2]
  have hy : ∀ k, (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_8534 k)).aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (h_step_54834 k) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_8534 k)) :=
    fun k => ⟨(w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_16020 k))).1, (aux_sym_9660 (h_step_16020 k)).mono (h_step_45434 k)⟩
  obtain ⟨-, -, hip⟩ := aux_sym_9833.aux_sym_2044 h_step_6856 hx hy
  rw [h_step_24901, hreg, h_step_43326, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [h_step_46747 π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [h_step_47806 i]; rfl

end aux_sym_10207.MeasureZmodNs43
