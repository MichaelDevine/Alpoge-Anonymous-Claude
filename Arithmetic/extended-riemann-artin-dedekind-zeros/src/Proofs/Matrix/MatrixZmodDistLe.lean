module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Matrix.MatrixZmodNnreal4
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.ZMod.ZmodPrimeNnreal30
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.MatrixZmodNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs aux_sym_10207.AuxNs3105

theorem dist_sum_le_of_finset_lem_11 {w : aux_sym_9833.AuxNs1686} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_eq_lem_52 {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 : Type} [Fintype Pl] [Fintype h_step_43816] {K : Set w.A.M.F}
    (hK : AuxNs938 K) (x : Pl → w.A.M.F) (y : h_step_43816 → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    aux_sym_4518 Finset.univ (Sum.elim x y) = aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ y := by
  have hxK : aux_sym_4518 Finset.univ x ∈ K := aux_sym_9833.mem_of_finset_lem_69 hK _ fun π _ => hx π
  have h_step_15471 : aux_sym_4518 Finset.univ y ∈ K := aux_sym_9833.mem_of_finset_lem_69 hK _ fun i _ => hy i
  have h2 := finset_eq_lem_70 ![aux_sym_4518 Finset.univ x, aux_sym_4518 Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.eq_of_finset_sum_lem_3 (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact h_step_15471
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [aux_sym_4366.sum_eq_lem_800 hK hz fun π _ => hx π, aux_sym_4366.sum_eq_lem_800 hK hz fun i _ => hy i]

def auxDef_2609 {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ) : Pl ⊕ h_step_43816 → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem card_of_zmod_dist_lem {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)]
    (h_step_26397 : e.AuxNs1035 a Q) (J' : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α))) (h_step_42737 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : aux_sym_1797 → Box (e.aux_sym_4055 a Q), AuxNs2909 X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (h_step_42737 π).Y (fun o => zmodDef_76 e a π (X o))) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))) ≤ e₁) :
    aux_sym_7087 (nnreal_aux 1 e.auxDef_439 (aux_sym_7421 e h_step_26397 J' h_step_42737)) (nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (aux_iff_lem_1763 (E := fun α o => X o α)).mp hX
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := hU.1
  have hG : AuxNs2909 fun o => aux_sym_175 e (e.aux_sym_4055 a Q) (X o) := aux_sym_1069.aux_lem_17925 hX (zmodDef_12 e (e.aux_sym_4055 a Q))
  have hB := (aux_iff_lem_1763 (E := fun β o => aux_sym_175 e (e.aux_sym_4055 a Q) (X o) β)).mp hG
  set Z : ∀ β, aux_sym_1797 → aux_sym_788 e (e.aux_sym_4055 a Q) β := fun β o => aux_sym_175 e (e.aux_sym_4055 a Q) (X o) β with h_step_28647
  have h_step_42346 : AuxNs2970 Z := hB.2
  have h_step_55667 : ∀ π, auxDef_10189 (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have h_step_22647 : ∀ π, auxDef_10189 (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have h_step_20710 : ∀ π, auxDef_10189 (fun o => zmodDef_76 e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := h_step_55667 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := h_step_22647 π ω ω' hω
    simp only [zmodDef_76, aux_sym_6449.auxDef_2378, h1, h2]
  have fId : ∀ i, auxDef_10189 (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with h_step_37092
  set aux_sym_3452 : Pl → w.A.M.F := fun π => (h_step_42737 π).Y fun o => zmodDef_76 e a π (X o) with h_step_33268
  have h_step_10444 : ∀ α, aux_sym_34 (fun o => X o α) (u α) := fun α => (J' α).fix _ (h_step_18364 α)
  have hum : ∀ α, (u α).aux_sym_181 = 0 := fun α => (J' α).mean _ (h_step_18364 α)
  have h_step_46843 : ∀ π, AuxNs2909 fun o => zmodDef_76 e a π (X o) := fun π =>
    aux_lem_24513 (aux_lem_18844 e h_step_26397 π) X hX
  have h_step_30964 : ∀ π, aux_sym_34 (fun o => zmodDef_76 e a π (X o)) (aux_sym_3452 π) := fun π => (h_step_42737 π).fix _ (h_step_46843 π)
  set fr : Pl ⊕ h_step_43816 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ aux_sym_3452 π) (fun i => u (e (Sum.inr i)))
    with h_step_25544
  set pr : Pl ⊕ h_step_43816 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with h_step_20063
  have hfr : ∀ β, (fr β).aux_sym_181 = 0 ∧ aux_sym_34 (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (aux_sym_254 (proj (e.up π)) (aux_lem_12811 _) (J' (e.up π)))
          (aux_sym_254 (zmodDef_76 e a π) (aux_lem_18844 e h_step_26397 π) (h_step_42737 π))).mean X hX,
        (aux_lem_5172 _).1.box _ ((h_step_10444 _).mono (h_step_55667 π)) _ ((h_step_30964 π).mono (h_step_20710 π))⟩
    · exact ⟨hum _, (h_step_10444 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).aux_sym_181 = 0 ∧ aux_sym_34 (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (aux_sym_254 (proj (e.up π)) (aux_lem_12811 _) (J' (e.up π)))
          (aux_sym_254 (proj (e.lo π)) (aux_lem_12811 _) (J' (e.lo π)))).mean X hX,
        (aux_lem_5172 _).1.box _ ((h_step_10444 _).mono (h_step_55667 π)) _ ((h_step_10444 _).mono (h_step_22647 π))⟩
    · exact ⟨hum _, (h_step_10444 _).mono (fId i)⟩
  have h_step_42943 : ∀ π, ¬ e.auxDef_6190 (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [aux_sym_6449.lo, aux_sym_6449.up] at hπ'
  have h_step_43376 : ∀ i, ¬ e.auxDef_6190 (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [aux_sym_6449.lo] at hπ'
  have h_step_15150 : ∀ π, e.auxDef_6190 (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, aux_sym_1797 → ZMod (e.aux_sym_4055 a Q (auxDef_2609 e β)) := fun β o => X o (auxDef_2609 e β) with h_step_49860
  have h_step_25688 : ∀ β, Loc (V β) := fun β => hU.2.1 (auxDef_2609 e β)
  have h_step_4081 : ∀ β, auxDef_10189 (V β) (Z β) := by
    rintro (π | i)
    · exact h_step_55667 π
    · exact fId i
  have h_step_51990 : AuxNs2970 V := AuxNs2970.aux_lem_11121 h_step_42346 h_step_4081
  set aux_sym_1963 : Pl ⊕ h_step_43816 → w.A.M.F := fun β => aux_sym_9505 w.A.toAuxStruct53 (V β) with h_step_53694
  have h_step_9177 : ∀ β, (aux_sym_1963 β).aux_sym_181 = 0 ∧ aux_sym_34 (Z β) (aux_sym_1963 β) := fun β =>
    ⟨aux_eq_zero_lem_1234 w.A.toAuxStruct53 (h_step_25688 β), (aux_sym_9660 (h_step_25688 β)).mono (h_step_4081 β)⟩
  have aux_sym_2568 : aux_sym_9505 w.A.toAuxStruct53 (fun o => e.auxDef_439 (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o β => V β o) := by
    refine AuxNs4172.aux_eq_lem_2849 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.auxDef_439 (X ω) (e.up π) = e.auxDef_439 (X ω') (e.up π)
          simp only [aux_sym_6449.auxDef_439, if_neg (h_step_42943 π)]
          exact congrFun hω (Sum.inl π)
        · show e.auxDef_439 (X ω) (e.lo π) = e.auxDef_439 (X ω') (e.lo π)
          simp only [aux_sym_6449.auxDef_439, if_pos (h_step_15150 π)]
      · show e.auxDef_439 (X ω) (e (Sum.inr i)) = e.auxDef_439 (X ω') (e (Sum.inr i))
        simp only [aux_sym_6449.auxDef_439, if_neg (h_step_43376 i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [aux_sym_6449.auxDef_439, if_neg (h_step_42943 π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [aux_sym_6449.auxDef_439, if_neg (h_step_43376 i)] at h1
        exact h1
  have aux_sym_4641 : aux_sym_9505 w.A.toAuxStruct53 (fun o β => V β o) = aux_sym_4518 Finset.univ aux_sym_1963 := (finset_eq_lem_162 w.A h_step_51990 h_step_25688).symm
  have hframe : (aux_sym_7421 e h_step_26397 J' h_step_42737).Y X = aux_sym_4518 Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_42346 (x := fr) fun β => ⟨aux_lem_17726 (hfr β).1, (hfr β).2⟩
    rw [h_step_25544, finset_eq_lem_52 hK (fun π => u (e.up π) ⊞₂ aux_sym_3452 π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (aux_decl_1011 _).Y X ⊞₂ (aux_decl_1011 _).Y X = _
    rw [finset_eq_lem_16, finset_eq_lem_16]
    rfl
  have aux_sym_8200 : (AuxStruct302.aux_decl_151 J').Y X = aux_sym_4518 Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hU.2 (x := u) fun α => ⟨aux_lem_17726 (hum α), h_step_10444 α⟩
    show aux_sym_4518 Finset.univ u = _
    refine hK.eq_of_finset_sum_lem_3 (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (aux_sym_2044 h_step_42346 hfr h_step_9177).1
  have r2 := (aux_sym_2044 h_step_42346 hpr h_step_9177).1
  show dist ((aux_sym_7421 e h_step_26397 J' h_step_42737).Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => e.auxDef_439 (X o)))
      ((AuxStruct302.aux_decl_151 J').Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => e.auxDef_439 (X o))) ≤ _
  rw [one_smul, aux_sym_2568, aux_sym_4641, hframe, aux_sym_8200, r1, r2]
  refine (dist_sum_le_of_finset_lem_11 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ h_step_23829 : Pl, e₁ + ∑ _i : h_step_43816, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end aux_sym_10207.aux_sym_5838.AuxNs6233.MatrixZmodNs2
