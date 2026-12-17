module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureZmodDist52
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs6307
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777

def logSqrtCardDef_10 : Prop :=
  ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → aux_sym_2427} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, aux_sym_7357.auxDef_12108 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : ZmodDistLogStruct2 w sc q ((P (d (Sum.inr b))).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ) →
    AuxStruct23 w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (AuxStruct23 w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem dist_sum_le_of_finset_lem_12 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem aux_eq_zero_lem_2090 {P : aux_sym_2427} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    integralNnrealFinsetDef n (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) = 0 := by
  have hs : P.aux_sym_3831 h η = fun _ _ => 0 := by
    funext j μ
    simp [aux_sym_2427.aux_sym_3831, hP]
  simp [hs, integralNnrealFinsetDef]

theorem sqrt_le_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {P : aux_sym_2427} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : ZmodDistLogStruct2 w sc q (P.aux_sym_3831 h η)} (hζ : aux_sym_7357.ZmodNnrealStruct ζ) (X : aux_sym_1797 → ZMod q)
    (hX : AuxNs2909 X) : aux_sym_2804 (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.aux_sym_9005 X hX
  rw [aux_eq_zero_lem_2090 hP, sub_zero] at h1
  have h2 : aux_sym_2804 (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc aux_sym_2804 (ζ.Y X) ≤ |aux_sym_2804 (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem aux_lem_1261 : logSqrtCardDef_10 := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => ZmodDistLogStruct2 w sc q ((P α).aux_sym_3831 h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := aux_sym_7357.zmodDef_52 d.symm st.y, rat := aux_lem_9576 _ st.rat, aux_sym_3679 := ?_ }⟩
  intro X hX
  obtain ⟨h_step_45997, h_step_33693⟩ := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (fun o => X o α) (x α) :=
    fun α => ⟨aux_lem_17726 ((ζ α).mean _ (h_step_45997 α)), (ζ α).fix _ (h_step_45997 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := aux_mem_lem_1470 h_step_33693 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have h_step_38497 : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : aux_sym_4518 Finset.univ x0 = aux_sym_4518 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.eq_of_finset_sum_lem_3 h_step_38497 (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, aux_eq_zero_lem_235]
  let X' : aux_sym_1797 → Box fun _ : σ' => q := fun o => (aux_sym_7357.zmodDef_107 d.symm (fun _ => q) (X o)).1
  have hX' : AuxNs2909 X' := aux_lem_24513 (aux_sym_7357.zmod_lem_128 d.symm) X hX
  have h_step_42453 := st.aux_sym_3679 X' hX'
  have aux_sym_2202 : (AuxStruct302.aux_decl_151 fun a => (st.ζ a).toAuxStruct302).Y X' = aux_sym_4518 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show aux_sym_4518 _ _ = _
    refine aux_eq_lem_11186 fun a _ => ?_
    simp only [x, hζ]
    rfl
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_step_41736 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := sqrt_le_of_zmod_lem (hP0 b) (good (d (Sum.inr b))) _ (h_step_45997 (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => h_step_41736 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (aux_sym_4518 Finset.univ x) ≤ _
  rw [aux_sym_2202] at h_step_42453
  calc dist (st.y.Y X') (aux_sym_4518 Finset.univ x)
      ≤ dist (st.y.Y X') (aux_sym_4518 Finset.univ x0) + dist (aux_sym_4518 Finset.univ x0) (aux_sym_4518 Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((dist_sum_le_of_finset_lem_12 _ _ _).trans hsum)
        rw [e1]
        exact h_step_42453
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end aux_sym_10207.AuxNs4777.AuxNs6307
