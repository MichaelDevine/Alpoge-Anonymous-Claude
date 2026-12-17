module
public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureZmodNnrealLe13

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.AuxNs5463.ZmodDistNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

namespace ZmodDistNs3

theorem aux_le_lem_5611 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  linarith [(sc.aux_sym_7862 P hP).2]

def zmodDef_37 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.aux_sym_4055 a Q) ≃ Box (e.aux_sym_4055 a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.aux_sym_4055 a Q (e.up π))))

theorem zmod_eq_lem_203 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.aux_sym_4055 a Q)) :
    zmodDef_37 e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.aux_sym_4055 a Q (e.up π))) := by
  simp [zmodDef_37]

theorem aux_lem_19588 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (π : Pl)
    {X : aux_sym_1797 → Box (e.aux_sym_4055 a Q)} (hX : AuxNs2909 X) {W : aux_sym_1797 → ZMod a} (h_step_50407 : Indep W X) :
    AuxNs2909 (fun o => zmodDef_37 e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => zmodDef_37 e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.aux_sym_4519 hX h_step_50407.symm (zmodDef_37 e a π)
  exact ⟨(aux_iff_lem_1763.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem of_zmod_lem_69 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.aux_sym_4055 a Q α)]
    (π : Pl) {X : aux_sym_1797 → Box (e.aux_sym_4055 a Q)} (hX : AuxNs2909 X) {W : aux_sym_1797 → ZMod a} (hW : AuxNs2909 W) (h_step_50407 : Indep W X) :
    Indep (fun o => zmodDef_37 e a π (W o) (X o) (e.up π)) (fun o => zmodDef_76 e a π (X o)) := by
  classical
  have hqa : e.aux_sym_4055 a Q (e.up π) = a * Q (e.up π) := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]
  have hdvd : a ∣ e.aux_sym_4055 a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have aux_sym_8036 : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.aux_sym_4055 a Q) × ZMod a →
      ZMod (e.aux_sym_4055 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.aux_sym_4055 a Q β))) :=
    fun p => (zmodDef_37 e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, zmod_eq_lem_203, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.aux_sym_4055 a Q) × ZMod a) = Fintype.card
      (ZMod (e.aux_sym_4055 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.aux_sym_4055 a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h_step_16059 : AuxNs2909 (aux_sym_352 X W) := aux_sym_3104.2 ⟨hX, hW, h_step_50407.symm⟩
  have hΨ : AuxNs2909 (aux_sym_352 (fun o => zmodDef_37 e a π (W o) (X o) (e.up π))
      (aux_sym_352 (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    aux_sym_1069.aux_lem_17925 h_step_16059 Ψ
  refine (aux_sym_3104.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, aux_sym_8036⟩
  have aux_sym_3024 : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [zmodDef_76, aux_sym_6449.auxDef_2378]
  rw [hlo, aux_sym_3024]

end ZmodDistNs3

theorem le_of_log_nnreal_lem_6 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2) (hT : aux_sym_7357.auxDef_12108 sc) (hlo : 3 ≤ sc.lo)
    (h_step_26816 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α))
    (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) (X : aux_sym_1797 → Box (e.aux_sym_4055 a Q)) (hX : AuxNs2909 X) (π : Pl) :
    -(50 * sc.e * aux_sym_2804 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o)))) ≤
      aux_sym_6129 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π)))
        ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := h_step_26397.1; omega⟩
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := (aux_iff_lem_1763.1 hX).1
  have hqa : e.aux_sym_4055 a Q (e.up π) = a * Q (e.up π) := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]
  obtain ⟨W, h_step_29740, h_step_50407⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (ZMod a) hX.1
  have h_step_44610 : Loc W := h_step_29740.1
  obtain ⟨h_step_26926, h_step_14257⟩ := ZmodDistNs3.aux_lem_19588 π hX h_step_50407
  have h_step_20373 := ZmodDistNs3.of_zmod_lem_69 π hX h_step_29740 h_step_50407
  have aux_sym_8976 : AuxNs2909 fun o => zmodDef_76 e a π (X o) := aux_lem_24513 (aux_lem_18844 e h_step_26397 π) X hX
  have h_step_50614 : auxDef_10189 (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have h_step_41265 : auxDef_10189 (fun o => zmodDef_76 e a π (X o)) X := fun ω ω' h => congrArg (fun x => zmodDef_76 e a π x) h
  have h_step_10444 : aux_sym_34 X ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toAuxStruct96.toAuxStruct302.fix _ (h_step_18364 _)).mono h_step_50614
  have h_step_36046 : aux_sym_34 (fun o => zmodDef_76 e a π (X o)) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) :=
    (h_step_42737 π).toAuxStruct96.toAuxStruct302.fix _ aux_sym_8976
  have h_step_34520 : aux_sym_34 (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toAuxStruct96.toAuxStruct302.fix _ h_step_26926
  have h_step_10742 : AuxNs3846 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) :=
    aux_lem_25551 w.A.prod ((J' (e.up π)).toAuxStruct96.toAuxStruct302.mean _ h_step_26926)
  have h_step_45346 : AuxNs3846 (aux_sym_9505 w.A.toAuxStruct53 W) := aux_lem_13361 h_step_44610
  have h_step_10659 : aux_sym_34 W (aux_sym_9505 w.A.toAuxStruct53 W) := aux_sym_9660 h_step_44610
  have h_step_44927 := aux_sym_4366.aux_eq_lem_10659 h_step_50407 h_step_45346 h_step_10659 h_step_10444 (h_step_36046.mono h_step_41265)
  have h_step_54836 : aux_sym_6129 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π)))
      ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) = 0 := by
    have := aux_sym_4366.aux_eq_lem_10659 h_step_20373 h_step_10742 h_step_34520 (aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _) h_step_36046
    simpa only [aux_sym_4274, aux_eq_zero_lem_1076] using this
  have h_step_25854 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 W) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) = 0 := by
    have := aux_sym_4366.aux_eq_lem_10659 (h_step_50407.mono (fun _ _ h => h) h_step_41265) h_step_45346 h_step_10659 (aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _) h_step_36046
    simpa only [aux_sym_4274, aux_eq_zero_lem_1076] using this
  have h_step_54692 := aux_lem_27896 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o)))
    ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π)))
    (aux_sym_9505 w.A.toAuxStruct53 W)
  rw [aux_sym_876 _ ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y _), aux_sym_876 _ (aux_sym_9505 w.A.toAuxStruct53 W), h_step_54836, h_step_25854,
    aux_sym_876] at h_step_54692
  have hpr : aux_sym_297 (fun o => aux_sym_1850 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * aux_sym_1850 (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, aux_sym_1850 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * aux_sym_1850 (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.aux_sym_4055 a Q (e.up π) - 1 : ℕ)) : ZMod (e.aux_sym_4055 a Q (e.up π))) := by
      intro o ho
      by_contra aux_sym_8036
      apply ho
      have aux_sym_6589 := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.aux_sym_4055 a Q (e.up π) - 1 := fun h => aux_sym_8036 (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have h_step_25517 : a ≤ e.aux_sym_4055 a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.aux_sym_4055 a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.aux_sym_4055 a Q (e.up π) := by omega
      have h_step_53430 : (ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [ZmodDistNs3.zmod_eq_lem_203, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [aux_sym_1850, h_step_53430]
      push_cast
      ring
    calc _ ≤ aux_sym_297 (fun o => X o (e.up π) = (((e.aux_sym_4055 a Q (e.up π) - 1 : ℕ)) : ZMod (e.aux_sym_4055 a Q (e.up π)))) :=
          AuxNs325.aux_le_lem_3747 hsub
      _ = 1 / Fintype.card (ZMod (e.aux_sym_4055 a Q (e.up π))) := (h_step_18364 _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have aux_sym_2439 : (0 : ℝ) < e.aux_sym_4055 a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h_step_24901 := (J' (e.up π)).hat
        have h_step_40752 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (ZmodDistNs3.aux_le_lem_5611 sc)
        rw [div_le_div_iff₀ aux_sym_2439 (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := AuxNs204.dist_le_of_zmod_coprime_lem w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) h_step_44610 hcard h_step_26926 h_step_14257 (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (h_step_18364 _) hpr
  have hA : 0 ≤ aux_sym_6129 (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := by linarith [h_step_54692]
  have hB : aux_sym_6129 (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) - aux_sym_6129 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) ≤
      dist (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) * aux_sym_2804 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := by
    have h5 : aux_sym_6129 (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) = aux_sym_6129 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := by
      rw [aux_sym_7494]; exact h_step_44927
    have hq := dist_le_lem_38 (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) 0
    rw [aux_eq_zero_lem_235, aux_eq_zero_lem_235, h5] at hq
    have h_step_14260 : dist ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) 0 = aux_sym_2804 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := rfl
    rw [h_step_14260] at hq
    linarith
  have hC : dist (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => ZmodDistNs3.zmodDef_37 e a π (W o) (X o) (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 W)) * aux_sym_2804 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) ≤ 50 * sc.e * aux_sym_2804 ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (aux_sym_6881 _)
  linarith

end aux_sym_10207.aux_sym_5838.AuxNs6233.AuxNs5463.ZmodDistNs2
