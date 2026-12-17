module
public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Topology.EventuallyContinuousDistLe
public import Proofs.ZMod.ZmodFinsetCard15
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Galois.GaloisNumberFieldZmodEq4
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Galois.GaloisNumberFieldDist3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544 aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_finset_lem_22 {E : AuxNs3964 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp [aux_sym_6440.aux_sym_8397]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, ih, hu, add_zero]

theorem aux_lem_7447 {E : AuxNs3964 L} (F : E.AuxNs1635) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have h_step_34892 : Loc (fun ω => (F.X.aux_sym_1535 ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.aux_sym_4795.1
  have key : ∀ ω ω', (F.X.aux_sym_1535 ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.aux_sym_1535 ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.aux_sym_7132 i ω = F.X.aux_sym_7132 i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.aux_sym_7132 i ω = F.X.aux_sym_7132 i ω' := fun i => by
      funext c
      simp only [aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_7132, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold aux_sym_141.AuxNs5544.AuxNs4832.T; rw [h1]
    | succ i ih =>
      funext c
      unfold aux_sym_141.AuxNs5544.AuxNs4832.T
      rw [ih, ha]
  refine ⟨h_step_34892.aux_decl_1006 fun ω ω' h => ?_, h_step_34892.aux_decl_1006 fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold aux_sym_141.AuxNs5544.AuxNs4832.δ aux_sym_141.AuxNs5544.AuxNs4832.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold aux_sym_141.AuxNs5544.AuxNs4832.H
    simp only [ha]

theorem aux_eq_zero_lem_1459 {E : AuxNs3964 L} (F : E.AuxNs1635) : (finsetDef_164 F).aux_sym_181 = 0 := by
  refine eq_zero_of_finset_lem_22 _ _ fun j => ?_
  have hm : (aux_sym_9505 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 (aux_lem_7447 F j).1)).1
  rw [aux_sym_6440.aux_sym_1080, hm, mul_zero]

theorem aux_eq_zero_lem_166 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) (hC : Loc C) :
    (finsetDef_405 F C).aux_sym_181 = 0 := by
  unfold finsetDef_405
  have hm : (aux_sym_9505 E.w.W C).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 hC)).1
  rw [aux_sym_6440.aux_eq_lem_2289, eq_zero_of_finset_lem_22 _ _ fun j => ?_, aux_sym_6440.aux_sym_1080, hm, mul_zero, add_zero]
  have hj : (aux_sym_9505 E.w.W (F.X.H j)).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 (aux_lem_7447 F j).2)).1
  rw [aux_sym_6440.aux_sym_1080, hj, mul_zero]

theorem aux_eq_zero_lem_694 {E : AuxNs3964 L} (F : E.AuxNs1635) : F.B.aux_sym_181 = 0 := by
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
    have h1 := (aux_sym_3104.1 (aux_sym_3104.1 h0).2.1).1
    exact (aux_iff_lem_1763.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  exact (E.ℛ.aux_sym_3123 (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353).aux_sym_181

theorem aux_lem_17513 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hU : AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {aux_sym_3336 : ℕ} (hr : F.S.r = aux_sym_3336 + 1) :
    AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : aux_sym_3336 < F.S.r := by omega
  have u1 : AuxNs2909 (fun ω => (F.X.aux_sym_81 (aux_sym_3336 + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine GaloisNumberFieldNs126.of_card_lem_86 (aux_sym_141.AuxNs5544.AuxNs451.aux_lem_18522 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [GaloisNumberFieldNs9.aux_iff_lem_792, GaloisNumberFieldNs9.aux_iff_lem_792]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have aux_sym_8753 : AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine GaloisNumberFieldNs126.of_card_lem_86 u1 (fun ω ω' => ⟨fun e => aux_sym_141.AuxNs5544.AuxNs413.aux_lem_6080 F.X aux_sym_3336 hj0 ω ω' e,
      fun e => aux_sym_141.AuxNs5544.AuxNs413.aux_lem_10669 F.X aux_sym_3336 hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_step_49477 : AuxNs2909 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((aux_sym_3104 (E := F.X.aux_sym_81 (aux_sym_3336 + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have aux_sym_5181 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (aux_sym_141.AuxNs5544.AuxNs4832.aux_lem_31658 F.X ω ω' e) (hC ω ω' e),
      fun e => h_step_17920 ω ω' e⟩
  have hcard := GaloisNumberFieldNs126.card_eq_lem_194 h_step_49477 hU aux_sym_5181
  refine GaloisNumberFieldNs126.of_card_lem_86 aux_sym_8753 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((aux_sym_5181 ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((aux_sym_5181 ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def auxDef_1717 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) (j : Fin F.S.r) :=
  aux_sym_352 (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem aux_lem_18849 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) {aux_sym_3336 : ℕ}
    (hr : F.S.r = aux_sym_3336 + 1)
    (hu3 : AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : AuxNs2909 (aux_sym_352 (fun ω => (F.X.δ j ω, F.X.H j ω)) (auxDef_1717 F C j)) := by
  let e0 : ((Fin (aux_sym_3336 + 1) → aux_sym_8728 E.w.D F.S.P) × ((k : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.aux_sym_11007 k))) ≃
      ((k : Fin F.S.r) → aux_sym_8728 E.w.D F.S.P × aux_sym_8728 E.w.D (F.S.aux_sym_11007 k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => aux_sym_8728 E.w.D F.S.P × aux_sym_8728 E.w.D (F.S.aux_sym_11007 k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact aux_sym_1069.aux_lem_17925 hu3 e

abbrev auxDef_11514 {E : AuxNs3964 L} (F : E.AuxNs1635) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem aux_eq_zero_lem_818 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) {aux_sym_3336 : ℕ}
    (hr : F.S.r = aux_sym_3336 + 1)
    (hu3 : AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (h_step_15425 : Loc C) (j : Fin F.S.r) :
    AuxNs305.AuxNs6591 E.w.toAuxStruct6 (auxDef_11514 F j) ∧ (auxDef_11514 F j).aux_sym_181 = 0 ∧ ∃ u' : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 u' ∧
      aux_sym_6440.aux_sym_9799 (auxDef_11514 F j) u' ∧ aux_sym_6440.AuxNs5301 (auxDef_11514 F j) u' (finsetDef_405 F C) ∧
        ∀ i, aux_sym_6440.AuxNs5301 (auxDef_11514 F j) u' (auxDef_11514 F i) := by
  have hL := aux_lem_7447 F (j : ℕ)
  refine ⟨AuxNs305.AuxNs6591.smul (AuxNs305.aux_lem_23461 hL.1) _, ?_, ?_⟩
  · have hm : (aux_sym_9505 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 hL.1)).1
    rw [aux_sym_6440.aux_sym_1080, hm, mul_zero]
  obtain ⟨u', hu', h_step_19063, h_step_42868, h_step_47642⟩ :=
    aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) (aux_lem_18849 F C hr hu3 j) (F.σ j).toNNReal
  have h_step_7475 := Ext.aux_lem_1820 E.w.toExt
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} := ⟨by
      have h0 := aux_lem_13361 (W := E.w.W) (Loc.aux_decl_1006 h_step_15425 (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
      rwa [aux_eq_zero_lem_579] at h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_38190 := (aux_lem_5172 (X := E.w.W.M.F) (auxDef_1717 F C j)).1
  have hK : AuxNs5943 {y : E.w.W.M.F | aux_sym_6440.AuxNs5301 (auxDef_11514 F j) u' y} :=
    ⟨h_step_47642 0 h_step_1813.zero h_step_38190.zero, fun c x hx => h_step_19063.aux_sym_5039 hx c,
      fun x hx y hy => h_step_19063.aux_lem_29127 hx hy⟩
  have aux_sym_10732 : ∀ i : Fin F.S.r, i ≠ j → auxDef_10189 (fun ω => (F.X.δ i ω, F.X.H i ω)) (auxDef_1717 F C j) := by
    intro i hij ω ω' h
    simp only [auxDef_1717, aux_sym_352, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have aux_sym_3413 : ∀ i : Fin F.S.r, i ≠ j → auxDef_10189 (F.X.H i) (auxDef_1717 F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (aux_sym_10732 i hij ω ω' h)
  have aux_sym_5426 : auxDef_10189 C (auxDef_1717 F C j) := by
    intro ω ω' h
    simp only [auxDef_1717, aux_sym_352, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', h_step_19063, ?_, fun i => ?_⟩
  · unfold finsetDef_405
    refine hK.box _ (hK.aux_sym_4518 fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have h_step_26368 := (aux_lem_7447 F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact h_step_42868 _ (aux_sym_34.mono (aux_sym_9660 h_step_26368) fun ω ω' h => congrArg Prod.snd h)
      · exact h_step_47642 _ (aux_lem_13361 h_step_26368) (aux_sym_34.mono (aux_sym_9660 h_step_26368) (aux_sym_3413 i hij))
    · exact h_step_47642 _ (aux_lem_13361 h_step_15425) (aux_sym_34.mono (aux_sym_9660 h_step_15425) aux_sym_5426)
  · by_cases hij : i = j
    · subst hij
      exact h_step_19063.aux_sym_5519
    · have h_step_26368 := (aux_lem_7447 F (i : ℕ)).1
      exact hK.smul _ _ (h_step_47642 _ (aux_lem_13361 h_step_26368) (aux_sym_34.mono (aux_sym_9660 h_step_26368) (aux_sym_10732 i hij)))

theorem list_eq_lem_20 {E : AuxNs3964 L} (y : E.w.W.M.F) (hy : y.aux_sym_181 = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, AuxNs305.AuxNs6591 E.w.toAuxStruct6 (u i) ∧ (u i).aux_sym_181 = 0 ∧ ∃ u' : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 u' ∧
      aux_sym_6440.aux_sym_9799 (u i) u' ∧ aux_sym_6440.AuxNs5301 (u i) u' y ∧ ∀ j, aux_sym_6440.AuxNs5301 (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.aux_sym_344 ((l.map u).foldr (· ⊞₂ ·) 0)) = aux_sym_6129 y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.aux_sym_195.b y (E.S.aux_sym_195.aux_sym_344 0) = aux_sym_6129 y 0
      rw [E.S.aux_sym_195.aux_lem_1131, E.S.aux_sym_195.aux_eq_zero_lem_492, aux_eq_zero_lem_235]
  | a :: l => by
      obtain ⟨hu, -, u', hu', h_step_19063, h_step_1474, h_step_3248⟩ := hg a
      have ht : aux_sym_6440.AuxNs5301 (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact h_step_19063.aux_lem_30355 0
        | cons b l ih => exact h_step_19063.aux_lem_29127 (h_step_3248 b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
        clear ht
        induction l with
        | nil => exact aux_sym_6440.aux_sym_8397
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_sym_7494, aux_sym_10207.AuxNs2966.aux_lem_12011 E.S hu hu' h_step_19063 ht h_step_1474 htm hy, h_step_19063.aux_lem_27896 ht h_step_1474, list_eq_lem_20 y hy u hg l]

theorem aux_eq_zero_lem_540 {E : AuxNs3964 L} (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hU : AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 (finsetDef_405 F C) (finsetDef_164 F) = 0 := by
  classical
  obtain ⟨aux_sym_3336, hr⟩ : ∃ aux_sym_3336, F.S.r = aux_sym_3336 + 1 := ⟨F.S.r - 1, by have := F.S.fld_2639; omega⟩
  have hu3 := aux_lem_17513 F C hU hC h_step_17920 hr
  have h_step_15425 : Loc C := hU.1.aux_decl_1006 fun ω ω' e => congrArg Prod.snd e
  have h_step_50446 := aux_eq_zero_lem_166 F C h_step_15425
  have key := list_eq_lem_20 (finsetDef_405 F C) h_step_50446 (auxDef_11514 F) (aux_eq_zero_lem_818 F C hr hu3 h_step_15425) Finset.univ.toList
  unfold aux_sym_9833.aux_sym_3781
  rw [sub_eq_zero]
  exact key

end aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324

end
