module
public import Proofs.Measure.MeasureIntegrableIntegral37
import Proofs.Finset.SubgroupNnrealFinset
import Proofs.ZMod.ZmodPrimeNnreal3
import Proofs.Measure.MeasureFilterDistEq6
import Proofs.Measure.MeasureTendstoNhdsEqZero
import Proofs.Measure.MeasureFilterDistEq5

@[expose] public section
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs783
open aux_sym_10020 aux_sym_1256

section AuxNs6246
variable {Γ Δ : Type}

private theorem aux_lem_29066 {Z : aux_sym_1797 → Γ} {aux_sym_9454 : ℕ → aux_sym_1797 → Δ} {g : ℕ → auxDef_4947} (h : AuxStruct139 Z aux_sym_9454 g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => aux_sym_9454 l ω) Z := by
  induction N with
  | zero => exact (AuxNs6234.aux_lem_16236 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (aux_sym_9454 (N + 1)) (aux_sym_352 (fun ω (l : Fin (N + 1)) => aux_sym_9454 l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.aux_lem_58 ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] [Fintype Δ]

theorem aux_le_lem_8409 {Z : aux_sym_1797 → Γ} {e : aux_sym_1797 → Δ} (he : AuxNs2909 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (h_step_53136 : aux_sym_34 Z Ξ)
    (hx : aux_sym_34 (aux_sym_352 Z e) x) (hN : AuxNs3846 a) (ha : aux_sym_34 e a) (hb : aux_sym_34 Z b) (aux_sym_3679 : aux_sym_7087 Ξ x (a ⊞₂ b))
    (aux_sym_2786 : ∀ {Θ : Type} (V : aux_sym_1797 → Θ), Indep V Z →
      ∃ h_step_14826, aux_sym_6440.aux_sym_9799 Ξ h_step_14826 ∧ aux_sym_6440.AuxNs5301 Ξ h_step_14826 b ∧ ∀ y, aux_sym_34 V y → aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) : aux_sym_2804 (aux_decl_921 Z x) ≤ aux_sym_2804 b := by
  obtain ⟨aux_sym_9454, g, rfl, h_step_27214⟩ := AuxNs4126.aux_lem_412 he ind
  have h_step_35409 := (tendsto_nhds_le_lem_16 h_step_27214 hx).2
  have h_step_2938 := (tendsto_nhds_le_lem_16 h_step_27214 (AuxNs4126.aux_sym_459 (ha.mono (AuxNs6234.aux_sym_2975 Z _)) (hb.mono (AuxNs6234.aux_sym_10186 Z _)))).2
  rw [aux_eq_lem_2134 ind (AuxNs6234.aux_lem_22342 Z) hN ha hb, AuxNs4126.aux_eq_lem_10327 hb] at h_step_2938
  have d3 := AuxNs1266.le_of_tendsto_nhds_lem_9 (Ξ := Ξ) h_step_35409 h_step_2938 fun N => by
    obtain ⟨h_step_14826, h_step_13106, h_step_4943, keep⟩ := aux_sym_2786 _ (aux_lem_29066 h_step_27214 N)
    refine ⟨Ξ, h_step_14826, h_step_13106, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [aux_sym_5795, hb _ (h_step_27214.keep i)]
      refine (AuxNs2796.aux_lem_18574 h_step_13106).box _ (keep _ ?_) _ h_step_4943
      exact (h_step_27214.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [aux_sym_7087, ← h_step_53136 _ (h_step_27214.keep i), AuxNs1266.aux_eq_lem_10457]
      exact aux_sym_3679
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end AuxNs6246

section Top
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))}

theorem aux_lem_4609 (hL : AuxNs2909 L) : Indep (aux_sym_1611 p j ∘ L) (aux_sym_27 p j ∘ L) :=
  (aux_sym_4366.of_finset_lem_42 hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (aux_sym_4366.aux_lem_26105 (by simp))
    (aux_sym_4366.aux_lem_27010 fun _ _ e => (aux_sym_4366.aux_sym_10264 j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem of_zmod_lem_266 (L : aux_sym_1797 → ZMod (p ^ (j + 1))) : auxDef_10189 L (aux_sym_352 (aux_sym_27 p j ∘ L) (aux_sym_1611 p j ∘ L)) :=
  fun _ _ e => aux_sym_4366.aux_sym_8638 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (aux_sym_4366.aux_sym_10264 j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem aux_lem_10207 (hL : AuxNs2909 L) : aux_sym_34 (aux_sym_27 p j ∘ L) (aux_sym_6141 W (j + 1) L) :=
  (aux_lem_5172 _).1.aux_sym_4518 fun i hi => (aux_sym_9660 (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← aux_sym_7056 le j.le_succ, ← aux_sym_7056 le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem aux_eq_lem_13770 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) :
    nnreal_aux_3 D (j + 1) γ L = D.aux_sym_2265 (γ j) (aux_sym_1611 p j ∘ L) ⊞₂ nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (aux_sym_4366.aux_sym_8692 hL)
  rw [nnreal_aux_3, aux_sym_4366.finset_eq_lem_73 flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), aux_sym_7494]
  refine congrArg _ (AuxNs2796.aux_eq_lem_11186 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (eq_of_zmod_lem_174 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem aux_lem_18324 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) {Θ : Type} (V : aux_sym_1797 → Θ)
    (hV : Indep V (aux_sym_27 p j ∘ L)) : ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (aux_sym_6141 W (j + 1) L) h_step_14826 ∧
      aux_sym_6440.AuxNs5301 (aux_sym_6141 W (j + 1) L) h_step_14826 (nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L)) ∧ ∀ y, aux_sym_34 V y → aux_sym_6440.AuxNs5301 (aux_sym_6141 W (j + 1) L) h_step_14826 y := by
  obtain ⟨e, he, ind⟩ := aux_lem_9289 (ZMod p) (hV.2.1.aux_sym_352 hV.1)
  obtain ⟨g, move, keep⟩ := AuxNs6234.aux_lem_28708 (aux_sym_4366.aux_sym_1928 hL j.lt_succ_self) he (aux_lem_4609 hL) (AuxNs6234.aux_lem_16236 ind)
  have hL' := hL.aux_decl_574 g
  have low : aux_sym_27 p j ∘ aux_decl_574 g L = aux_sym_27 p j ∘ L := keep
  have top : aux_sym_1611 p j ∘ aux_decl_574 g L = e := move
  have h_step_11791 : Indep (aux_decl_574 g L) V := (ind.aux_lem_58 hV.symm).1.mono
    (fun _ _ e => of_zmod_lem_266 (aux_decl_574 g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.aux_lem_17258 h_step_11791
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, h_step_49717⟩ := nnreal_of_zmod_lem_9 (D := D) hL' hB
  have aux_sym_1626 : aux_sym_6141 W (j + 1) (aux_decl_574 g L) = aux_sym_6141 W (j + 1) L := by
    rw [← aux_lem_3171 _ g L hL, aux_lem_10207 hL g keep]
  rw [aux_sym_1626] at aux_sym_2786 aux_sym_10934 h_step_49717
  refine ⟨_, aux_sym_2786, ?_, fun y hy => h_step_49717 y (hy.aux_sym_90 off)⟩
  have up : nnreal_aux_3 D j γ (aux_sym_27 p j ∘ aux_decl_574 g L) = _ := lt_of_zmod_nnreal_lem_3 j.le_succ hγ hL'
  rw [← low, up]
  refine aux_sym_10934 _ fun i => ?_
  split_ifs
  exacts [hγ i, aux_sym_5666.const 0]

theorem aux_le_lem_5970 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) {x : W.M.F} (hx : aux_sym_34 L x)
    (aux_sym_3679 : aux_sym_7087 (aux_sym_6141 W (j + 1) L) x (nnreal_aux_3 D (j + 1) γ L)) :
    aux_sym_2804 (aux_decl_921 (aux_sym_27 p j ∘ L) x) ≤ aux_sym_2804 (nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L)) := by
  have top := aux_sym_4366.aux_sym_1928 hL j.lt_succ_self
  rw [aux_eq_lem_13770 hγ hL] at aux_sym_3679
  exact aux_le_lem_8409 top (aux_lem_4609 hL) (aux_lem_10207 hL) (hx.mono (of_zmod_lem_266 L)) ((D.aux_sym_2841 (hγ j)).aux_sym_3123 _ top)
    ((D.eqv _ (hγ j)).aux_sym_35 top) ((of_nnreal_lem_153 hγ).eqv.aux_sym_35 (hL.comp (zmod_lem_146 j.le_succ))) aux_sym_3679
    (aux_lem_18324 hγ hL)
end Top

end aux_sym_4249.AuxNs4096.AuxNs783
