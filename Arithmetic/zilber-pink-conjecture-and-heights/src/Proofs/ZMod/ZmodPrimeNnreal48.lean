module
public import Proofs.Measure.MeasureIntegrableIntegral113
import Proofs.Finset.NnrealFinset20
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureTendstoNhdsEqZero3
import Proofs.Measure.MeasureFilterDistEq10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs783
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256

section AuxNs6246
variable {Γ Δ : Type}

private theorem aux_lem_29066 {Z : aux_sym_1797 → Γ} {aux_sym_9454 : ℕ → aux_sym_1797 → Δ} {g : ℕ → auxDef_4947} (h : AuxStruct139 Z aux_sym_9454 g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => aux_sym_9454 l ω) Z := by
  induction N with
  | zero =>
    refine (AuxNs6234.aux_lem_16236 (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).aux_lem_58 ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] [Fintype Δ]

theorem aux_le_lem_8409 {Z : aux_sym_1797 → Γ} {e : aux_sym_1797 → Δ} (he : AuxNs2909 e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (h_step_53136 : aux_sym_34 Z Ξ) (hx : aux_sym_34 (aux_sym_352 Z e) x) (hN : AuxNs3846 a) (ha : aux_sym_34 e a) (hb : aux_sym_34 Z b)
    (aux_sym_3679 : aux_sym_7087 Ξ x (a ⊞₂ b))
    (aux_sym_2786 : ∀ {Θ : Type} (V : aux_sym_1797 → Θ), Indep V Z →
      ∃ h_step_14826, aux_sym_6440.aux_sym_9799 Ξ h_step_14826 ∧ aux_sym_6440.AuxNs5301 Ξ h_step_14826 b ∧ ∀ y, aux_sym_34 V y → aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) :
    aux_sym_2804 (aux_decl_921 Z x) ≤ aux_sym_2804 b := by
  obtain ⟨aux_sym_9454, g, rfl, h⟩ := AuxNs4126.aux_lem_412 he ind
  have ly := (tendsto_nhds_le_lem_16 h (AuxNs4126.aux_sym_459 (ha.mono (AuxNs6234.aux_sym_2975 Z _))
    (hb.mono (AuxNs6234.aux_sym_10186 _ (aux_sym_9454 0))))).2
  rw [aux_eq_lem_2134 ind (fun _ _ e => e) hN ha hb, AuxNs4126.aux_eq_lem_10327 hb] at ly
  have bound := AuxNs1266.le_of_tendsto_nhds_lem_9 (Ξ := Ξ) (tendsto_nhds_le_lem_16 h hx).2 ly fun N => by
    obtain ⟨h_step_14826, o, aux_sym_1352, aux_sym_10871⟩ := aux_sym_2786 _ (aux_lem_29066 h N)
    refine ⟨Ξ, h_step_14826, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [aux_sym_5795, hb _ (h.keep i)]
      refine (AuxNs2796.aux_lem_18574 o).box _ (aux_sym_10871 _ ?_) _ aux_sym_1352
      have aux_sym_4494 : aux_sym_34 (aux_sym_9454 i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact aux_sym_4494.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [aux_sym_7087, ← h_step_53136 _ (h.keep i), AuxNs1266.aux_eq_lem_10457]
      exact aux_sym_3679
  nlinarith [aux_sym_6881 (aux_decl_921 Z x), aux_sym_6881 b, sq_nonneg (distNnrealIInfDef Ξ (aux_decl_921 Z x) b)]

end AuxNs6246

section Top
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))}

private theorem zmod_injective_lem_2 :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p j x, aux_sym_27 p j x) := fun x y e =>
  aux_sym_4366.aux_sym_8638 fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (aux_sym_4366.aux_sym_10264 j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem zmod_bijective_lem :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p j x, aux_sym_27 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨zmod_injective_lem_2, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem aux_lem_4609 (hL : AuxNs2909 L) : Indep (aux_sym_1611 p j ∘ L) (aux_sym_27 p j ∘ L) :=
  AuxNs1266.aux_lem_29603 (aux_sym_4366.aux_lem_29502 hL zmod_bijective_lem)

theorem of_zmod_lem_266 (L : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    auxDef_10189 L (aux_sym_352 (aux_sym_27 p j ∘ L) (aux_sym_1611 p j ∘ L)) :=
  fun _ _ e => zmod_injective_lem_2 (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem aux_lem_10207 (hL : AuxNs2909 L) : aux_sym_34 (aux_sym_27 p j ∘ L) (aux_sym_6141 W (j + 1) L) :=
  (aux_lem_5172 _).1.aux_sym_4518 fun i hi => (aux_sym_9660 (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, aux_sym_7056 hi j.le_succ] using congrArg (aux_sym_27 p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem aux_eq_lem_13770 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) :
    nnreal_aux_3 D (j + 1) γ L = D.aux_sym_2265 (γ j) (aux_sym_1611 p j ∘ L) ⊞₂ nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (aux_sym_4366.aux_sym_8692 hL)
  unfold nnreal_aux_3
  rw [aux_sym_4366.finset_eq_lem_73 flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), aux_sym_7494]
  refine congrArg _ (AuxNs2796.aux_eq_lem_11186 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (eq_of_zmod_lem_174 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem aux_lem_18324 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) {Θ : Type} (V : aux_sym_1797 → Θ)
    (hV : Indep V (aux_sym_27 p j ∘ L)) : ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (aux_sym_6141 W (j + 1) L) h_step_14826 ∧
      aux_sym_6440.AuxNs5301 (aux_sym_6141 W (j + 1) L) h_step_14826 (nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L)) ∧
      ∀ y, aux_sym_34 V y → aux_sym_6440.AuxNs5301 (aux_sym_6141 W (j + 1) L) h_step_14826 y := by
  obtain ⟨I, hI⟩ := hV.1.aux_sym_352 hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := AuxNs4126.finset_exists_lem_20 (ZMod p) I
  have h_step_11984 := of_finset_lem_76 dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (zmod_bijective_lem (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, aux_sym_27 p j (L ω))
  have low : aux_sym_27 p j ∘ L' = aux_sym_27 p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : AuxNs2909 L' := AuxNs1266.aux_lem_17925
    (aux_sym_3104.2 ⟨hd, hL.comp (zmod_lem_146 j.le_succ), AuxNs6234.aux_lem_2828 h_step_11984⟩) f
  have h_step_23775 : Indep L' V :=
    ((h_step_11984.aux_lem_58 hV).2.mono (AuxNs6234.aux_lem_22342 V) (AuxNs6234.aux_lem_24822 f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.aux_lem_17258 h_step_23775
  obtain ⟨o, -, -, h_step_45020, h_step_28533⟩ := nnreal_of_zmod_lem_9 (D := D) hL' hB
  have aux_sym_6817 : aux_sym_6141 W (j + 1) L' = aux_sym_6141 W (j + 1) L := by
    rw [(nnreal_eq_of_zmod_lem_2 (W := W) hL').2, (nnreal_eq_of_zmod_lem_2 (W := W) hL).2, low]
  rw [← aux_sym_6817, ← low]
  refine ⟨_, o, ?_, fun y hy => h_step_28533 y (hy.aux_sym_90 off)⟩
  rw [show nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L') = _ from lt_of_zmod_nnreal_lem_3 j.le_succ hγ hL']
  exact h_step_45020 _ fun i => by split_ifs; exacts [hγ i, aux_sym_5666.const 0]

theorem aux_le_lem_5970 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hL : AuxNs2909 L) {x : W.M.F} (hx : aux_sym_34 L x)
    (aux_sym_3679 : aux_sym_7087 (aux_sym_6141 W (j + 1) L) x (nnreal_aux_3 D (j + 1) γ L)) :
    aux_sym_2804 (aux_decl_921 (aux_sym_27 p j ∘ L) x) ≤ aux_sym_2804 (nnreal_aux_3 D j γ (aux_sym_27 p j ∘ L)) := by
  have he : AuxNs2909 (aux_sym_1611 p j ∘ L) := aux_sym_4366.aux_sym_1928 hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, aux_sym_3123, -⟩ := D.flat (aux_sym_4366.aux_sym_8692 hL)
  rw [aux_eq_lem_13770 hγ hL] at aux_sym_3679
  exact aux_le_lem_8409 he (aux_lem_4609 hL) (aux_lem_10207 hL) (hx.mono (of_zmod_lem_266 L))
    (aux_sym_3123 _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).aux_sym_35 he)
    ((of_nnreal_lem_153 hγ).eqv.aux_sym_35 (hL.comp (zmod_lem_146 j.le_succ))) aux_sym_3679
    fun V hV => aux_lem_18324 hγ hL V hV

end Top

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs783
