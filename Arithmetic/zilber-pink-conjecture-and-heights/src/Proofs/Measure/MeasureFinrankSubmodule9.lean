module

public import Proofs.Measure.MeasureFinrankSubmoduleLe3
public import Proofs.Measure.MeasureMatrixLinearMap3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_10951)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs5986

open aux_sym_10020 AuxNs355 Module

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {G : aux_sym_6687 W j}
  (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G))

def aux_sym_10856 (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) : T.N.F := T.low (aux_sym_3952 G AuxStruct50)

def aux_sym_9587 (d₀ : ℕ) (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) : T.N.F := T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G AuxStruct50 d₀)

def auxDef_3204 (D : AuxNs413 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.aux_sym_8744.aux_sym_4638 (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d₀ : ℕ}

include h hG

private theorem aux_sym_9048 (d₀ : ℕ) :
    ∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 (aux_sym_4576 G d₀) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (aux_sym_1152 G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [aux_eq_lem_12005 h hG] using aux_lem_2321 h hG (AuxStruct50 := ⊥) bot_le hd

theorem aux_lem_21717 (d₀ : ℕ) : aux_sym_6440.aux_sym_9799 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) :=
  (T.eventually_filter_lem_31 (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1 (aux_sym_9048 h hG d₀)).1

theorem aux_lem_5739 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) :
    aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ AuxStruct50) :=
  (T.eventually_filter_lem_31 (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1 (aux_sym_9048 h hG d₀)).2.1 _ (aux_lem_2321 h hG hB le_rfl)

theorem aux_lem_27103 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) :
    aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (aux_sym_10856 T AuxStruct50) := by
  refine (T.eventually_filter_lem_31 (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1 (aux_sym_9048 h hG d₀)).2.2 _ (aux_lem_10667 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact aux_lem_2321 h hG hB hd

theorem aux_eq_lem_15063 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G AuxStruct50 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) = aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀ := by
  refine (T.dist_eq_of_eventually_filter_lem ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [aux_eq_lem_12005 h hG] using aux_lem_4908 h hG (AuxStruct50 := ⊥) bot_le hB hd

theorem linear_map_eq_of_finsupp_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ) = aux_sym_9587 T d₀ (LinearMap.ker φ ⊓ aux_sym_7833 p d₀) ⊞₂ auxDef_3204 T D η l d₀ := by
  rw [eq_of_finsupp_lem_7 h hG hφ hd]
  exact aux_eq_lem_15063 T h hG inf_le_right

theorem aux_eq_zero_lem_1123 : aux_sym_10856 T ⊥ = 0 := by
  rw [aux_sym_10856, show aux_sym_3952 G ⊥ = aux_sym_1152 G from funext fun _ => aux_eq_lem_12005 h hG]
  exact T.aux_eq_zero_lem_1954

theorem aux_eq_zero_lem_207 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : (aux_sym_10856 T AuxStruct50).aux_sym_181 = 0 := by
  refine T.eq_of_eventually_filter_lem_15 (aux_lem_10667 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (aux_le_lem_4179 h hG (AuxStruct50 := ⊥) (d := d) bot_le).1; rw [aux_eq_lem_12005 h hG] at h0
  rw [(aux_le_lem_4179 h hG (hB.trans (aux_le_lem_2622 hd))).1.aux_sym_181, h0.aux_sym_181, sub_zero]

theorem dist_eq_lem_116 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    dist (aux_sym_10856 T AuxStruct50) (aux_sym_10856 T h_step_46006) ^ 2 = aux_sym_6029 AuxStruct50 h_step_46006 := by
  rw [aux_sym_10856, aux_sym_10856, T.dist_eq_lem_27 (aux_lem_10667 h hG hB) (aux_lem_10667 h hG hB') (r := √(aux_sym_6029 AuxStruct50 h_step_46006)) ?_,
    Real.sq_sqrt (aux_le_lem_8680 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := aux_le_lem_2622 (p := p) hd
  exact ⟨aux_eq_lem_3406 h hG (hB.trans hm) (hB'.trans hm), dist_eq_lem_40 h hG (hB.trans hm) (hB'.trans hm)⟩

theorem aux_eq_zero_lem_2145 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) :
    aux_sym_6129 (aux_sym_10856 T AuxStruct50) (aux_sym_10856 T h_step_46006) = 0 := by
  have hn : ∀ {B}, B ≤ aux_sym_7833 p d₀ → aux_sym_2804 (aux_sym_10856 T B) ^ 2 = aux_sym_6029 B ⊥ := fun hB => by
    rw [aux_sym_2804, ← aux_eq_zero_lem_1123 T h hG]; exact dist_eq_lem_116 T h hG hB bot_le
  unfold aux_sym_6129
  rw [hn hB, hn hB', dist_eq_lem_116 T h hG hB hB']
  simp only [aux_sym_6029]
  rw [inf_bot_eq, inf_bot_eq, aux_sym_2866, finrank_bot]
  push_cast; ring

theorem aux_eq_lem_14839 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) :
    aux_sym_10856 T AuxStruct50 ⊞₂ aux_sym_10856 T h_step_46006 = aux_sym_10856 T (AuxStruct50 ⊔ h_step_46006) := by
  refine T.aux_eq_lem_7155 (aux_lem_10667 h hG hB) (aux_lem_10667 h hG hB') (aux_lem_10667 h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := aux_le_lem_2622 (p := p) hd
  exact ⟨aux_eq_lem_3406 h hG (hB.trans hm) (hB'.trans hm),
    (aux_eq_lem_3056 h hG (hB.trans hm) (hB'.trans hm) aux_sym_2866 le_rfl).1⟩

theorem aux_eq_lem_3619 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) :
    aux_sym_10856 T AuxStruct50 ⊞₂ aux_sym_9587 T d₀ h_step_46006 = aux_sym_9587 T d₀ (AuxStruct50 ⊔ h_step_46006) := by
  have e : ∀ᶠ d in atTop, aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀ = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_1152 G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (aux_eq_lem_3056 h hG hB hB' aux_sym_2866 hd).1
  have ha := (aux_lem_10951 (aux_sym_1152 G) (aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀)).congr (e.mono fun _ h => h.symm)
  rw [aux_sym_10856, aux_sym_9587, T.eq_of_eventually_filter_lem_3 (aux_lem_10667 h hG hB) ha ?_, T.eq_of_eventually_filter_lem_7 ha e, ← T.aux_sym_7408]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (aux_eq_lem_3056 h hG hB hB' aux_sym_2866 hd).2

theorem aux_lem_25967 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥)
    (sup : AuxStruct50 ⊔ h_step_46006 = aux_sym_7833 p d₀) : aux_sym_6440.aux_sym_9799 (aux_sym_10856 T AuxStruct50) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) := by
  have o := aux_lem_21717 T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.aux_eq_lem_3409 (aux_lem_27103 T h hG hB).symm (aux_lem_5739 T h hG hB').symm,
    aux_eq_lem_3619 T h hG hB hB' aux_sym_2866, sup]
  exact o

theorem aux_le_lem_9837 (hB : AuxStruct50 ≤ h_step_46006) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    0 ≤ aux_sym_6129 (aux_sym_10856 T AuxStruct50) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) := by
  rw [← aux_eq_lem_15063 T h hG hB']
  refine T.le_of_eventually_filter_lem_14 (aux_lem_10667 h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [aux_eq_zero_lem_522 h hG hB hB' hd, ← aux_eq_lem_12005 h hG, aux_eq_zero_lem_522 h hG bot_le hB' hd, sub_zero]

theorem dist_eq_lem_9 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    dist (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) ^ 2 = aux_sym_6029 AuxStruct50 h_step_46006 := by
  rw [(aux_lem_21717 T h hG d₀).symm.dist_lem_19 (aux_lem_5739 T h hG hB).symm (aux_lem_5739 T h hG hB').symm,
    aux_sym_9587, aux_sym_9587, (T.dist_eq_of_eventually_filter_lem (u := aux_sym_3952 G AuxStruct50 d₀) (u' := aux_sym_3952 G h_step_46006 d₀) ?_).1, dist_eq_lem_40 h hG hB hB',
    Real.sq_sqrt (aux_le_lem_8680 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact aux_lem_17889 h hG hB hB' hd

theorem aux_lem_16798 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (sup : AuxStruct50 ⊔ h_step_46006 = aux_sym_7833 p d₀) :
    aux_sym_6129 (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) = 0 := by
  have o := aux_lem_21717 T h hG d₀
  have hn : ∀ {B}, B ≤ aux_sym_7833 p d₀ → aux_sym_2804 (aux_sym_9587 T d₀ B ⊞₂ auxDef_3204 T D η l d₀) ^ 2 = aux_sym_6029 B (aux_sym_7833 p d₀) :=
    fun hB => by
      rw [aux_sym_2804, ← show aux_sym_9587 T d₀ (aux_sym_7833 p d₀) ⊞₂ auxDef_3204 T D η l d₀ = 0 from o]
      exact dist_eq_lem_9 T h hG hB le_rfl
  unfold aux_sym_6129
  rw [hn hB, hn hB', dist_eq_lem_9 T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq AuxStruct50 h_step_46006
  rw [sup] at e
  simp only [aux_sym_6029]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (aux_sym_7833 p d₀) : ℝ) +
      finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) =
    finrank (ZMod p) AuxStruct50 + finrank (ZMod p) h_step_46006 := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem aux_lem_12526 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) ⊞₂ (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) =
      T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_3952 G (AuxStruct50 ⊓ h_step_46006) d₀) ⊞₂ auxDef_3204 T D η l d₀ ⊞₂
        auxDef_3204 T D η l d₀ := by
  have o := (aux_lem_21717 T h hG d₀).symm
  have kX := (aux_lem_5739 T h hG hB).symm; have kY := (aux_lem_5739 T h hG hB').symm
  have e : aux_sym_9587 T d₀ h_step_46006 ⊞₂ aux_sym_9587 T d₀ AuxStruct50 = T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_3952 G (AuxStruct50 ⊓ h_step_46006) d₀) := by
    rw [aux_sym_7494, ← (finrank_submodule_eq_lem_12 h hG hB hB').2]
    refine ((T.dist_eq_of_eventually_filter_lem ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact aux_lem_17889 h hG hB hB' hd
  rw [← o.aux_eq_lem_3409 (o.aux_lem_29127 kX o.aux_sym_5519) kY,
    aux_sym_7494 (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ h_step_46006), ← o.aux_eq_lem_3409 kY kX, e]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
