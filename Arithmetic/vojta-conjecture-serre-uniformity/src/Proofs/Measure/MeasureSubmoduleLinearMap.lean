module

public import Proofs.Measure.MeasureFinrankSubmoduleLe
public import Proofs.Measure.MeasureMatrixLinearMap2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5986
open aux_sym_10020 AuxNs355 Module
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {G : aux_sym_6687 W j} (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G))

def aux_sym_10856 (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) : T.N.F := T.low (aux_sym_3952 G AuxStruct50)
def aux_sym_9587 (d₀ : ℕ) (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) : T.N.F := T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G AuxStruct50 d₀)
def auxDef_3204 (D : AuxNs413 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.aux_sym_8744.aux_sym_4638 (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d₀ : ℕ}
include h hG

private theorem eventually_filter_lem_7 (d₀ : ℕ) : aux_sym_6440.aux_sym_9799 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) ∧
    (∀ u, aux_sym_6440.AuxNs5301 (aux_sym_4576 G d₀) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) u →
      aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (T.aux_sym_8744.aux_sym_4638 u)) ∧
    ∀ x, aux_sym_7570 (aux_sym_1152 G) x → (∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 (aux_sym_4576 G d₀) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (x d)) →
      aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (T.low x) :=
  T.eventually_filter_lem_31 (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    aux_eq_lem_12005 h hG ▸ aux_lem_2321 h hG bot_le hd)
theorem aux_lem_21717 (d₀ : ℕ) : aux_sym_6440.aux_sym_9799 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) := (eventually_filter_lem_7 T h hG d₀).1
theorem aux_lem_5739 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ AuxStruct50) :=
  (eventually_filter_lem_7 T h hG d₀).2.1 _ (aux_lem_2321 h hG hB le_rfl)
theorem aux_lem_27103 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) (aux_sym_10856 T AuxStruct50) :=
  (eventually_filter_lem_7 T h hG d₀).2.2 _ (aux_lem_10667 h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => aux_lem_2321 h hG hB hd)
private theorem aux_sym_1109 (d₀ : ℕ) : auxDef_3204 T D η l d₀ ⊞₂ aux_sym_9587 T d₀ (aux_sym_7833 p d₀) = 0 := (aux_sym_7494 _ _).trans (aux_lem_21717 T h hG d₀)
private theorem aux_sym_4935 {x : T.N.F} (k : aux_sym_6440.AuxNs5301 (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) (auxDef_3204 T D η l d₀) x) :
    aux_sym_10020.aux_sym_5591 (auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ (aux_sym_7833 p d₀)) x := aux_sym_10020.aux_sym_5591.symm (((aux_lem_21717 T h hG d₀).aux_sym_6701 _).1 k)

theorem aux_eq_lem_15063 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G AuxStruct50 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) = aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀ :=
  (T.dist_eq_of_eventually_filter_lem ((eventually_ge_atTop d₀).mono fun _ hd => aux_eq_lem_12005 h hG ▸ aux_lem_4908 h hG bot_le hB hd)).2
theorem linear_map_eq_of_finsupp_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ) = aux_sym_9587 T d₀ (LinearMap.ker φ ⊓ aux_sym_7833 p d₀) ⊞₂ auxDef_3204 T D η l d₀ := by
  rw [eq_of_finsupp_lem_7 h hG hφ hd, linearMapDef_22, aux_eq_lem_15063 T h hG inf_le_right]

theorem aux_eq_zero_lem_1123 : aux_sym_10856 T ⊥ = 0 := by
  rw [aux_sym_10856, show aux_sym_3952 G ⊥ = aux_sym_1152 G from funext fun _ => aux_eq_lem_12005 h hG, T.aux_eq_zero_lem_1954]
theorem aux_eq_zero_lem_207 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : (aux_sym_10856 T AuxStruct50).aux_sym_181 = 0 :=
  T.eq_of_eventually_filter_lem_15 (aux_lem_10667 h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← aux_eq_lem_12005 h hG, (aux_le_lem_4179 h hG (hB.trans (aux_le_lem_2622 hd))).1.aux_sym_181, (aux_le_lem_4179 h hG bot_le).1.aux_sym_181, sub_zero])
theorem dist_eq_lem_116 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) : dist (aux_sym_10856 T AuxStruct50) (aux_sym_10856 T h_step_46006) ^ 2 = aux_sym_6029 AuxStruct50 h_step_46006 := by
  rw [aux_sym_10856, aux_sym_10856, T.dist_eq_lem_27 (aux_lem_10667 h hG hB) (aux_lem_10667 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨aux_eq_lem_3406 h hG (hB.trans (aux_le_lem_2622 hd)) (hB'.trans (aux_le_lem_2622 hd)),
      dist_eq_lem_40 h hG (hB.trans (aux_le_lem_2622 hd)) (hB'.trans (aux_le_lem_2622 hd))⟩), Real.sq_sqrt (aux_le_lem_8680 hB hB')]
theorem aux_eq_zero_lem_2145 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) : aux_sym_6129 (aux_sym_10856 T AuxStruct50) (aux_sym_10856 T h_step_46006) = 0 := by
  rw [aux_sym_6129, aux_sym_2804, aux_sym_2804, ← aux_eq_zero_lem_1123 T h hG, dist_eq_lem_116 T h hG hB bot_le, dist_eq_lem_116 T h hG hB' bot_le, dist_eq_lem_116 T h hG hB hB']
  rw [aux_sym_6029, aux_sym_6029, aux_sym_6029, aux_sym_2866, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem aux_eq_lem_14839 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) :
    aux_sym_10856 T AuxStruct50 ⊞₂ aux_sym_10856 T h_step_46006 = aux_sym_10856 T (AuxStruct50 ⊔ h_step_46006) :=
  T.aux_eq_lem_7155 (aux_lem_10667 h hG hB) (aux_lem_10667 h hG hB') (aux_lem_10667 h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨aux_eq_lem_3406 h hG (hB.trans (aux_le_lem_2622 hd)) (hB'.trans (aux_le_lem_2622 hd)), by
      rw [(finrank_submodule_eq_lem_12 h hG (hB.trans (aux_le_lem_2622 hd)) (hB'.trans (aux_le_lem_2622 hd))).2, aux_sym_2866, aux_eq_lem_12005 h hG]⟩)

theorem aux_eq_lem_3619 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) :
    aux_sym_10856 T AuxStruct50 ⊞₂ aux_sym_9587 T d₀ h_step_46006 = aux_sym_9587 T d₀ (AuxStruct50 ⊔ h_step_46006) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => aux_eq_lem_3056 h hG hB hB' aux_sym_2866 hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [aux_sym_10856, aux_sym_9587, T.eq_of_eventually_filter_lem_3 (aux_lem_10667 h hG hB) ((aux_lem_10951 _ _).congr e) (ev.mono fun _ hd => hd.2), aux_sym_9587, T.aux_sym_7408,
    T.eq_of_eventually_filter_lem_7 (aux_lem_10951 _ _) e]
theorem aux_lem_25967 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) (sup : AuxStruct50 ⊔ h_step_46006 = aux_sym_7833 p d₀) :
    aux_sym_6440.aux_sym_9799 (aux_sym_10856 T AuxStruct50) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) := by
  rw [aux_sym_6440.aux_sym_9799, ← aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_sym_1109 T h hG d₀) (aux_sym_4935 T h hG (aux_lem_27103 T h hG hB))
    (aux_sym_4935 T h hG (aux_lem_5739 T h hG hB')), aux_eq_lem_3619 T h hG hB hB' aux_sym_2866, sup]
  exact aux_lem_21717 T h hG d₀
theorem aux_le_lem_9837 (hB : AuxStruct50 ≤ h_step_46006) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    0 ≤ aux_sym_6129 (aux_sym_10856 T AuxStruct50) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) := by
  rw [← aux_eq_lem_15063 T h hG hB']
  refine T.le_of_eventually_filter_lem_14 (aux_lem_10667 h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← aux_eq_lem_12005 h hG, aux_eq_zero_lem_522 h hG hB hB' hd, aux_eq_zero_lem_522 h hG bot_le hB' hd, sub_zero]

private theorem dist_eq_lem_70 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    dist (aux_sym_9587 T d₀ AuxStruct50) (aux_sym_9587 T d₀ h_step_46006) = dist (aux_sym_3952 G AuxStruct50 d₀) (aux_sym_3952 G h_step_46006 d₀) ∧
      T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G AuxStruct50 d₀ ⊞₂ aux_sym_3952 G h_step_46006 d₀) = aux_sym_9587 T d₀ AuxStruct50 ⊞₂ aux_sym_9587 T d₀ h_step_46006 :=
  T.dist_eq_of_eventually_filter_lem ((eventually_ge_atTop d₀).mono fun _ hd => aux_lem_17889 h hG hB hB' hd)
theorem dist_eq_lem_9 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    dist (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) ^ 2 = aux_sym_6029 AuxStruct50 h_step_46006 := by
  rw [aux_sym_10020.aux_sym_5591.dist_lem_19 (aux_sym_1109 T h hG d₀) (aux_sym_4935 T h hG (aux_lem_5739 T h hG hB)) (aux_sym_4935 T h hG (aux_lem_5739 T h hG hB')),
    (dist_eq_lem_70 T h hG hB hB').1, dist_eq_lem_40 h hG hB hB', Real.sq_sqrt (aux_le_lem_8680 hB hB')]
theorem aux_lem_16798 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (sup : AuxStruct50 ⊔ h_step_46006 = aux_sym_7833 p d₀) :
    aux_sym_6129 (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) AuxStruct50 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_step_46006 := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq AuxStruct50 h_step_46006)
  have zero : aux_sym_9587 T d₀ (aux_sym_7833 p d₀) ⊞₂ auxDef_3204 T D η l d₀ = 0 := aux_lem_21717 T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [aux_sym_6129, aux_sym_2804, aux_sym_2804, ← zero, dist_eq_lem_9 T h hG hB le_rfl, dist_eq_lem_9 T h hG hB' le_rfl, dist_eq_lem_9 T h hG hB hB', aux_sym_6029, aux_sym_6029,
    aux_sym_6029, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem aux_lem_12526 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) :
    (aux_sym_9587 T d₀ AuxStruct50 ⊞₂ auxDef_3204 T D η l d₀) ⊞₂ (aux_sym_9587 T d₀ h_step_46006 ⊞₂ auxDef_3204 T D η l d₀) =
      T.aux_sym_8744.aux_sym_4638 (aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_3952 G (AuxStruct50 ⊓ h_step_46006) d₀) ⊞₂ auxDef_3204 T D η l d₀ ⊞₂ auxDef_3204 T D η l d₀ := by
  have o := aux_sym_1109 T h hG d₀
  have k := aux_sym_4935 T h hG (aux_lem_5739 T h hG hB)
  have k' := aux_sym_4935 T h hG (aux_lem_5739 T h hG hB')
  rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 o (k.box o (aux_lem_7677 o)) k', aux_sym_7494 _ (aux_sym_9587 T d₀ h_step_46006), ← aux_sym_10020.aux_sym_5591.aux_lem_58 o k' k,
    aux_sym_7494 (aux_sym_9587 T d₀ h_step_46006), ← (dist_eq_lem_70 T h hG hB hB').2, (finrank_submodule_eq_lem_12 h hG hB hB').2]

end aux_sym_4249.aux_sym_1256.AuxNs5986
