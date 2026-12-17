module

public import Proofs.Measure.MeasureSubmoduleZmodEq
import Proofs.Measure.MeasureSubmoduleZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs1518
theorem aux_lem_10161 {B : aux_sym_788} {x : W.M.F} (hx : B.aux_sym_7508 x) : aux_sym_10020.aux_sym_5591 (B.aux_sym_191 W) (B.top W) x :=
  aux_sym_10020.aux_sym_5591.symm ((B.aux_sym_2786.aux_sym_6701 x).1 (aux_sym_788.aux_lem_21342 hx))

omit [W.IsDense] in
theorem aux_eq_zero_lem_812 (B : aux_sym_788) : B.aux_sym_191 W ⊞₂ B.top W = 0 := (aux_sym_7494 _ _).trans B.aux_sym_2786

theorem aux_eq_lem_15052 {B : aux_sym_788} {x x' : W.M.F} (hx : B.aux_sym_7508 x) (hx' : B.aux_sym_7508 x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.aux_sym_191 W) ⊞₂ (x ⊞₂ B.aux_sym_191 W) = B.aux_sym_191 W := by
  have aux_sym_2786 := aux_eq_zero_lem_812 (W := W) B
  rw [← aux_sym_5591.aux_lem_58 aux_sym_2786 (aux_sym_5591.box aux_sym_2786 (aux_lem_10161 hx') (aux_lem_7677 aux_sym_2786)) (aux_lem_10161 hx), aux_sym_7494 _ x,
    ← aux_sym_5591.aux_lem_58 aux_sym_2786 (aux_lem_10161 hx) (aux_lem_10161 hx'), e, B.aux_sym_2786, aux_sym_3680]

variable (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) (g : aux_sym_2902 p j) (i : ℕ)
include h hG

theorem aux_lem_9292 : ∀ᶠ n in atTop, aux_sym_6440.AuxNs5301 ((auxDef_9214 aux_sym_5913 g i).top W) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) (aux_sym_1152 G n) := by
  filter_upwards [eventually_filter_eq_lem_20 h hG g i] with n hn
  have aux_sym_2786 := (auxDef_9214 aux_sym_5913 g i).aux_sym_2786 (W := W)
  rw [hn, aux_sym_2786.aux_sym_6701]
  exact aux_sym_5591.box aux_sym_2786 (aux_lem_10161 (aux_lem_18084 (aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)).2)).symm
    ((aux_sym_2786.aux_sym_6701 _).1 (aux_sym_788.aux_lem_1993 (of_finset_lem_20 h hG g i _)))

theorem eventually_filter_eq_lem_24 : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = -(j * aux_sym_197 η) ∧
    ∀ x, (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 x → aux_sym_6129 (aux_sym_1152 G n) (x ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = aux_sym_6129 (aux_sym_1152 G n) x - j * aux_sym_197 η := by
  filter_upwards [aux_lem_9292 h hG g i, eventually_filter_eq_lem_4 h hG (aux_ne_zero_lem_581 g i)] with n hn e
  have par := ((auxDef_9214 aux_sym_5913 g i).aux_sym_2786.aux_sym_6701 _).1 hn
  have e' : aux_sym_6129 (aux_sym_1152 G n) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = -(j * aux_sym_197 η) := by
    rw [(aux_lem_1318 g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_10161 hx) (aux_sym_10020.aux_sym_5591.symm par), e', sub_eq_add_neg]⟩

theorem eventually_filter_eq_zero_lem_4 : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) = 0 :=
  (eventually_filter_eq_zero_lem_3 h hG g i).2.mono fun _ hn => by rw [← aux_eq_lem_12005 h hG, (hn _ bot_le).1]

theorem aux_eq_lem_10250 : auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) = (auxDef_9214 aux_sym_5913 g i).top W := by
  rw [(aux_lem_1318 g i).top, hG.aux_sym_5057 h (aux_lem_12405 g i)]

theorem aux_lem_18391 : aux_sym_6129 (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) =
    -(j * aux_sym_197 η) := by
  have par := aux_lem_10161 (aux_lem_18084 (aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)).2)
  rw [aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_10161 (aux_lem_18084 (aux_lem_15172 h hG (aux_ne_zero_lem_581 g i)).2)) par, aux_sym_876,
    (hG.nnreal_eq_zero_lem_8 h (aux_lem_12405 g i)).2.1]
  rw [aux_sym_10020.aux_sym_5591, (aux_lem_1318 g i).top, aux_sym_876 _ (aux_sym_9505 W _),
    (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 _ (aux_lem_12405 g i)] at par
  linarith
end AuxNs1518

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
open AuxNs1518
include h hG

theorem aux_sym_6579 (g : aux_sym_2902 p j) (i : ℕ) : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).top W) =
    (O.G' (aux_sym_53 g i) ⊞₂ O.Z.F 1 (zmodDef_53 (aux_sym_53 g i))) ⊞₂ O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) := by
  have ha := aux_ne_zero_lem_581 g i
  rw [← O.aux_lem_20000 h hG ha, ← aux_eq_lem_10250 h hG]
  refine (O.T.dist_eq_of_eventually_filter_lem ?_).2
  filter_upwards [eventually_filter_eq_lem_4 h hG ha, eventually_filter_eq_lem_11 h hG ha, eventually_filter_eq_zero_lem_4 h hG g i] with n e₁ e₂ e₃
  rw [aux_eq_lem_10250 h hG, (aux_lem_1318 g i).top, e₁, e₂, e₃, add_zero]

theorem aux_lem_25204 (g : aux_sym_2902 p j) (i : ℕ) : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) =
    O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) ⊞₂ O.aux_sym_8744 (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) := by
  have ha := aux_ne_zero_lem_581 g i
  have hf := aux_lem_18084 (aux_lem_844 h hG ha).2
  have hC := aux_lem_18084 (aux_lem_15172 h hG ha).2
  have e := aux_eq_lem_15052 hf hC (aux_eq_lem_10250 h hG g i)
  refine (congrArg _ e.symm).trans (O.T.dist_eq_of_eventually_filter_lem ?_).2
  filter_upwards [eventually_filter_eq_lem_24 h hG g i, eventually_filter_eq_lem_11 h hG ha, eventually_filter_eq_zero_lem_4 h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem finsupp_lem_21 (i : ℕ) : O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.finsetDef_103 1 i := by
  have ha := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) i
  have hf := aux_lem_844 h hG ha
  have hC := aux_lem_15172 h hG ha
  obtain ⟨-, hN, hon, -⟩ := aux_sym_158 ⟨hf.1, aux_lem_18084 hf.2⟩ ⟨hC.1, aux_lem_18084 hC.2⟩ (aux_eq_lem_10250 h hG 1 i)
  have h_step_37178 := aux_lem_18391 h hG 1 i
  have aux_sym_10544 : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) =
      -(j * aux_sym_197 η) := by
    filter_upwards [eventually_filter_eq_lem_24 h hG 1 i, eventually_filter_eq_zero_lem_4 h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (aux_lem_18084 hC.2), e₂, zero_sub]
  have aux_sym_2954 : aux_sym_1399 D η l G (Finsupp.lapply i) =
      G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) := finsupp_lem_69 h hG i
  generalize aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W = v at *
  obtain ⟨iso, add⟩ := O.T.dist_eq_of_eventually_filter_lem (u := G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 i))) (u' := v) (by
    filter_upwards [eventually_filter_eq_zero_lem h hG (finsupp_lem_57 i), eventually_filter_eq_lem_26 h hG ha, aux_sym_10544] with n e₁ e₂ e₃
    rw [← aux_sym_2954, e₁, e₂, e₃, add_neg_cancel])
  have aux_sym_2786 := O.aux_lem_1990 h hG 1 i
  have h₁ : aux_sym_6129 (O.aux_sym_8744 v) (O.G' (aux_sym_53 1 i)) = -(j * aux_sym_197 η) := by
    rw [aux_sym_876, aux_sym_6129, O.aux_sym_9635, O.aux_sym_9635, iso]
    exact h_step_37178
  have h₂ : j * aux_sym_197 η ≤ aux_sym_6129 (O.aux_sym_8744 v) (O.finsetDef_103 1 i) := O.le_of_eventually_filter_lem_6 h hG 1 i (aux_sym_10544.mono fun n hn => by
    rw [hn, aux_sym_876, aux_sym_9868 hN hon (of_finset_lem_20 h hG 1 i _), zero_sub, neg_neg])
  have par : aux_sym_10020.aux_sym_5591 (O.G' (aux_sym_53 1 i)) (O.finsetDef_103 1 i) (O.aux_sym_8744 v) := le_antisymm (aux_sym_2786.aux_le_lem_6218 _) (by linarith)
  rw [O.fld_929 _ (finsupp_lem_57 i), aux_sym_2954, add, aux_sym_7494 _ (O.T.aux_sym_8744.aux_sym_4638 v)]
  exact (aux_sym_5591.aux_lem_114 aux_sym_2786 par).symm

include hγ
theorem aux_sym_1852 (i i' : ℕ) :
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) i
  have hd : (Finsupp.single i' 1 : auxDef_270 p) ≠ 0 := by simp
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  have aux_sym_8686 := (eventually_filter_eq_zero_lem_3 h hG 1 i).2
  have aux_sym_8653 : aux_sym_6129 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [aux_lem_32901, finsupp_eq_lem_118]
    split_ifs with e
    · simp [e, O.Z.aux_eq_lem_7142 hγ one hd]
    · exact O.Z.aux_sym_2729 hγ one (lin_indep_zmod_lem_8 (Ne.symm e))
  have aux_sym_2954 : aux_sym_6129 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.aux_lem_32212 hγ one (finsupp_lem_57 i) (by simp [e])]
      simp
    · rw [O.Z.aux_eq_zero_lem_1381 hγ one (finsupp_lem_57 i) hd (by simp [e]), neg_zero]
  have h_step_37178 := ((O.aux_lem_7941 h hG ha).aux_sym_8338 hγ).1 _ hd
  have h_step_20829 := (O.aux_eq_zero_lem_2129 h hG hγ 1 i hd).2
  have aux_sym_10198 := O.le_of_eventually_filter_lem_20 h hG hγ (aux_lem_18084 (aux_lem_15172 h hG ha).2) (aux_sym_8686.mono fun _ hn AuxStruct50 hB => (hn AuxStruct50 hB).1) hd
  have pf := O.le_of_eventually_filter_lem_20 h hG hγ ((aux_sym_6925 _).1.box _ (aux_lem_18084 (aux_lem_844 h hG ha).2) _ (aux_sym_788.aux_lem_7423 _).2)
    (aux_sym_8686.mono fun _ hn AuxStruct50 hB => (hn AuxStruct50 hB).2) hd
  have le := (O.T.eventually_filter_lem_31 (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_2786 (aux_lem_9292 h hG 1 i)).1.aux_le_lem_6218 (O.Z.F γ (Finsupp.single i' 1))
  have top := O.aux_sym_6579 h hG 1 i
  have neg := O.aux_lem_25204 h hG 1 i
  rw [O.finsupp_lem_21 h hG] at neg
  rw [aux_sym_876] at h_step_37178 h_step_20829
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := aux_lem_27896 z (O.G' (aux_sym_53 1 i)) (O.Z.F 1 (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) i)))
  have t₂ := (aux_lem_27896 z _ _).trans_eq (congrArg (aux_sym_6129 z) top.symm)
  have n₁ := aux_lem_27896 z (O.Z.H 1 (Finsupp.lapply i)) (O.finsetDef_103 1 i)
  have n₂ := (aux_lem_27896 z _ _).trans_eq (congrArg (aux_sym_6129 z) neg.symm)
  rw [aux_sym_876 _ z, aux_sym_876 _ z]
  constructor <;> linarith

theorem aux_sym_127 (g : aux_sym_2902 p j) (i i' : ℕ) :
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).top W)) (O.Z.F γ (zmodDef_53 (aux_sym_53 g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W)) (O.Z.F γ (zmodDef_53 (aux_sym_53 g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have aux_sym_7739 : auxDef_9214 aux_sym_5913 g i = (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).move (aux_sym_7793 _ aux_sym_5913 g) := by simp [auxDef_9214, aux_sym_788.move]
  obtain ⟨top, neg⟩ := aux_sym_788.aux_eq_lem_10598 (W := W) (aux_sym_7793 _ aux_sym_5913 g) (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i)
  have act := O.aux_sym_9433 h hG hγ g (aux_ne_zero_lem_581 1 i')
  rw [aux_lem_32901, finsupp_eq_lem_118] at act
  rw [aux_sym_7739, top, neg, ← aux_eq_lem_8247, ← aux_eq_lem_8247, aux_sym_8744, aux_sym_8744, ← O.T.aux_eq_lem_4487, ← O.T.aux_eq_lem_4487, ← act, aux_eq_lem_1536, aux_eq_lem_1536]
  exact O.aux_sym_1852 h hG hγ i i'
end AuxNs5555

end aux_sym_4249.aux_sym_1256
