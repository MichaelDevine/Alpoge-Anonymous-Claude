module

public import Proofs.Measure.MeasureSubmoduleZmodEq11

import Proofs.Measure.MeasureSubmoduleZmodEq9

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (move aux_eq_lem_10598)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs1518

theorem aux_lem_10161 {B : aux_sym_788} {x : W.M.F} (hx : B.aux_sym_7508 x) : aux_sym_10020.aux_sym_5591 (B.aux_sym_191 W) (B.top W) x := by
  exact ((aux_sym_788.aux_sym_2786 B).aux_iff_lem_232.mp (aux_sym_788.aux_lem_21342 hx)).symm

omit [W.IsDense] in
theorem aux_eq_zero_lem_812 (B : aux_sym_788) : B.aux_sym_191 W ⊞₂ B.top W = 0 := by
  exact (aux_sym_788.aux_sym_2786 (W := W) B).symm

theorem aux_eq_lem_15052 {B : aux_sym_788} {x x' : W.M.F} (hx : B.aux_sym_7508 x) (hx' : B.aux_sym_7508 x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.aux_sym_191 W) ⊞₂ (x ⊞₂ B.aux_sym_191 W) = B.aux_sym_191 W := by
  have h0 := aux_eq_zero_lem_812 (W := W) B
  have ha := aux_sym_5591.box h0 (aux_lem_10161 hx') (aux_lem_10161 (aux_sym_788.aux_lem_7423 B).2)
  rw [← aux_sym_5591.aux_lem_58 h0 ha (aux_lem_10161 hx), aux_sym_7494 (x' ⊞₂ B.aux_sym_191 W) x,
    ← aux_sym_5591.aux_lem_58 h0 (aux_lem_10161 hx) (aux_lem_10161 hx'), e, aux_sym_7494 (B.top W), h0, aux_sym_3680]

variable (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) (g : aux_sym_2902 p j) (i : ℕ)

include h hG

theorem aux_lem_9292 :
    ∀ᶠ n in atTop, aux_sym_6440.AuxNs5301 ((auxDef_9214 aux_sym_5913 g i).top W) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) (aux_sym_1152 G n) := by
  filter_upwards [eventually_filter_eq_lem_20 h hG g i] with n hn
  have o := aux_sym_788.aux_sym_2786 (W := W) (auxDef_9214 aux_sym_5913 g i)
  rw [hn, o.aux_iff_lem_232]
  exact aux_sym_5591.box o (o.aux_iff_lem_232.mp (aux_sym_788.aux_lem_21342 (aux_lem_18084 (aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)).2)))
    (o.aux_iff_lem_232.mp (aux_sym_788.aux_lem_1993 (of_finset_lem_20 h hG g i _)))

theorem eventually_filter_eq_lem_24 : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = -(j * aux_sym_197 η) ∧
    ∀ x, (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 x →
      aux_sym_6129 (aux_sym_1152 G n) (x ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = aux_sym_6129 (aux_sym_1152 G n) x - j * aux_sym_197 η := by
  filter_upwards [aux_lem_9292 h hG g i, eventually_filter_eq_lem_4 h hG (aux_ne_zero_lem_581 g i)] with n hk hF
  have hp : aux_sym_10020.aux_sym_5591 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) ((auxDef_9214 aux_sym_5913 g i).top W) (aux_sym_1152 G n) :=
    ((aux_sym_788.aux_sym_2786 _).aux_iff_lem_232.mp hk).symm
  have hn : aux_sym_6129 (aux_sym_1152 G n) ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = -(j * aux_sym_197 η) := by
    have := hp; rw [aux_sym_10020.aux_sym_5591, (aux_lem_1318 g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_10161 hx) hp, hn]; ring⟩

theorem eventually_filter_eq_zero_lem_4 : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) = 0 :=
  (eventually_filter_eq_zero_lem_3 h hG g i).2.mono fun n hn => by rw [← aux_eq_lem_12005 h hG]; exact (hn ⊥ bot_le).1

theorem aux_eq_lem_10250 : auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) = (auxDef_9214 aux_sym_5913 g i).top W := by
  rw [(aux_lem_1318 g i).top]; exact aux_sym_8606.aux_sym_5057 h hG (aux_lem_12405 g i)

theorem aux_lem_18391 :
    aux_sym_6129 (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) =
      -(j * aux_sym_197 η) := by
  have hu := aux_lem_12405 (p := p) g i
  have hp := aux_lem_10161 (aux_lem_18084 (aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)).2)
  rw [aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_10161 (aux_lem_18084 (aux_lem_15172 h hG (aux_ne_zero_lem_581 g i)).2)) hp, aux_sym_876,
    (aux_sym_8606.nnreal_eq_zero_lem_8 h hG hu).2.1]
  have hm := (aux_sym_8606.zmod_lt_lem_8 h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [aux_sym_10020.aux_sym_5591, (aux_lem_1318 g i).top, aux_sym_876 _ (aux_sym_9505 W _)] at hp
  linarith

end AuxNs1518

namespace AuxNs5555

variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : aux_sym_5666 p γ)

open AuxNs1518

include h hG

theorem aux_sym_6579 (g : aux_sym_2902 p j) (i : ℕ) : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).top W) =
    (O.G' (aux_sym_53 g i) ⊞₂ O.Z.F 1 (zmodDef_53 (aux_sym_53 g i))) ⊞₂ O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) := by
  have hd := aux_ne_zero_lem_581 g i
  rw [← aux_eq_lem_10250 h hG g i, ← aux_lem_20000 O h hG hd]
  refine (O.T.dist_eq_of_eventually_filter_lem ?_).2
  filter_upwards [eventually_filter_eq_lem_4 h hG hd, eventually_filter_eq_lem_11 h hG hd, eventually_filter_eq_zero_lem_4 h hG g i] with n a b c
  rw [aux_eq_lem_10250 h hG g i, (aux_lem_1318 g i).top, a, b, c]; ring

theorem aux_lem_25204 (g : aux_sym_2902 p j) (i : ℕ) : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) =
    O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) ⊞₂
      O.aux_sym_8744 (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) := by
  have hd := aux_ne_zero_lem_581 g i
  have hf := aux_lem_18084 (aux_lem_844 h hG hd).2
  have hC := aux_lem_18084 (aux_lem_15172 h hG hd).2
  have e := aux_eq_lem_15052 hf hC (aux_eq_lem_10250 h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.dist_eq_of_eventually_filter_lem ?_).2
  filter_upwards [eventually_filter_eq_lem_24 h hG g i, eventually_filter_eq_lem_11 h hG hd, eventually_filter_eq_zero_lem_4 h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem finsupp_lem_21 (i : ℕ) : O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.finsetDef_103 1 i := by
  have hd := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) i
  have hC := aux_lem_18084 (aux_lem_15172 h hG hd).2
  have aux_sym_2786 := O.aux_lem_1990 h hG 1 i
  have hy := finsupp_lem_69 h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂
      (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)) =
      aux_sym_6129 (aux_sym_1152 G n) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 i))) +
        aux_sym_6129 (aux_sym_1152 G n) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) := by
    filter_upwards [eventually_filter_eq_zero_lem h hG (finsupp_lem_57 i), eventually_filter_eq_lem_26 h hG hd, eventually_filter_eq_lem_24 h hG 1 i,
      eventually_filter_eq_zero_lem_4 h hG 1 i] with n a b c e
    rw [aux_lem_32901, ← hy, a, ← aux_lem_32901, b, c.2 _ hC, e]; ring
  have k : aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 1 i)) (O.finsetDef_103 1 i)
      (O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)) := by
    have off := of_finset_lem_20 h hG 1 i
    have h₁ := O.aux_le_lem_5381 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)
      (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 i)))
    rw [aux_sym_876, aux_lem_18391 h hG] at h₁
    have h₂ := O.le_of_eventually_filter_lem_6 h hG 1 i (r := j * aux_sym_197 η)
        (u := aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) <| by
      filter_upwards [eventually_filter_eq_lem_24 h hG 1 i, eventually_filter_eq_zero_lem_4 h hG 1 i] with n a c
      have aux_sym_2167 := (aux_sym_788.aux_sym_2786 (W := W) (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i)).aux_iff_lem_232.mp
        (aux_sym_788.aux_lem_1993 (off (Finset.range n)))
      rw [aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_10161 hC) aux_sym_2167.symm, a.2 _ hC, c,
        aux_sym_876, aux_sym_9868 (aux_lem_15172 h hG hd).1 hC (off _), aux_sym_876,
        aux_sym_9868 (aux_sym_788.aux_sym_3123 (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i)).2 (aux_sym_788.aux_lem_7423 _).2 (off _)]
      linarith
    rw [aux_sym_2786.aux_sym_6701]
    linarith [aux_sym_2786.aux_le_lem_6218 (O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W))]
  rw [O.fld_929 _ (finsupp_lem_57 i), hy, ← aux_lem_32901, (O.T.dist_eq_of_eventually_filter_lem add).2, aux_sym_7494 (O.aux_sym_8744 _),
    aux_sym_2786.aux_eq_lem_8972 k]

include hγ

theorem aux_sym_1852 (i i' : ℕ) :
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : auxDef_270 p) ≠ 0 := by simp
  have e₁ : zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) i) = Finsupp.single i 1 := by rw [aux_lem_32901, finsupp_eq_lem_118]
  have hd := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) i
  have hC := aux_lem_18084 (aux_lem_15172 h hG hd).2
  have aux_sym_875 := (aux_sym_6925 (auxDef_9214 aux_sym_5913 1 i)).1.box _ (aux_lem_18084 (aux_lem_844 h hG hd).2) _ (aux_sym_788.aux_lem_7423 _).2
  have h_step_7263 := O.aux_eq_zero_lem_2129 h hG hγ 1 i hd'
  have aux_sym_4746 := ((O.aux_lem_1990 h hG 1 i).aux_sym_6701 _).1 h_step_7263.1
  have aux_sym_7755 := (eventually_filter_eq_zero_lem_3 h hG 1 i).2
  have aux_sym_10198 := O.le_of_eventually_filter_lem_20 h hG hγ hC (aux_sym_7755.mono fun n hn AuxStruct50 hB => (hn AuxStruct50 hB).1) hd'
  have pf := O.le_of_eventually_filter_lem_20 h hG hγ aux_sym_875 (aux_sym_7755.mono fun n hn AuxStruct50 hB => (hn AuxStruct50 hB).2) hd'
  have aux_sym_9571 : aux_sym_6129 (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.aux_eq_lem_7142 (γ := 1) (γ' := γ) (aux_sym_5666.const 1) hγ hd']; simp
    · exact O.Z.aux_sym_2729 (γ := 1) (γ' := γ) (aux_sym_5666.const 1) hγ (lin_indep_zmod_lem_8 hi)
  have aux_sym_4364 : aux_sym_6129 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.aux_lem_32212 (γ := γ) (γ' := 1) hγ (aux_sym_5666.const 1) (finsupp_lem_57 i) (by simp)]; simp
    · rw [O.Z.aux_eq_zero_lem_1381 (γ := γ) (γ' := 1) hγ (aux_sym_5666.const 1) (finsupp_lem_57 i) hd'
        (by simp [hi]), neg_zero]
  have aux_sym_2786 : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).top W) ⊞₂ O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) =
      0 := by
    rw [← (O.T.dist_eq_of_eventually_filter_lem ?_).2, aux_sym_788.aux_sym_2786]
    · exact aux_sym_3844.AuxStruct334.aux_eq_zero_lem_919 _
    filter_upwards [eventually_filter_eq_lem_24 h hG 1 i, eventually_filter_eq_lem_4 h hG hd] with n a b
    rw [aux_sym_788.aux_sym_2786, aux_eq_zero_lem_235, (aux_lem_1318 1 i).top, b, a.1]; ring
  have s := aux_le_lem_7342 aux_sym_2786 (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := aux_lem_27896 (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (aux_sym_53 1 i) ⊞₂ O.Z.F 1 (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) i))) (O.aux_sym_8744 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 i))))
  have t₂ := aux_lem_27896 (O.Z.F γ (Finsupp.single i' 1)) (O.G' (aux_sym_53 1 i))
    (O.Z.F 1 (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) i)))
  have n₁ := aux_lem_27896 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.finsetDef_103 1 i)
    (O.aux_sym_8744 (auxDef_6216 G (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W))
  have n₂ := aux_lem_27896 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.finsetDef_103 1 i)
  rw [← aux_sym_6579 O h hG, e₁] at t₁
  rw [e₁, aux_sym_876 (O.Z.F γ _) (O.Z.F 1 _), aux_sym_9571] at t₂
  rw [← finsupp_lem_21 O h hG, ← aux_lem_25204 O h hG] at n₁
  rw [aux_sym_4364, ← finsupp_lem_21 O h hG] at n₂
  rw [aux_sym_876] at h_step_7263
  rw [aux_sym_876 (O.aux_sym_8744 _), aux_sym_876 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W))]
  constructor <;> linarith [h_step_7263.2]

theorem aux_sym_127 (g : aux_sym_2902 p j) (i i' : ℕ) :
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).top W)) (O.Z.F γ (zmodDef_53 (aux_sym_53 g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    aux_sym_6129 (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W)) (O.Z.F γ (zmodDef_53 (aux_sym_53 g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have h_step_27897 : auxDef_9214 aux_sym_5913 g i = (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).move (aux_sym_7793 _ aux_sym_5913 g) := by
    simp only [auxDef_9214, aux_sym_788.move, map_one, mul_one]
  have hd' : zmodDef_53 (aux_sym_253 i' : aux_sym_7019 p j) ≠ 0 := by rw [finsupp_eq_lem_118]; simp
  have aux_sym_8653 : O.Z.F γ (zmodDef_53 (aux_sym_53 g i')) = O.T.b.aux_sym_4638 g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← finsupp_eq_lem_118, O.aux_sym_9433 h hG hγ g hd']
  have aux_sym_4369 : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).top W) = O.T.b.aux_sym_4638 g (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).top W)) := by
    rw [O.T.aux_eq_lem_4487, aux_eq_lem_8247, h_step_27897, (aux_sym_788.aux_eq_lem_10598 _ _).1]
  have en : O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = O.T.b.aux_sym_4638 g (O.aux_sym_8744 ((auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W)) := by
    rw [O.T.aux_eq_lem_4487, aux_eq_lem_8247, h_step_27897, (aux_sym_788.aux_eq_lem_10598 _ _).2]
  rw [aux_sym_8653, aux_sym_4369, en, aux_eq_lem_1536, aux_eq_lem_1536]; exact O.aux_sym_1852 h hG hγ i i'

end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
