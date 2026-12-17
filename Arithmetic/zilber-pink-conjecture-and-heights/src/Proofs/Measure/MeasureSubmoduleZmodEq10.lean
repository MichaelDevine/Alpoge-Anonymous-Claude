module

public import Proofs.Measure.MeasureSubmoduleZmodDefs3
import Proofs.Measure.MeasureSubmoduleZmodEq9

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_9868 aux_lem_10951)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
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

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : aux_sym_5666 p γ)
open AuxNs1518

private theorem aux_eq_lem_12972 (x y : W.M.F) : aux_sym_6129 (x ⊞₂ y) x = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [aux_sym_876, aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127]; ring
omit [W.IsDense] in
theorem aux_sym_9635 (u : W.M.F) : aux_sym_2804 (O.aux_sym_8744 u) = aux_sym_2804 u :=
  O.T.aux_sym_8744.aux_eq_lem_13179 u
omit [W.IsDense] in
theorem aux_le_lem_5381 (u u' : W.M.F) : aux_sym_6129 u u' ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.aux_sym_8744 u') :=
  O.T.aux_sym_8744.aux_le_lem_6218 u u'
include h hG
theorem le_of_submodule_zmod_lem_2 {d : auxDef_270 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) u ≤ aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.Z.F 1 d) := by
  rw [aux_sym_876, O.submodule_zmod_fld d hd]
  exact O.T.le_of_eventually_filter_lem_14 (submodule_zmod_lem_4 h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem log_eq_lem_56 {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_2804 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.submodule_zmod_fld d hd, O.T.aux_eq_lem_16316 (submodule_zmod_lem_4 h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submodule_zmod_le_lem d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_lem, submodule_zmod_eq_lem h hG hd hn, ← aux_sym_2604, aux_eq_lem_13614 h hG n, aux_sym_876,
    aux_eq_lem_2213 h hG hn]
  ring_nf
theorem log_eq_lem_6 : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.aux_eq_lem_7142 (aux_sym_5666.const 1) (aux_sym_5666.const 1) (aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) 0)
  erw [aux_sym_2604, O.log_eq_lem_56 h hG (aux_ne_zero_lem_581 _ 0)] at e
  simp [e, Measure.real]
theorem aux_lem_7941 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : O.Z.AuxNs3975 (O.G' a) := by
  refine O.Z.aux_lem_3759 (fun d hd => O.le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_filter_eq_lem_26 h hG ha, submodule_zmod_le_lem d, eventually_filter_subset_lem_2 a] with n e hn hs
    exact (e.trans (eq_of_finset_lem_74 h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (eventually_filter_subset_lem_2 a))
  have hs := (hn n le_rfl).2
  obtain ⟨aux_sym_2786, -, -, -, h_step_7263⟩ := finset_ne_zero_lem_13 h hG (aux_sym_7945.aux_lem_851 n)
  have := (aux_sym_2786.aux_sym_6701 _).1 (h_step_7263 a ha hs)
  rw [aux_sym_4576, aux_sym_876 _ (aux_sym_3952 G _ n), eq_of_finset_lem_74 h hG le_rfl ha hs] at this
  rw [O.fld_929 φ hφ, eq_of_finsupp_lem_7 h hG hφ fun i hi => (hn i hi).1, linearMapDef_22]
  refine le_trans ?_ ((aux_lem_27896 _ _ _).trans (O.aux_le_lem_5381 _ _))
  rw [aux_sym_876, eq_of_finset_lem_74 h hG inf_le_right ha hs]
  linarith
theorem aux_lem_24970 {y : W.M.F} (hy : AuxNs4587 p j y) : O.Z.AuxNs3975 (O.aux_sym_8744 y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have aux_sym_2866 : ∀ n, Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) I := fun n =>
    Finset.disjoint_left.2 (by simp [finsetDef_233, hoff])
  refine O.Z.aux_lem_3759 (fun d hd => O.le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_le_lem d] with n hn
    rw [← aux_eq_lem_12005 h hG,
      eq_zero_of_finset_lem_24 (aux_sym_2866 n) (aux_le_lem_4179 h hG bot_le).1 (aux_sym_7945.of_submodule_zmod_lem_2 h hG bot_le) hI,
      eq_zero_of_finset_lem_24 (aux_sym_2866 n) (aux_le_lem_4179 h hG hn).1 (aux_sym_7945.of_submodule_zmod_lem_2 h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.fld_929 φ hφ, aux_sym_876]
  exact (eq_zero_of_finset_lem_24 (aux_sym_2866 d₀) (finset_finsupp_eq_zero_lem h hG hφ).1 ((finset_finsupp_eq_zero_lem h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.aux_le_lem_5381 _ _)
theorem aux_lem_1990 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6440.aux_sym_9799 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) := by
  have hV := eventually_filter_eq_lem_20 h hG g i
  have aux_sym_2081 : aux_sym_7570 (aux_sym_1152 G) fun n => aux_sym_2010 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)) :=
    (aux_lem_10951 (aux_sym_1152 G) 0).congr (hV.mono fun n hn => by rw [aux_sym_3680, hn, aux_sym_7494])
  rw [aux_sym_6440.aux_sym_9799, finsetDef_103, aux_sym_7494, O.T.eq_of_eventually_filter_lem_3 (finset_lem_35 h hG g i) aux_sym_2081 (hV.mono fun n hn => by
    rw [aux_sym_7494, hn, aux_sym_2604, aux_eq_lem_15214, aux_eq_lem_12972, aux_sym_7494, aux_eq_lem_12972, aux_sym_876]; ring),
    ← O.T.aux_eq_zero_lem_1954]
  exact O.T.eq_of_eventually_filter_lem_7 aux_sym_2081 (hV.mono fun n hn => (aux_sym_7494 _ _).trans hn.symm)
theorem le_of_eventually_filter_lem_6 (g : aux_sym_2902 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ aux_sym_6129 (aux_sym_2010 G g ((Finset.range n).erase i)) u - aux_sym_6129 (aux_sym_1152 G n) u) :
    r ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.finsetDef_103 g i) := by
  rw [aux_sym_876, finsetDef_103]
  exact O.T.le_of_eventually_filter_lem_14 (finset_lem_35 h hG g i) u hu
theorem aux_lem_9093 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6440.aux_sym_9799 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) ∧
    ∀ u, (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W u →
      aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.aux_sym_8744 u) ∧ aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.aux_sym_8744 u) = 0 := by
  have aux_sym_2786 := O.aux_lem_1990 h hG g i
  refine ⟨aux_sym_2786, fun u hu => ?_⟩
  have h_step_4260 := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have h₁ := (aux_sym_9868 h_step_4260.1 (aux_lem_18084 h_step_4260.2) hu).ge.trans (O.aux_le_lem_5381 _ u)
  have h₂ := O.le_of_eventually_filter_lem_6 h hG g i ((submodule_zmod_eq_lem_3 h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := aux_sym_2786.aux_le_lem_6218 (O.aux_sym_8744 u)
  rw [aux_sym_876] at h₃
  exact ⟨(aux_sym_2786.aux_sym_6701 _).2 (by rw [aux_sym_876]; linarith), by linarith⟩
theorem aux_lem_20000 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : O.aux_sym_8744 (auxDef_6216 G (aux_sym_9634 a)) = O.G' a ⊞₂ O.Z.F 1 (zmodDef_53 a) := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1669 ha
  have key : ∀ᶠ n in atTop, auxDef_6216 G (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ aux_sym_1152 G n =
      aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g 0)}) n ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g 0)) := by
    filter_upwards [eventually_filter_eq_lem_27 h hG g, AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop 0] with n hV hg h0
    have h_step_51736 := Finset.mem_range.2 h0
    erw [aux_eq_lem_9755 h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, aux_sym_7945.finset_eq_lem_14,
      hV.2, aux_sym_2010,
      aux_sym_7494, (aux_sym_7945.aux_eq_lem_13131 (aux_sym_7945.aux_lem_21082 g _)
        (fun k _ => aux_sym_7945.aux_lem_10371 h hG (c := False) (aux_sym_7945.aux_lem_5230 g k)) h_step_51736
        (aux_sym_7945.aux_lem_3000 h hG (c' := True) (aux_sym_7945.aux_lem_5230 g 0))).2,
      (aux_sym_7945.aux_eq_lem_13131 (aux_sym_7945.aux_lem_21082 g _)
        (fun k _ => aux_sym_7945.aux_lem_10371 h hG (c := k ∈ ({0} : Finset ℕ))
          (aux_sym_7945.aux_lem_5230 g k)) h_step_51736
        (aux_sym_7945.aux_lem_3000 h hG (c' := False) (aux_sym_7945.aux_lem_5230 g 0))).2]
    exact aux_eq_lem_11186 fun k _ => by split_ifs <;> simp_all [aux_sym_7945.aux_sym_283, aux_sym_7494]
  have e := O.T.eq_of_eventually_filter_lem_3 (submodule_zmod_lem_4 h hG (zmodDef_53 (aux_sym_53 g 0))) ((aux_lem_10951 _ _).congr key) (by
    filter_upwards [key, submodule_zmod_le_lem (zmodDef_53 (aux_sym_53 g 0)), eventually_filter_eq_lem_11 h hG ha, eventually_filter_eq_lem_26 h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, aux_sym_7494 _ (aux_sym_1152 G n), aux_sym_876, aux_eq_lem_12972, ← aux_sym_2604, aux_eq_lem_13614 h hG n, e₁,
      aux_eq_lem_2213 h hG hB, e₂])
  rw [O.submodule_zmod_fld _ ha, aux_sym_7494, e, ← O.T.eq_of_eventually_filter_lem_7 (aux_lem_10951 _ _) key]
  exact O.T.aux_sym_7408 _
end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
