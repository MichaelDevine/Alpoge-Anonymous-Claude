module

public import Proofs.Measure.MeasureSubmoduleZmodDefs
import Proofs.Measure.MeasureSubmoduleZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
open AuxNs1518

omit [W.IsDense] in
theorem aux_sym_9635 (u : W.M.F) : aux_sym_2804 (O.aux_sym_8744 u) = aux_sym_2804 u := (aux_sym_6440.aux_le_lem_396 _ _ _ u u).2
omit [W.IsDense] in
theorem aux_le_lem_5381 (u u' : W.M.F) : aux_sym_6129 u u' ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.aux_sym_8744 u') := (aux_sym_6440.aux_le_lem_396 _ _ _ u u').1

include h hG
theorem le_of_submodule_zmod_lem_2 {d : auxDef_270 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) u ≤ aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.Z.F 1 d) := by
  rw [O.submodule_zmod_fld d hd, aux_sym_876]
  exact O.T.le_of_eventually_filter_lem_14 (submodule_zmod_lem_4 h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem log_eq_lem_56 {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_2804 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.submodule_zmod_fld d hd, O.T.aux_eq_lem_16316 (submodule_zmod_lem_4 h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submodule_zmod_le_lem d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_lem, submodule_zmod_eq_lem h hG hd hn, ← aux_sym_2604, aux_eq_lem_13614 h hG, aux_sym_876, aux_eq_lem_2213 h hG hn]
  congr 1
  ring

theorem log_eq_lem_6 : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : auxDef_270 p) ≠ 0 := by simp
  have := O.Z.aux_eq_lem_7142 (γ := 1) (γ' := 1) (aux_sym_5666.const 1) (aux_sym_5666.const 1) hd
  rw [aux_sym_2604, O.log_eq_lem_56 h hG hd] at this
  simp [this]

theorem aux_lem_7941 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : O.Z.AuxNs3975 (O.G' a) := by
  refine O.Z.aux_lem_3759 (fun d hd => O.le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_le_lem d, eventually_filter_subset_lem_2 a, eventually_filter_eq_lem_26 h hG ha] with n hn ha' e
    rw [e, eq_of_finset_lem_74 h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((AuxNs5229.eventually_lem hφ).and (eventually_filter_subset_lem_2 a)).exists
    have one : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨aux_sym_2786, -, -, -, aux_sym_10934⟩ := finset_ne_zero_lem_13 h hG one
    have e := (aux_sym_2786.aux_sym_6701 _).1 (aux_sym_10934 a ha ha')
    have e₁ : aux_sym_6129 (G.up (j + 1) (aux_sym_9634 a)) (aux_sym_4576 G n) = j * aux_sym_197 η := by rw [aux_sym_876, aux_sym_4576, eq_of_finset_lem_74 h hG le_rfl ha ha']
    have e₂ : aux_sym_6129 (G.up (j + 1) (aux_sym_9634 a)) (aux_sym_3952 G (LinearMap.ker φ ⊓ aux_sym_7833 p n) n) = j * aux_sym_197 η := by
      rw [aux_sym_876, eq_of_finset_lem_74 h hG inf_le_right ha ha']
    rw [O.fld_929 φ hφ, eq_of_finsupp_lem_7 h hG hφ hn]
    refine le_trans (le_trans ?_ (aux_lem_27896 _ _ _)) (O.aux_le_lem_5381 _ _)
    linarith

theorem aux_lem_24970 {y : W.M.F} (hy : AuxNs4587 p j y) : O.Z.AuxNs3975 (O.aux_sym_8744 y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have aux_sym_9193 : ∀ s : Finset ℕ, Disjoint (s.image fun i => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ AuxStruct50 ≤ aux_sym_7833 p n, aux_sym_6129 (aux_sym_3952 G AuxStruct50 n) y = 0 := fun n AuxStruct50 hB =>
    eq_zero_of_finset_lem_24 (aux_sym_9193 _) (aux_le_lem_4179 h hG hB).1 ((aux_le_lem_4179 h hG hB).2.1.aux_sym_7447 (of_finset_lem_354 _)) hI
  refine O.Z.aux_lem_3759 (fun d hd => O.le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_le_lem d] with n hn
    rw [← aux_eq_lem_12005 h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (AuxNs5229.eventually_lem hφ).exists
    have on := (finset_finsupp_eq_zero_lem h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.fld_929 φ hφ, aux_sym_876]
    exact (eq_zero_of_finset_lem_24 (aux_sym_9193 _) (finset_finsupp_eq_zero_lem h hG hφ).1 on hI).ge.trans (O.aux_le_lem_5381 _ _)

theorem aux_lem_1990 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6440.aux_sym_9799 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) := by
  have hG' := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have h_step_11305 : aux_sym_7570 (aux_sym_1152 G) (aux_sym_1152 G) := (aux_lem_10951 (aux_sym_1152 G) 0).congr (Eventually.of_forall fun _ => aux_sym_3680 _)
  have e : ∀ᶠ n in atTop, aux_sym_1152 G n = aux_sym_2010 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)) :=
    (eventually_filter_eq_lem_20 h hG g i).mono fun _ hn => hn.trans (aux_sym_7494 _ _)
  rw [aux_sym_6440.aux_sym_9799, aux_sym_7494, finsetDef_103, O.T.eq_of_eventually_filter_lem_3 (finset_lem_35 h hG g i) (h_step_11305.congr e), ← O.T.eq_of_eventually_filter_lem_7 h_step_11305 e,
    O.T.aux_eq_zero_lem_1954]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (nnreal_eq_lem_69 (aux_sym_2010 G g ((Finset.range n).erase i)) (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem le_of_eventually_filter_lem_6 (g : aux_sym_2902 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ aux_sym_6129 (aux_sym_2010 G g ((Finset.range n).erase i)) u - aux_sym_6129 (aux_sym_1152 G n) u) :
    r ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.finsetDef_103 g i) := by
  rw [aux_sym_876]
  exact O.T.le_of_eventually_filter_lem_14 (finset_lem_35 h hG g i) u hu

theorem aux_lem_9093 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_6440.aux_sym_9799 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) ∧
    ∀ u, (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W u → aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.aux_sym_8744 u) ∧ aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.aux_sym_8744 u) = 0 := by
  have aux_sym_2786 := O.aux_lem_1990 h hG g i
  refine ⟨aux_sym_2786, fun u hu => ?_⟩
  have hG' := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have h₁ : 0 ≤ aux_sym_6129 (O.G' (aux_sym_53 g i)) (O.aux_sym_8744 u) := (aux_sym_9868 hG'.1 (aux_lem_18084 hG'.2) hu).ge.trans (O.aux_le_lem_5381 _ _)
  have h₂ := O.le_of_eventually_filter_lem_6 h hG g i ((submodule_zmod_eq_lem_3 h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := aux_sym_2786.aux_le_lem_6218 (O.aux_sym_8744 u)
  rw [aux_sym_2786.aux_sym_6701, aux_sym_876 (O.G' _)] at *
  constructor <;> linarith

theorem aux_lem_20000 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : O.aux_sym_8744 (auxDef_6216 G (aux_sym_9634 a)) = O.G' a ⊞₂ O.Z.F 1 (zmodDef_53 a) := by
  have e : ∀ᶠ n in atTop, auxDef_6216 G (aux_sym_9634 a) ⊞₂ aux_sym_1152 G n =
      aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 a}) n ⊞₂ G.up (j + 1) (aux_sym_9634 a) :=
    (eventually_filter_subset_lem_2 a).mono fun _ => submodule_zmod_eq_of_finset_lem h hG ha
  rw [aux_sym_7494, O.submodule_zmod_fld _ ha, O.T.eq_of_eventually_filter_lem_3 (submodule_zmod_lem_4 h hG _) ((aux_lem_10951 _ _).congr e), ← O.T.eq_of_eventually_filter_lem_7 (aux_lem_10951 _ _) e,
    ← O.T.aux_sym_7408]
  filter_upwards [e, eventually_filter_eq_lem_11 h hG ha, eventually_filter_eq_lem_26 h hG ha, submodule_zmod_le_lem (zmodDef_53 a)] with n hn hf hG' hB
  rw [← hn, hG', aux_eq_lem_2213 h hG hB, (nnreal_eq_lem_69 (auxDef_6216 G (aux_sym_9634 a)) (aux_sym_1152 G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, aux_eq_lem_13614 h hG, add_comm]
end AuxNs5555

end aux_sym_4249.aux_sym_1256
