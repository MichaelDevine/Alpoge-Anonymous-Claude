module

public import Proofs.Measure.MeasureSubmoduleZmodEq10

import Proofs.Measure.MeasureSubmoduleZmodEq9

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_10028 aux_lem_1103 nnreal_eq_lem_69 aux_sym_1736 aux_eq_lem_5471 aux_lem_22905)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_10195 aux_eq_zero_lem_1355)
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

namespace AuxNs1518

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Γ : Type} [Group Γ] (a : AuxStruct247 Γ M) (g : Γ)

theorem aux_eq_lem_1536 (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y

theorem aux_lem_31631 : AuxNs1320 {x : M.F × M.F | a.aux_sym_4638 g x.1 = x.2} := by
  refine ⟨aux_eq_zero_lem_1355 _ _, fun c x x' (hx : a.aux_sym_4638 g x = x') => hx ▸ aux_sym_10195 _ _ c x,
    fun x x' y y' (hx : a.aux_sym_4638 g x = x') (hy : a.aux_sym_4638 g y = y') => hx ▸ hy ▸ aux_sym_1736 _ _ x y,
    isClosed_eq ((aux_lem_22905 _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (aux_eq_lem_12801 p _ _ _ (a.hom g) (a.aux_sym_6360 g Unit)).symm.trans
      (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [Function.leftInverse_invFun (aux_sym_138 p).injective]
  exact hz w hw

end AuxNs1518

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs5555

variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : aux_sym_5666 p γ)

open AuxNs1518

include h hG

theorem aux_eq_lem_14317 (g : aux_sym_2902 p j) {c : AuxNs6406 p} (hc : ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a)) {d : auxDef_270 p}
    (hd : d ≠ 0) :
    O.T.b.aux_sym_4638 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.submodule_zmod_fld _ hd, O.submodule_zmod_fld _ hcd, O.T.fld_396 g _ (submodule_zmod_lem_4 h hG d)]
  refine (O.T.eq_of_eventually_filter_lem_7 (submodule_zmod_lem_4 h hG (c.1 d)) ?_).symm
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, submodule_zmod_le_lem d] with n hn hB
  rw [aux_eq_lem_8247, aux_eq_lem_1223 h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem aux_eq_lem_8077 {g : aux_sym_2902 p j} {i : ℕ} (hg : AuxNs4788.AuxStruct101 g i) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ)
    (hi : finsuppDef_57 p i φ) : O.T.b.aux_sym_4638 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := aux_exists_lem_34 h hG hφ hi
  rw [O.fld_929 φ hφ, O.T.aux_eq_lem_4487, aux_eq_lem_8247, hy _ _ (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg) hI.symm]

theorem aux_le_lem_5863 (g : aux_sym_2902 p j) (i : ℕ) {d : auxDef_270 p} (hd : d ≠ 0) :
    0 ≤ aux_sym_6129 (O.finsetDef_103 g i) (O.Z.F 1 d) := by
  have h_step_28050 := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have hw := aux_eq_lem_3187 h hG (aux_ne_zero_lem_581 g i)
  have key : ∀ᶠ n in atTop, dist (aux_sym_2010 G g ((Finset.range n).erase i)) (aux_sym_1152 G n) = √(j * aux_sym_197 η) ∧
      dist (aux_sym_2010 G g ((Finset.range n).erase i)) (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * aux_sym_197 η) := by
    filter_upwards [eventually_filter_eq_lem_20 h hG g i, AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i,
      submodule_zmod_le_lem d] with n hV hn hi hB
    set x := aux_sym_2010 G g ((Finset.range n).erase i)
    have h0 : aux_sym_6129 (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) x = 0 := aux_sym_9868 h_step_28050.1 (aux_lem_18084 h_step_28050.2) (of_finset_lem_20 h hG g i _)
    have hxx : aux_sym_2804 x ^ 2 = n * (j * aux_sym_197 η) - j * aux_sym_197 η := by
      have h_step_29830 := aux_eq_lem_13614 h hG (G := G) n; rw [aux_sym_2604, hV, aux_eq_lem_15214, h0, hw] at h_step_29830; linarith
    have hxV : aux_sym_6129 x (aux_sym_1152 G n) = aux_sym_2804 x ^ 2 := by
      rw [hV, (nnreal_eq_lem_69 (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, aux_sym_876, h0, aux_sym_2604, zero_add]
    have hsum : (n - 1 : ℝ) * (j * aux_sym_197 η) ≤ aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (sum_lem_175 _ _ _)
      rw [Finset.sum_congr rfl fun l hl => eq_of_finset_lem_74 h hG hB (aux_ne_zero_lem_581 g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_lem, hxx, submodule_zmod_eq_lem h hG hd hB, aux_sym_876]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_lem, hxV, ← aux_sym_2604 (aux_sym_1152 G n), aux_eq_lem_13614 h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * aux_sym_197 η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.finsetDef_103 g i) _ ≤ _ from O.submodule_zmod_fld d hd ▸
    O.T.dist_le_of_eventually_filter_lem_8 (finset_lem_35 h hG g i) (submodule_zmod_lem_4 h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [dist_lem, show aux_sym_2804 (O.finsetDef_103 g i) = _ from O.T.aux_eq_lem_16316 (finset_lem_35 h hG g i)
    (key.mono fun _ hn => hn.1), O.log_eq_lem_56 h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem aux_sym_9433 (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    O.T.b.aux_sym_4638 g (O.Z.F γ (zmodDef_53 a)) = O.Z.F γ (zmodDef_53 (g.1 a)) := by
  obtain ⟨c, hc⟩ := aux_lem_28258 g
  obtain ⟨n, hn⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  have hcone := O.Z.aux_lem_5763 O.Z (aux_lem_31631 O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (zmodDef_53 a) ha
  · exact fun d hd => O.aux_eq_lem_14317 h hG g hc (by rintro rfl; exact hd (by simp [aux_sym_5910]))
  · intro φ hφ aux_sym_3171
    show O.T.b.aux_sym_4638 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [aux_eq_lem_9791 hn hc aux_sym_3171]
    exact O.aux_eq_lem_8077 h hG hn hφ aux_sym_3171

theorem le_of_submodule_zmod_lem {i : ℕ} {u : W.M.F} (hu : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i) u)
    (hz : ∀ d, ¬ aux_sym_5910 p i d → ∀ᶠ n in atTop,
      aux_sym_6129 (aux_sym_1152 G n) u ≤ aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) u)
    {d : auxDef_270 p} (hd : d ≠ 0) : 0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  have hcone := O.Z.aux_decl_194 (aux_le_lem_10028 O.T.mass (O.aux_sym_8744 u)) i ?_ ?_ hγ
  · rw [aux_sym_876]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.le_of_submodule_zmod_lem_2 h hG (by rintro rfl; exact hd' (by simp [aux_sym_5910])) (hz d' hd')
  · intro φ hφ aux_sym_3171
    show 0 ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.Z.H 1 φ)
    rw [O.fld_929 φ hφ]
    obtain ⟨I, hdisj, h_step_21010⟩ := aux_exists_lem_34 h hG hφ aux_sym_3171
    have h0 : aux_sym_6129 u (aux_sym_1399 D η l G φ) = 0 :=
      (aux_sym_876 _ _).trans (eq_zero_of_finset_lem_24 hdisj.symm (finset_finsupp_eq_zero_lem h hG hφ).1 h_step_21010 hu)
    exact h0 ▸ O.aux_le_lem_5381 u (aux_sym_1399 D η l G φ)

theorem aux_sym_233 {i : ℕ} {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i)) u) {d : auxDef_270 p}
    (hd : d ≠ 0) :
    0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  refine O.le_of_submodule_zmod_lem h hG hγ (hu.aux_sym_7447 (of_finset_lem_354 _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := aux_eq_lem_7639 (j := j) d'
  obtain ⟨g, hga, aux_sym_8976⟩ := aux_lem_6651 hd'
  filter_upwards [submodule_zmod_eq_lem_3 h hG (aux_lem_21501 aux_sym_8976 hu)] with n hn
  exact hga ▸ hn.1.ge

theorem le_of_eventually_filter_lem_20 {g : aux_sym_2902 p j} {i : ℕ} {u : W.M.F} (hu : (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 u)
    (hz : ∀ᶠ n in atTop, ∀ AuxStruct50 ≤ aux_sym_7833 p n, aux_sym_6129 (aux_sym_3952 G AuxStruct50 n) u = 0) {d : auxDef_270 p} (hd : d ≠ 0) :
    0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  obtain ⟨n, hn, hi⟩ := ((AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)).exists
  refine O.le_of_submodule_zmod_lem h hG hγ (aux_lem_21934 hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, submodule_zmod_le_lem d'] with m hm hB
  rw [← aux_eq_lem_12005 h hG, hm _ bot_le, hm _ hB]

theorem aux_eq_zero_lem_2129 (g : aux_sym_2902 p j) (i : ℕ) {d : auxDef_270 p} (hd : d ≠ 0) :
    aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.Z.F γ d) ∧ aux_sym_6129 (O.finsetDef_103 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨h_step_19063, hoff⟩ := O.aux_lem_9093 h hG g i
  have h_step_47818 := O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g i)
  obtain ⟨n, hn, aux_sym_7472⟩ := ((AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.aux_decl_194 (aux_lem_1103 O.T.mass h_step_19063) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (h_step_47818.aux_sym_8338 hγ).1 d hd
    rw [aux_sym_876] at h0 ⊢
    linarith [(h_step_19063.aux_sym_6701 _).1 (hcone.1 d hd)]
  · intro d' hd'
    have aux_sym_6653 : d' ≠ 0 := by rintro rfl; exact hd' (by simp [aux_sym_5910])
    have h0 := (h_step_47818.aux_sym_8338 aux_sym_2444.aux_lem_24873).1 d' aux_sym_6653
    have h1 := O.aux_le_lem_5863 h hG g i aux_sym_6653
    rw [aux_sym_876] at h0 h1
    exact (h_step_19063.aux_sym_6701 _).2 (by linarith [h_step_19063.aux_le_lem_6218 (O.Z.F 1 d')])
  · intro φ hφ aux_sym_3171
    show aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.Z.H 1 φ)
    rw [O.fld_929 φ hφ]
    obtain ⟨I, hdisj, h_step_21010⟩ := aux_exists_lem_34 h hG hφ aux_sym_3171
    exact (hoff _ (of_finset_lem_35 hn aux_sym_7472 hdisj h_step_21010)).1

end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
