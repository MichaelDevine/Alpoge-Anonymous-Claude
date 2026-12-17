module

public import Proofs.Measure.MeasureSubmoduleLinearMapEq2
import Proofs.Measure.MeasureSubmoduleZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace AuxNs1518
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Γ : Type} [Group Γ] (a : AuxStruct247 Γ M) (g : Γ)

theorem aux_eq_lem_1536 (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y

theorem aux_lem_31631 : AuxNs1320 {x : M.F × M.F | a.aux_sym_4638 g x.1 = x.2} where
  zero := aux_eq_zero_lem_1355 _ _
  smul := by
    rintro c x _ (rfl : a.aux_sym_4638 g x = _)
    exact aux_sym_10195 _ _ c x
  box := by
    rintro x _ y _ (rfl : a.aux_sym_4638 g x = _) (rfl : a.aux_sym_4638 g y = _)
    exact aux_sym_1736 _ _ x y
  closed := isClosed_eq ((aux_lem_22905 (a.hom g) (a.aux_sym_6360 g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((aux_eq_lem_12801 p _ _ _ (a.hom g) (a.aux_sym_6360 g Unit)).symm.trans (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [Function.leftInverse_invFun (aux_sym_138 p).injective v]
    exact hz v hv'

end AuxNs1518

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
open AuxNs1518
include h hG

theorem aux_eq_lem_14317 (g : aux_sym_2902 p j) {c : AuxNs6406 p} (hc : ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a)) {d : auxDef_270 p} (hd : d ≠ 0) :
    O.T.b.aux_sym_4638 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, aux_sym_3952 G (Submodule.span (ZMod p) {c.1 d}) n =
      (auxDef_8671 W j).aux_sym_4638 g (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [AuxNs4788.eventually_filter_lem_39 g, submodule_zmod_le_lem d] with n hn hB
    rw [aux_eq_lem_8247, aux_eq_lem_1223 h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.submodule_zmod_fld d hd, O.submodule_zmod_fld _ (by simpa using hd), O.T.fld_396 g _ (submodule_zmod_lem_4 h hG d), O.T.eq_of_eventually_filter_lem_7 (submodule_zmod_lem_4 h hG _) e]

theorem aux_eq_lem_8077 {g : aux_sym_2902 p j} {i : ℕ} (hg : AuxNs4788.AuxStruct101 g i) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hi : finsuppDef_57 p i φ) :
    O.T.b.aux_sym_4638 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := aux_exists_lem_34 h hG hφ hi
  rw [O.fld_929 φ hφ, O.T.aux_eq_lem_4487, aux_eq_lem_8247, on _ _ (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg) hI.symm]

theorem aux_le_lem_5863 (g : aux_sym_2902 p j) (i : ℕ) {d : auxDef_270 p} (hd : d ≠ 0) : 0 ≤ aux_sym_6129 (O.finsetDef_103 g i) (O.Z.F 1 d) := by
  have hG' := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have h_step_2443 := aux_eq_lem_3187 h hG (aux_ne_zero_lem_581 g i)
  have h_step_52272 : aux_sym_2804 (O.finsetDef_103 g i) ^ 2 = j * aux_sym_197 η := by rw [(dist_eq_lem_16 (O.aux_lem_1990 h hG g i)).1, O.aux_sym_9635, h_step_2443]
  have h_step_46425 := O.log_eq_lem_56 h hG hd
  have pos : 0 ≤ Real.log p + j * aux_sym_197 η := by rw [← h_step_52272, ← h_step_46425]; positivity
  have le : dist (O.finsetDef_103 g i) (O.Z.F 1 d) ≤ √(Real.log p + j * aux_sym_197 η) := by
    rw [O.submodule_zmod_fld d hd]
    refine O.T.dist_le_of_eventually_filter_lem_8 (finset_lem_35 h hG g i) (submodule_zmod_lem_4 h hG d) ?_
    filter_upwards [eventually_filter_eq_lem_20 h hG g i, submodule_zmod_le_lem d, AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := aux_eq_lem_13614 h hG n
    rw [aux_sym_2604, hV, aux_eq_lem_15214, h_step_2443, aux_sym_9868 hG'.1 (aux_lem_18084 hG'.2) (of_finset_lem_20 h hG g i _)] at e₁
    have e₂ := sum_lem_175 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (aux_sym_9634 (aux_sym_53 g k))
    rw [Finset.sum_congr rfl fun k hk => eq_of_finset_lem_74 h hG hB (aux_ne_zero_lem_581 g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), aux_sym_876] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_lem, submodule_zmod_eq_lem h hG hd hB, aux_sym_2010]
    rw [aux_sym_2010] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_lem, h_step_52272, h_step_46425] at this
  linarith

include hγ
theorem aux_sym_9433 (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    O.T.b.aux_sym_4638 g (O.Z.F γ (zmodDef_53 a)) = O.Z.F γ (zmodDef_53 (g.1 a)) := by
  obtain ⟨c, hc⟩ := aux_lem_28258 g
  obtain ⟨i, hi⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  rw [← hc]
  refine (O.Z.aux_lem_5763 O.Z (aux_lem_31631 O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.aux_eq_lem_14317 h hG g hc (aux_ne_zero_lem_442 hd)
  · rw [aux_eq_lem_9791 hi hc hφ']
    exact O.aux_eq_lem_8077 h hG hi hφ hφ'

theorem le_of_submodule_zmod_lem {i : ℕ} {u : W.M.F} (hu : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i) u)
    (hz : ∀ d, ¬ aux_sym_5910 p i d → ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) u ≤ aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) u)
    {d : auxDef_270 p} (hd : d ≠ 0) : 0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  rw [aux_sym_876]
  refine (O.Z.aux_decl_194 (aux_le_lem_10028 O.T.mass (O.aux_sym_8744 u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.le_of_submodule_zmod_lem_2 h hG (aux_ne_zero_lem_442 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := aux_exists_lem_34 h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.fld_929 φ hφ, aux_sym_876]
    exact (eq_zero_of_finset_lem_24 hI.symm (finset_finsupp_eq_zero_lem h hG hφ).1 on hu).ge.trans (O.aux_le_lem_5381 _ _)

theorem aux_sym_233 {i : ℕ} {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i)) u) {d : auxDef_270 p} (hd : d ≠ 0) :
    0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  refine O.le_of_submodule_zmod_lem h hG hγ (hu.aux_sym_7447 (of_finset_lem_354 _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := aux_eq_lem_7639 (j := j) d
  obtain ⟨g, rfl, hg⟩ := aux_lem_6651 hd
  exact (submodule_zmod_eq_lem_3 h hG (aux_lem_21501 hg hu)).mono fun _ hn => hn.1.ge

theorem le_of_eventually_filter_lem_20 {g : aux_sym_2902 p j} {i : ℕ} {u : W.M.F} (hu : (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 u)
    (hz : ∀ᶠ n in atTop, ∀ AuxStruct50 ≤ aux_sym_7833 p n, aux_sym_6129 (aux_sym_3952 G AuxStruct50 n) u = 0) {d : auxDef_270 p} (hd : d ≠ 0) :
    0 ≤ aux_sym_6129 (O.Z.F γ d) (O.aux_sym_8744 u) := by
  obtain ⟨n, hn, hi⟩ := ((AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)).exists
  refine O.le_of_submodule_zmod_lem h hG hγ (aux_lem_21934 hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, submodule_zmod_le_lem d] with m hm hB
  rw [← aux_eq_lem_12005 h hG, hm _ hB, hm _ bot_le]

theorem aux_eq_zero_lem_2129 (g : aux_sym_2902 p j) (i : ℕ) {d : auxDef_270 p} (hd : d ≠ 0) :
    aux_sym_6440.AuxNs5301 (O.G' (aux_sym_53 g i)) (O.finsetDef_103 g i) (O.Z.F γ d) ∧ aux_sym_6129 (O.finsetDef_103 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨aux_sym_2786, off⟩ := O.aux_lem_9093 h hG g i
  obtain ⟨n, hn, hi⟩ := ((AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ aux_sym_6129 (O.finsetDef_103 g i) (O.Z.F γ d) := by
    refine (O.Z.aux_decl_194 (aux_le_lem_10028 O.T.mass (O.finsetDef_103 g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.aux_le_lem_5863 h hG g i (aux_ne_zero_lem_442 hd)
    · obtain ⟨I, hI, on⟩ := aux_exists_lem_34 h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (of_finset_lem_35 hn hi hI on)
      rw [aux_sym_2786.aux_sym_6701, aux_sym_876, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.fld_929 φ hφ, aux_sym_876]
      exact k.ge
  have h₂ := ((O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g i)).aux_sym_8338 hγ).1 d hd
  have h₃ := aux_sym_2786.aux_le_lem_6218 (O.Z.F γ d)
  rw [aux_sym_2786.aux_sym_6701]
  rw [aux_sym_876] at h₁ h₂
  rw [aux_sym_876 (O.finsetDef_103 g i)]
  constructor <;> linarith
end AuxNs5555

end aux_sym_4249.aux_sym_1256
