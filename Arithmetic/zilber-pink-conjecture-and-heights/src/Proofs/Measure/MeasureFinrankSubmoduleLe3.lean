module

public import Proofs.Measure.MeasureLinearMapPrime3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355 Module

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_le_lem_2622 {d d' : ℕ} (h : d ≤ d') : aux_sym_7833 p d ≤ aux_sym_7833 p d' := aux_sym_7945.aux_le_lem_2622 h

theorem finset_iff_lem_3 {d : ℕ} {v : auxDef_270 p} : v ∈ aux_sym_7833 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem aux_mem_lem_593 {i d : ℕ} (h : i < d) : e p i ∈ aux_sym_7833 p d :=
  finset_iff_lem_3.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem eventually_filter_mem_lem_13 (v : auxDef_270 p) : ∀ᶠ d in atTop, v ∈ aux_sym_7833 p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => finset_iff_lem_3.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance h_step_36539 (d : ℕ) : Module.Finite (ZMod p) (aux_sym_7833 p d) := by
  rw [aux_sym_7833, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem linear_map_eq_of_submodule_zmod_lem {d : ℕ} {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) {φ : AuxNs781 p}
    {v : auxDef_270 p} (aux_sym_6589 : v ∈ AuxStruct50) (hφ : φ v ≠ 0) : AuxStruct50 ⊔ LinearMap.ker φ ⊓ aux_sym_7833 p d = aux_sym_7833 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (AuxStruct50.smul_mem _ aux_sym_6589)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB aux_sym_6589))⟩)
  simp [LinearMap.mem_ker, hφ]

def aux_sym_6029 (AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) : ℝ :=
  (finrank (ZMod p) AuxStruct50 + finrank (ZMod p) h_step_46006 -
    2 * finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p))) * Real.log p

abbrev AuxNs3491 (j d : ℕ) (u : W.M.F) : Prop := aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) u

theorem AuxNs3491.mono {d d' : ℕ} {u : W.M.F} (h : AuxNs3491 j d u) (hd : d ≤ d') : AuxNs3491 j d' u :=
  aux_sym_34.mono h <| aux_sym_7945.aux_lem_31701 fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem AuxNs3491.box {d : ℕ} {u u' : W.M.F} (h : AuxNs3491 j d u) (h' : AuxNs3491 j d u') :
    AuxNs3491 j d (u ⊞₂ u') := fun g hg => by rw [aux_sym_5795, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem aux_lem_32902 (d : ℕ) : Indep (aux_sym_9634 (aux_sym_253 d : aux_sym_7019 p j)) (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) :=
  of_finset_lem_76 (aux_sym_7945.of_zmod_finset_lem_24 aux_sym_5913 Finsupp.support_single_subset)
    (aux_sym_7945.of_finset_lem_354 _)
    (aux_sym_7945.of_finset_lem_106 (s := {d}) (t := Finset.range d) (by simp))

theorem aux_ne_zero_lem_203 (d : ℕ) : zmodDef_53 (aux_sym_253 d : aux_sym_7019 p j) ≠ 0 := by
  rw [aux_sym_7945.finsupp_eq_lem_118]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d₀ d : ℕ}

include h hG

theorem aux_lem_12995 (hB : AuxStruct50 ≤ aux_sym_7833 p d) : AuxNs3491 j d (aux_sym_3952 G AuxStruct50 d) := (aux_le_lem_4179 h hG hB).2.1

private theorem aux_eq_lem_6845 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {u : W.M.F} (hu : AuxNs3491 j d u) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 (d + 1)) u = aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) u ∧
      aux_sym_3952 G AuxStruct50 (d + 1) ⊞₂ u = G.up (j + 1) (aux_sym_9634 (aux_sym_253 d)) ⊞₂ (aux_sym_3952 G AuxStruct50 d ⊞₂ u) := by
  have read := (hG.zmod_lt_lem_8 h j.le_succ).1
  have hN : AuxNs3846 (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d))) := read.aux_sym_3123 _ (aux_sym_7945.aux_lem_5230 1 d)
  have := dist_eq_lem_155 (aux_lem_32902 d) hN (fun q _ => (aux_eq_zero_lem_1076 q).le) (by rwa [aux_sym_4274])
    (read.eqv.aux_sym_35 (aux_sym_7945.aux_lem_5230 1 d)) (fun g _ => aux_sym_9332 g) (aux_lem_12995 h hG hB) hu
  rw [aux_sym_3680, aux_eq_zero_lem_235, zero_add, aux_sym_4274] at this
  rw [aux_eq_lem_6756 h hG hB, aux_sym_7494 (aux_sym_3952 G AuxStruct50 d)]
  exact this.2

theorem aux_eq_lem_7550 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) {u : W.M.F} (hu : AuxNs3491 j d₀ u) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) u = aux_sym_6129 (aux_sym_3952 G AuxStruct50 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(aux_eq_lem_6845 h hG (hB.trans (aux_le_lem_2622 hd)) (AuxNs3491.mono hu hd)).1, ih]

theorem aux_eq_lem_4657 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) {u u' : W.M.F} (hu : AuxNs3491 j d₀ u)
    (hu' : AuxNs3491 j d₀ u') (e : aux_sym_3952 G AuxStruct50 d₀ ⊞₂ u = aux_sym_3952 G h_step_46006 d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    aux_sym_3952 G AuxStruct50 d ⊞₂ u = aux_sym_3952 G h_step_46006 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(aux_eq_lem_6845 h hG (hB.trans (aux_le_lem_2622 hd)) (AuxNs3491.mono hu hd)).2,
      (aux_eq_lem_6845 h hG (hB'.trans (aux_le_lem_2622 hd)) (AuxNs3491.mono hu' hd)).2, ih]

theorem dist_eq_lem_40 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) :
    dist (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d) = √(aux_sym_6029 AuxStruct50 h_step_46006) := by
  have h1 := (finrank_submodule_eq_lem_12 h hG hB hB').1
  have h2 := (finrank_submodule_eq_lem_12 h hG hB hB).1
  have h3 := (finrank_submodule_eq_lem_12 h hG hB' hB').1
  rw [aux_sym_4249.aux_sym_10020.aux_sym_2604, inf_idem] at h2 h3
  rw [aux_sym_6129] at h1
  have e : dist (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d) ^ 2 = aux_sym_6029 AuxStruct50 h_step_46006 := by
    rw [aux_sym_6029]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem aux_le_lem_8680 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) : 0 ≤ aux_sym_6029 AuxStruct50 h_step_46006 := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : AuxStruct50 ⊓ h_step_46006 ≤ AuxStruct50))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : AuxStruct50 ⊓ h_step_46006 ≤ h_step_46006))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem aux_eq_lem_2213 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀) = d₀ * (j * aux_sym_197 η) := by
  rw [← aux_eq_lem_12005 h hG, aux_eq_lem_7550 h hG bot_le (aux_lem_12995 h hG hB) hd, (finrank_submodule_eq_lem_12 h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem aux_lem_17889 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀ ⊞₂ aux_sym_3952 G h_step_46006 d₀) =
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d₀) := by
  rw [← aux_eq_lem_12005 h hG, aux_eq_lem_7550 h hG bot_le (AuxNs3491.box (aux_lem_12995 h hG hB) (aux_lem_12995 h hG hB')) hd,
    aux_eq_lem_7550 h hG bot_le (aux_lem_12995 h hG hB) hd, aux_eq_lem_7550 h hG bot_le (aux_lem_12995 h hG hB') hd, aux_eq_lem_12005 h hG]
  exact aux_eq_lem_3406 h hG hB hB'

theorem aux_eq_lem_3056 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥)
    (hd : d₀ ≤ d) : aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀ = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_1152 G d ∧
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀) =
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d₀) := by
  have one : aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀ = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_1152 G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(finrank_submodule_eq_lem_12 h hG hB hB').2, aux_sym_2866, aux_eq_lem_12005 h hG]
    | succ d hd ih =>
      rw [← aux_eq_lem_12005 h hG] at ih ⊢
      rw [(aux_eq_lem_6845 h hG (hB.trans (aux_le_lem_2622 hd)) (AuxNs3491.mono (aux_lem_12995 h hG hB') hd)).2, ih,
        aux_sym_7494 (aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀) (aux_sym_3952 G ⊥ (d + 1)),
        (aux_eq_lem_6845 h hG bot_le (AuxNs3491.mono (aux_lem_12995 h hG (sup_le hB hB')) hd)).2,
        aux_sym_7494 (aux_sym_3952 G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := fun x y => by
    rw [aux_sym_6129, dist_eq_lem_127, aux_eq_lem_15214]; ring
  rw [one, aux_sym_7494, bs, ← aux_sym_4249.aux_sym_10020.aux_sym_2604, ← aux_eq_lem_12005 h hG,
    (finrank_submodule_eq_lem_12 h hG bot_le bot_le).1, (finrank_submodule_eq_lem_12 h hG bot_le (hB.trans (aux_le_lem_2622 hd))).1, aux_eq_lem_12005 h hG,
    aux_eq_lem_2213 h hG (sup_le hB hB') hd, aux_eq_lem_2213 h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem aux_lem_16900 (d : ℕ) : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d := aux_sym_7945.aux_lem_851 d

theorem aux_eq_zero_lem_536 (d₀ : ℕ) : finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀ ⊞₂ aux_sym_4576 G d₀ = 0 :=
  (aux_sym_7494 _ _).trans (finset_ne_zero_lem_13 h hG (aux_sym_7945.aux_lem_851 d₀)).1

theorem aux_lem_2321 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6440.AuxNs5301 (aux_sym_4576 G d₀) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (aux_sym_3952 G AuxStruct50 d) :=
  (finset_ne_zero_lem_13 h hG (aux_sym_7945.aux_lem_851 d₀)).2.2.2.1 AuxStruct50 d hB hd

theorem aux_lem_29025 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_10020.aux_sym_5591 (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (aux_sym_4576 G d₀) (aux_sym_3952 G AuxStruct50 d) :=
  ((finset_ne_zero_lem_13 h hG (aux_sym_7945.aux_lem_851 d₀)).1.aux_iff_lem_232.1 (aux_lem_2321 h hG hB hd)).symm

theorem aux_lem_4908 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) =
      aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀) + aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) :=
  (finset_ne_zero_lem_13 h hG (aux_sym_7945.aux_lem_851 d₀)).1.symm.aux_lem_27896 (aux_lem_2321 h hG hB' le_rfl).symm
    (aux_lem_2321 h hG hB hd).symm

theorem aux_eq_zero_lem_522 (hB : AuxStruct50 ≤ h_step_46006) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) + aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d₀) = 0 :=
    aux_lem_29025 h hG hB₀ hd
  rw [aux_lem_4908 h hG hB₀ hB' hd, aux_eq_lem_7550 h hG hB₀ (aux_lem_12995 h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, aux_sym_4576, aux_eq_lem_7550 h hG hB₀ (aux_lem_12995 h hG le_rfl) hd,
    (finrank_submodule_eq_lem_12 h hG hB₀ hB').1, (finrank_submodule_eq_lem_12 h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
