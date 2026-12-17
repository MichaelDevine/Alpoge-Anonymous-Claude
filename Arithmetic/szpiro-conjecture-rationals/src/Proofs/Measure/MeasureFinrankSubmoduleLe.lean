module

public import Proofs.Measure.MeasureLinearMapPrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5986
open aux_sym_10020 AuxNs355 Module
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_le_lem_2622 {d d' : ℕ} (h : d ≤ d') : aux_sym_7833 p d ≤ aux_sym_7833 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem finset_iff_lem_3 {d : ℕ} {v : auxDef_270 p} : v ∈ aux_sym_7833 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem aux_mem_lem_593 {i d : ℕ} (h : i < d) : e p i ∈ aux_sym_7833 p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem eventually_filter_mem_lem_13 (v : auxDef_270 p) : ∀ᶠ d in atTop, v ∈ aux_sym_7833 p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => finset_iff_lem_3.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance h_step_36539 (d : ℕ) : Module.Finite (ZMod p) (aux_sym_7833 p d) := by
  rw [aux_sym_7833, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem linear_map_eq_of_submodule_zmod_lem {d : ℕ} {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) {φ : AuxNs781 p} {v : auxDef_270 p}
    (aux_sym_6589 : v ∈ AuxStruct50) (hφ : φ v ≠ 0) : AuxStruct50 ⊔ LinearMap.ker φ ⊓ aux_sym_7833 p d = aux_sym_7833 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ AuxStruct50 := AuxStruct50.smul_mem _ aux_sym_6589
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def aux_sym_6029 (AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) : ℝ :=
  (finrank (ZMod p) AuxStruct50 + finrank (ZMod p) h_step_46006 - 2 * finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p))) *
    Real.log p

abbrev AuxNs3491 (j d : ℕ) (u : W.M.F) : Prop := aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) u
theorem AuxNs3491.mono {d d' : ℕ} {u : W.M.F} (h : AuxNs3491 j d u) (hd : d ≤ d') : AuxNs3491 j d' u :=
  aux_sym_34.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem AuxNs3491.box {d : ℕ} {u u' : W.M.F} (h : AuxNs3491 j d u) (h' : AuxNs3491 j d u') : AuxNs3491 j d (u ⊞₂ u') :=
  (aux_lem_5172 _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem aux_lem_32902 (d : ℕ) : Indep (aux_sym_9634 (aux_sym_253 d : aux_sym_7019 p j)) (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  refine of_finset_lem_76 (I := {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 d)}) (I' := finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [aux_sym_9634, aux_sym_253, finsupp_eq_lem_8, aux_sym_271]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (aux_sym_5913.injective (congrArg Prod.snd e))
theorem aux_ne_zero_lem_203 (d : ℕ) : zmodDef_53 (aux_sym_253 d : aux_sym_7019 p j) ≠ 0 := fun e =>
  (aux_sym_8872 (p := p) (n := j) 1).1 isUnit_one (by simpa [zmodDef_53] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d₀ d : ℕ}
include h hG
theorem aux_lem_12995 (hB : AuxStruct50 ≤ aux_sym_7833 p d) : AuxNs3491 j d (aux_sym_3952 G AuxStruct50 d) := (aux_le_lem_4179 h hG hB).2.1
private theorem aux_lem_896 (d : ℕ) : AuxNs3846 (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d))) ∧ aux_sym_34 (aux_sym_9634 (aux_sym_253 d : aux_sym_7019 p j)) (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d))) :=
  have aux_sym_2841 := (hG.zmod_lt_lem_8 h j.le_succ).1
  ⟨aux_sym_2841.aux_sym_3123 _ (aux_lem_17204 (aux_ne_zero_lem_203 d)), aux_sym_2841.eqv.aux_sym_35 (aux_lem_17204 (aux_ne_zero_lem_203 d))⟩

theorem aux_eq_lem_7550 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) {u : W.M.F} (hu : AuxNs3491 j d₀ u) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) u = aux_sym_6129 (aux_sym_3952 G AuxStruct50 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (aux_le_lem_2622 hd)
    have hN := aux_lem_896 h hG d
    have := (dist_eq_lem_155 (aux_lem_32902 d) hN.1 (x' := 0) (fun q _ => (aux_eq_zero_lem_1076 q).le) (by simpa using hN.1) hN.2
      (aux_lem_5172 _).1.zero (aux_lem_12995 h hG hB') (hu.mono hd)).2.1
    rw [aux_eq_lem_6756 h hG hB', aux_sym_7494, ← ih]
    simpa using this

theorem aux_eq_lem_4657 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) {u u' : W.M.F} (hu : AuxNs3491 j d₀ u) (hu' : AuxNs3491 j d₀ u')
    (e : aux_sym_3952 G AuxStruct50 d₀ ⊞₂ u = aux_sym_3952 G h_step_46006 d₀ ⊞₂ u') (hd : d₀ ≤ d) : aux_sym_3952 G AuxStruct50 d ⊞₂ u = aux_sym_3952 G h_step_46006 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := aux_lem_896 h hG d
    have step : ∀ {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} {u : W.M.F}, AuxStruct50 ≤ aux_sym_7833 p d₀ → AuxNs3491 j d₀ u →
        aux_sym_3952 G AuxStruct50 (d + 1) ⊞₂ u = G.up (j + 1) (aux_sym_9634 (aux_sym_253 d)) ⊞₂ (aux_sym_3952 G AuxStruct50 d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (aux_le_lem_2622 hd)
      rw [aux_eq_lem_6756 h hG hB, (dist_eq_lem_62 (aux_lem_32902 d) hN.1 hN.2 (aux_lem_12995 h hG hB) (hu.mono hd)).2,
        aux_sym_7494 (aux_sym_3952 G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem dist_eq_lem_40 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) : dist (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d) = √(aux_sym_6029 AuxStruct50 h_step_46006) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := aux_sym_3952 G AuxStruct50 d)), dist_lem, ← aux_sym_2604, ← aux_sym_2604, (finrank_submodule_eq_lem_12 h hG hB hB).1,
    (finrank_submodule_eq_lem_12 h hG hB' hB').1, (finrank_submodule_eq_lem_12 h hG hB hB').1, inf_idem, inf_idem, aux_sym_6029]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem aux_le_lem_8680 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) : 0 ≤ aux_sym_6029 AuxStruct50 h_step_46006 := by
  have : Module.Finite (ZMod p) AuxStruct50 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_step_46006 := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) : ℝ) ≤ finrank (ZMod p) AuxStruct50 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) : ℝ) ≤ finrank (ZMod p) h_step_46006 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem aux_eq_lem_2213 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) : aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀) = d₀ * (j * aux_sym_197 η) := by
  rw [← aux_eq_lem_12005 h hG, aux_eq_lem_7550 h hG bot_le (aux_lem_12995 h hG hB) hd, (finrank_submodule_eq_lem_12 h hG bot_le hB).1]
  simp
theorem aux_lem_17889 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀ ⊞₂ aux_sym_3952 G h_step_46006 d₀) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d₀) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d₀) := by
  rw [aux_eq_lem_2213 h hG hB hd, aux_eq_lem_2213 h hG hB' hd, ← aux_eq_lem_12005 h hG,
    aux_eq_lem_7550 h hG bot_le ((aux_lem_12995 h hG hB).box (aux_lem_12995 h hG hB')) hd, aux_eq_lem_12005 h hG, aux_eq_lem_3406 h hG hB hB',
    aux_eq_lem_2213 h hG hB le_rfl, aux_eq_lem_2213 h hG hB' le_rfl]
theorem aux_eq_lem_3056 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (aux_sym_2866 : AuxStruct50 ⊓ h_step_46006 = ⊥) (hd : d₀ ≤ d) :
    aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀ = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ ⊞₂ aux_sym_1152 G d ∧
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d₀) := by
  have hS := sup_le hB hB'
  have e : aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d₀ = aux_sym_1152 G d ⊞₂ aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d₀ := by
    rw [← aux_eq_lem_12005 h hG]
    exact aux_eq_lem_4657 h hG hB bot_le (aux_lem_12995 h hG hB') (aux_lem_12995 h hG hS)
      (by rw [(finrank_submodule_eq_lem_12 h hG hB hB').2, aux_sym_2866, aux_sym_7494]) hd
  have self : ∀ x w : W.M.F, aux_sym_6129 x (x ⊞₂ w) = aux_sym_6129 x x + aux_sym_6129 x w := fun x w => by
    rw [aux_sym_6129, dist_eq_lem_127, aux_eq_lem_15214, aux_sym_2604]; ring
  refine ⟨e.trans (aux_sym_7494 _ _), ?_⟩
  rw [e, self, aux_eq_lem_2213 h hG hS hd, aux_eq_lem_2213 h hG hB' hd, aux_eq_lem_2213 h hG (hB.trans (aux_le_lem_2622 hd)) le_rfl]
  nth_rw 2 [← aux_eq_lem_12005 h hG]
  rw [aux_eq_lem_2213 h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem aux_lem_16900 (d : ℕ) : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem aux_eq_zero_lem_536 (d₀ : ℕ) : finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀ ⊞₂ aux_sym_4576 G d₀ = 0 :=
  (aux_sym_7494 _ _).trans (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1
theorem aux_lem_2321 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6440.AuxNs5301 (aux_sym_4576 G d₀) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (aux_sym_3952 G AuxStruct50 d) := (finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).2.2.2.1 AuxStruct50 d hB hd
theorem aux_lem_29025 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) : aux_sym_10020.aux_sym_5591 (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) (aux_sym_4576 G d₀) (aux_sym_3952 G AuxStruct50 d) :=
  aux_sym_10020.aux_sym_5591.symm (((finset_ne_zero_lem_13 h hG (aux_lem_16900 d₀)).1.aux_sym_6701 _).1 (aux_lem_2321 h hG hB hd))
theorem aux_lem_4908 (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) =
      aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀) + aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) :=
  aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_536 h hG d₀) (aux_lem_29025 h hG hB' le_rfl) (aux_lem_29025 h hG hB hd)
theorem aux_eq_zero_lem_522 (hB : AuxStruct50 ≤ h_step_46006) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (hd : d₀ ≤ d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d₀ ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := aux_lem_29025 h hG hA hd
  rw [aux_sym_4576, aux_eq_lem_7550 h hG hA (aux_lem_12995 h hG le_rfl) hd, (finrank_submodule_eq_lem_12 h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [aux_lem_4908 h hG hA hB' hd, aux_eq_lem_7550 h hG hA (aux_lem_12995 h hG hB') hd, (finrank_submodule_eq_lem_12 h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end aux_sym_4249.aux_sym_1256.AuxNs5986
