module

public import Proofs.Measure.MeasureSubgroupTendstoDefs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
@[simp] theorem aux_eq_lem_1467 (a : σ) (u : σ → X) : aux_sym_4518 {a} u = u a := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem aux_sym_670 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, aux_sym_7451, ih, List.map_cons, List.foldr_cons]
theorem aux_eq_zero_lem_1626 (h : ∀ i ∈ s, u i = 0) : aux_sym_4518 s u = 0 := by
  rw [aux_eq_lem_11186 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, aux_sym_10020.eq_zero_of_nnreal_lem], ← aux_sym_670,
    aux_sym_10020.nnreal_eq_zero_lem_2]

end aux_sym_4249.aux_sym_1256

namespace aux_sym_4249.aux_sym_10020.AuxNs938
open aux_sym_1256
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : AuxNs938 𝒦)
include h

theorem aux_lem_24856 : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem aux_mem_lem_868 (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := h.aux_lem_24856.aux_sym_4518 hu
theorem aux_decl_843 {h_step_50515 : Set X} (h' : AuxNs5943 h_step_50515) (sub : h_step_50515 ⊆ 𝒦) : AuxNs938 h_step_50515 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, aux_sym_6129 z x = aux_sym_6129 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, ← e y hy, e x hx, aux_sym_876 y x]
  ring
theorem sum_lem_175 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.aux_mem_lem_868 hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem aux_sym_8544 (hu : ∀ i ∈ s, u i ∈ 𝒦) (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) :
    aux_sym_4518 s (fun i => u i ⊞₂ v i) = aux_sym_4518 s u ⊞₂ aux_sym_4518 s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi)
  refine h.ext (h.aux_mem_lem_868 huv) (h.box _ (h.aux_mem_lem_868 hu) _ (h.aux_mem_lem_868 aux_sym_6589)) fun z hz => ?_
  rw [h.add _ (h.aux_mem_lem_868 hu) _ (h.aux_mem_lem_868 aux_sym_6589) z hz, h.sum_lem_175 hz huv, h.sum_lem_175 hz hu, h.sum_lem_175 hz aux_sym_6589,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (aux_sym_6589 i hi) z hz
theorem aux_eq_lem_3505 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : aux_sym_4518 s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.aux_mem_lem_868 mem) hu fun z hz => ?_
  rw [h.sum_lem_175 hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, aux_eq_zero_lem_235]]
theorem finset_eq_lem_2 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    aux_sym_4518 Finset.univ w = aux_sym_4518 Finset.univ fun a => aux_sym_4518 Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (aux_sym_4518 Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.aux_mem_lem_868 fun b _ => hw _
  refine h.ext (h.aux_mem_lem_868 fun q _ => hw q) (h.aux_mem_lem_868 fun a _ => inner a) fun z hz => ?_
  rw [h.sum_lem_175 hz fun q _ => hw q, h.sum_lem_175 hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_lem_175 hz fun b _ => hw _).symm
theorem finset_eq_lem_163 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    aux_sym_4518 (Finset.range n) w = aux_sym_4518 Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.aux_mem_lem_868 hr) (h.aux_mem_lem_868 fun i _ => hw i i.2) fun z hz => ?_
  rw [h.sum_lem_175 hz hr, h.sum_lem_175 hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem finset_eq_lem_158 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ (u ∘ i) := by
  refine h.ext (h.aux_mem_lem_868 fun a _ => hu a) (h.aux_mem_lem_868 fun b _ => hu _) fun z hz => ?_
  rw [h.sum_lem_175 hz fun a _ => hu a, h.sum_lem_175 (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, aux_eq_zero_lem_235]) fun _ => rfl).symm
theorem aux_eq_lem_10110 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have aux_sym_7917 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ aux_sym_7917) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ aux_sym_7917 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem finset_eq_lem_94 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 Finset.univ u = (u a ⊞₂ u b) ⊞₂ aux_sym_4518 ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.aux_lem_58 (hu a) (hu b) (h.aux_mem_lem_868 fun i _ => hu i),
    ← eq_of_finset_lem_289 h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← eq_of_finset_lem_289 h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end aux_sym_4249.aux_sym_10020.AuxNs938
