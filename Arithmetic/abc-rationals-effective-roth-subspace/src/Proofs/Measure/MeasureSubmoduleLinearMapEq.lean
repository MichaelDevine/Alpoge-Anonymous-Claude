module

public import Proofs.Measure.MeasurePrimeFilter3
public import Proofs.Measure.MeasureTendstoNhds7
import Proofs.Submodule.SubmoduleLinearMapZmod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

theorem aux_eq_lem_2109 [Fact p.Prime] (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_192 (aux_sym_6009 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : aux_sym_2902 p m) a, (aux_sym_6009 a u).1 v = v := fun v aux_sym_6589 => by
    rw [aux_eq_lem_14912, aux_iff_lem_1533.1 aux_sym_6589, zero_smul, add_zero]
  refine le_antisymm ?_ fun v aux_sym_6589 => ⟨v, aux_sym_6589, fix v aux_sym_6589⟩
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  exact (fix v aux_sym_6589).symm ▸ aux_sym_6589

theorem aux_eq_lem_12358 (a : ℕ) (u : aux_sym_7019 p m) : (aux_sym_6009 a u).1 (aux_sym_253 a) = aux_sym_253 a + u.erase a := by
  rw [aux_eq_lem_14912, Finsupp.single_eq_same, one_smul]

theorem aux_eq_lem_16613 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_6009 a (u.erase a) = aux_sym_6009 a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [aux_eq_lem_14912, aux_eq_lem_14912, Finsupp.erase_idem]

structure AuxNs3818 (π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m) : Prop where
  idem : ∀ v, π (π v) = π v
  aux_sym_3399 : ∀ᶠ l in atTop, π (aux_sym_253 l) = aux_sym_253 l
  centre : π (aux_sym_253 0) = aux_sym_253 0
  coord : ∀ v, π v 0 = v 0

namespace AuxNs3818
variable {π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h : AuxNs3818 π)
include h

theorem linear_map_mem_lem (v : aux_sym_7019 p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem aux_lem_330 : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ aux_sym_6589 ⟨w, rfl⟩
    rw [← h.idem w]; exact aux_sym_6589
  · exact Submodule.mem_sup.2 ⟨_, h.linear_map_mem_lem v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem linear_map_lem_13 : AuxNs3202 (LinearMap.range π) := h.aux_sym_3399.mono fun _ hl => ⟨_, hl⟩

theorem linear_map_lem : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.aux_sym_3399
  refine Submodule.fg_def.2 ⟨(fun l => aux_sym_253 l - π (aux_sym_253 l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v aux_sym_6589 => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.linear_map_mem_lem _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => aux_sym_253 l - π (aux_sym_253 l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w aux_sym_6589 hw => rw [map_add, add_sub_add_comm]; exact add_mem aux_sym_6589 hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 aux_sym_6589] using key v

theorem eq_zero_of_linear_map_lem_14 {v : aux_sym_7019 p m} (aux_sym_6589 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 aux_sym_6589, Finsupp.zero_apply]

theorem aux_eq_lem_15325 (v : aux_sym_7019 p m) : π (aux_sym_253 0 + v.erase 0) = aux_sym_253 0 + (π v).erase 0 := by
  have e : ∀ w : aux_sym_7019 p m, w.erase 0 = w - w 0 • aux_sym_253 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem linear_map_eq_lem_9 (x : aux_sym_7019 p m) : aux_sym_251 x ⊔ LinearMap.ker π = aux_sym_251 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.linear_map_mem_lem x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.linear_map_mem_lem x), by abel⟩

theorem aux_lem_1302 {x : aux_sym_7019 p m} (hx : x 0 = 1) : Disjoint (aux_sym_251 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v aux_sym_6589 hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 aux_sym_6589
  have hc : c = 0 := by simpa [hx] using h.eq_zero_of_linear_map_lem_14 hv'
  rw [hc, zero_smul]
end AuxNs3818

theorem linear_map_zmod_ne_zero_lem {β : Type} (𝔴 : List (aux_sym_7019 p m × β)) :
    ∃ π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m, AuxNs3818 π ∧ ∃ z : List ((aux_sym_7019 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (aux_sym_253 q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra aux_sym_8036
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 aux_sym_8036⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → aux_sym_7019 p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else aux_sym_253 n
  let π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := Finsupp.linearCombination _ f
  have h_step_16710 : ∀ n, π (aux_sym_253 n) = f n := fun n => by simp [π]
  have low : ∀ v : aux_sym_7019 p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v aux_sym_6589 => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (aux_sym_6589 n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (aux_sym_253 n)) = π (aux_sym_253 n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [h_step_16710]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (aux_sym_253 n) = aux_sym_253 n := by rw [h_step_16710]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [h_step_16710]; exact dite_eq_right (by omega)
  · rw [h_step_16710]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (aux_sym_253 n) 0 = aux_sym_253 n 0
    rw [h_step_16710]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [h_step_16710, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem list_eq_lem_28 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨h_step_48239, hz', e''⟩ := ih' z' e'
    exact ⟨h_step_48239, hz.trans hz', e''⟩

namespace AuxNs5727
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : AuxNs5727 M} {u u₀ v v₀ : (aux_sym_340 M)ˣ}
def AuxNs4993 (n : AuxNs5727 M) (u u₀ : (aux_sym_340 M)ˣ) : Prop := n.AuxNs349 u.1 u₀.1 ∧ n.AuxNs349 u⁻¹.1 u₀⁻¹.1
theorem AuxNs4993.aux_sym_62 : n.AuxNs4993 1 1 := ⟨AuxNs349.aux_sym_62, AuxNs349.aux_sym_62⟩
theorem AuxNs4993.aux_decl_130 (h : n.AuxNs4993 u u₀) : n.AuxNs4993 u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem AuxNs4993.mul (h : n.AuxNs4993 u u₀) (h' : n.AuxNs4993 v v₀) : n.AuxNs4993 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end AuxNs5727

namespace AuxNs2134
variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_eq_lem_16536 (v : aux_sym_7019 p m) : X.auxDef_9838 (aux_sym_6009 0 v) (X.aux_sym_1545 0) = X.aux_sym_326 v := by
  rw [← X.aux_eq_lem_9714, X.aux_eq_lem_7777 (aux_eq_lem_2109 0 v) (aux_eq_lem_12358 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem aux_eq_lem_14715 (v : aux_sym_7019 p m) : X.a (aux_sym_6009 0 v) • X.ζ (aux_sym_251 (aux_sym_253 0)) = (X.aux_sym_326 v).up := by
  rw [X.aux_eq_lem_3935 _ (.inl (Submodule.fg_span_singleton _)), aux_eq_lem_332, Set.image_singleton, aux_eq_lem_12358]; rfl

theorem aux_eq_lem_2354 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) : X.aux_sym_9676 a (u.erase a) D t = X.aux_sym_9676 a u D t := by
  rw [aux_sym_9676, aux_sym_9676, aux_eq_lem_16613]

theorem eq_of_list_lem_26 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : X.aux_sym_9569 D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.aux_sym_9569 D 𝔴 := by
  simp only [aux_sym_9569, aux_sym_10449, List.map_map, Function.comp_def, aux_eq_lem_2354]

variable {π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h : AuxNs3818 π)
def auxDef_9634 : AuxNs5727 Ω := X.aux_sym_9828 h.linear_map_lem h.linear_map_lem_13 h.aux_lem_330

theorem aux_lem_29646 (v : aux_sym_7019 p m) : (X.auxDef_9634 h).AuxNs5841 (X.aux_sym_326 v).up (X.aux_sym_326 (π v)).up := by
  have one : ∀ w : aux_sym_7019 p m, (aux_sym_253 0 + w.erase 0 : aux_sym_7019 p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : aux_sym_7019 p m, AuxNs3625 (aux_sym_251 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.auxDef_9634 h).AuxNs5841 (X.ζ (aux_sym_251 _)) (X.ζ (aux_sym_251 _))
  refine .aux_lem_20706 (X.aux_lem_21656 _ _ _ (fg _) ?_) ((X.aux_eq_lem_16225 (one _)).trans (X.aux_eq_lem_16225 (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.aux_eq_lem_15325 v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.aux_eq_lem_8038 (fg _) (.inl h.linear_map_lem) (h.aux_lem_1302 (one _)),
      ← X.aux_eq_lem_8038 (fg _) (.inl h.linear_map_lem) (h.aux_lem_1302 (one _)), h.linear_map_eq_lem_9, h.aux_eq_lem_15325]

theorem aux_lem_31860 (v : aux_sym_7019 p m) : (X.auxDef_9634 h).AuxNs5841 (X.aux_sym_326 v).aux_sym_9054 (X.aux_sym_326 (π v)).aux_sym_9054 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => aux_iff_lem_1533.2 (h.eq_zero_of_linear_map_lem_14 hw)
  refine .aux_lem_19617 (x := X.ζ (hyp 1 0)) (X.aux_lem_21656 _ _ _ (.inr (aux_lem_33376 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.aux_lem_330.sup_eq_top, top_inf_eq]

theorem aux_lem_1207 (v : aux_sym_7019 p m) (f : ℝ → aux_sym_7932 p) : (X.auxDef_9634 h).AuxNs349 ((X.aux_sym_326 v).aux_sym_262 f) ((X.aux_sym_326 (π v)).aux_sym_262 f) := by
  have aux_sym_10934 : (X.aux_sym_326 v).AuxNs5301 (X.ζ (LinearMap.ker π)) :=
    X.aux_lem_5386 v (.inl h.linear_map_lem) fun _ hw => aux_iff_lem_1533.2 (h.eq_zero_of_linear_map_lem_14 hw)
  exact AuxNs5727.AuxNs349.aux_sym_262 (m := X.auxDef_9634 h) aux_sym_10934 (X.aux_lem_29646 h v) (X.aux_lem_31860 h v) f

theorem aux_lem_16834 (v : aux_sym_7019 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    (X.auxDef_9634 h).AuxNs4993 ((X.aux_sym_326 v).tor p D t) ((X.aux_sym_326 (π v)).tor p D t) :=
  ⟨X.aux_lem_1207 h v _, by rw [← map_inv, ← map_inv]; exact X.aux_lem_1207 h v _⟩
end AuxNs2134

end aux_sym_4249.AuxNs4096
