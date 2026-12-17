module

public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Measure.MeasureTendstoNhds14
import Proofs.Submodule.SubmoduleZmodPrime5
import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

theorem aux_eq_lem_2109 [Fact p.Prime] (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_192 (aux_sym_6009 a u) (hyp 1 a) = hyp 1 a :=
  aux_eq_lem_7756 fun v => by simp [aux_iff_lem_1533, aux_eq_lem_14912]

theorem aux_eq_lem_16613 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_6009 a (u.erase a) = aux_sym_6009 a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [aux_eq_lem_14912])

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

theorem aux_lem_330 : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem linear_map_lem_13 : AuxNs3202 (LinearMap.range π) := h.aux_sym_3399.mono fun _ hl => ⟨_, hl⟩

theorem linear_map_lem : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.aux_sym_3399
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (aux_sym_253 l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show aux_sym_253 l - π (aux_sym_253 l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem eq_zero_of_linear_map_lem_14 {v : aux_sym_7019 p m} (aux_sym_6589 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 aux_sym_6589, Finsupp.zero_apply]

private theorem linear_map_le_lem : LinearMap.ker π ≤ hyp 1 0 := fun _ aux_sym_6589 => aux_iff_lem_1533.2 (h.eq_zero_of_linear_map_lem_14 aux_sym_6589)

theorem aux_eq_lem_15325 (v : aux_sym_7019 p m) : π (aux_sym_253 0 + v.erase 0) = aux_sym_253 0 + (π v).erase 0 := by
  have e (w : aux_sym_7019 p m) : w.erase 0 = w - w 0 • aux_sym_253 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem linear_map_eq_lem_9 (x : aux_sym_7019 p m) : aux_sym_251 x ⊔ LinearMap.ker π = aux_sym_251 (π x) ⊔ LinearMap.ker π := by
  have k := h.linear_map_mem_lem x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem aux_lem_1302 {x : aux_sym_7019 p m} (hx : x 0 = 1) : Disjoint (aux_sym_251 x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.eq_zero_of_linear_map_lem_14 hk
  simp_all
end AuxNs3818

theorem linear_map_zmod_ne_zero_lem {β : Type} (𝔴 : List (aux_sym_7019 p m × β)) :
    ∃ π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m, AuxNs3818 π ∧ ∃ z : List ((aux_sym_7019 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (aux_sym_253 q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → aux_sym_7019 p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else aux_sym_253 k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have h_step_16710 (k : ℕ) : π (aux_sym_253 k) = f k := by simp [π]
  have fix (v : aux_sym_7019 p m) (aux_sym_6589 : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (aux_sym_6589 j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (aux_sym_253 k)) = π (aux_sym_253 k) := by
    rw [h_step_16710]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = aux_sym_253 k from dite_eq_right c, h_step_16710, show f k = aux_sym_253 k from dite_eq_right c]
  have coord (k : ℕ) : π (aux_sym_253 k) 0 = aux_sym_253 k 0 := by
    rw [h_step_16710]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = aux_sym_253 k from dite_eq_right c]
  have aux_sym_6623 : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun aux_sym_6623,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (h_step_16710 l).trans (dite_eq_right (by omega))⟩,
    (h_step_16710 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (h_step_16710 _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem list_eq_lem_28 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace AuxNs5727
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : AuxNs5727 M} {u u₀ v v₀ : (aux_sym_340 M)ˣ}
def AuxNs4993 (n : AuxNs5727 M) (u u₀ : (aux_sym_340 M)ˣ) : Prop := n.AuxNs349 u.1 u₀.1 ∧ n.AuxNs349 u⁻¹.1 u₀⁻¹.1
theorem AuxNs4993.aux_sym_62 : n.AuxNs4993 1 1 := ⟨.aux_sym_62, .aux_sym_62⟩
theorem AuxNs4993.aux_decl_130 (h : n.AuxNs4993 u u₀) : n.AuxNs4993 u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem AuxNs4993.mul (h : n.AuxNs4993 u u₀) (h' : n.AuxNs4993 v v₀) : n.AuxNs4993 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end AuxNs5727

namespace AuxNs2134
variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_eq_lem_16536 (v : aux_sym_7019 p m) : X.auxDef_9838 (aux_sym_6009 0 v) (X.aux_sym_1545 0) = X.aux_sym_326 v := by
  rw [← aux_eq_lem_9714, X.aux_eq_lem_7777 (aux_eq_lem_2109 0 v) (aux_eq_lem_10008 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem aux_eq_lem_14715 (v : aux_sym_7019 p m) : X.a (aux_sym_6009 0 v) • X.ζ (aux_sym_251 (aux_sym_253 0)) = (X.aux_sym_326 v).up := by
  rw [X.aux_eq_lem_3935 _ (.inl (Submodule.fg_span_singleton _)), aux_eq_lem_11027, aux_eq_lem_10008]
  rfl

theorem eq_of_list_lem_26 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.aux_sym_9569 D 𝔴 := by
  simp [aux_sym_9569, aux_sym_10449, aux_sym_9676, aux_eq_lem_16613, Function.comp_def]

variable {π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h : AuxNs3818 π)
def auxDef_9634 : AuxNs5727 Ω := X.aux_sym_9828 h.linear_map_lem h.linear_map_lem_13 h.aux_lem_330

theorem aux_lem_29646 (v : aux_sym_7019 p m) : (X.auxDef_9634 h).AuxNs5841 (X.aux_sym_326 v).up (X.aux_sym_326 (π v)).up := by
  have one (w : aux_sym_7019 p m) : (aux_sym_253 0 + w.erase 0 : aux_sym_7019 p m) 0 = 1 := by simp
  have ad (w : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 w) := .inl (Submodule.fg_span_singleton w)
  have e := h.aux_eq_lem_15325 v
  refine .aux_lem_20706 (X.aux_lem_21656 _ _ _ (ad _) ?_)
    ((X.aux_eq_lem_16225 (one v)).trans (X.aux_eq_lem_16225 (one _)).symm) ?_
  · have hN : aux_sym_251 (aux_sym_253 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (aux_sym_251 _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (aux_sym_251 _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.aux_eq_lem_8038 (ad _) (.inl h.linear_map_lem) (h.aux_lem_1302 (one v)),
      ← X.aux_eq_lem_8038 (ad _) (.inl h.linear_map_lem) (h.aux_lem_1302 (one _)), h.linear_map_eq_lem_9, e]

theorem aux_lem_31860 (v : aux_sym_7019 p m) : (X.auxDef_9634 h).AuxNs5841 (X.aux_sym_326 v).aux_sym_9054 (X.aux_sym_326 (π v)).aux_sym_9054 := by
  refine .aux_lem_19617 (X.aux_lem_21656 _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.linear_map_le_lem, inf_comm, ← sup_inf_assoc_of_le _ h.linear_map_le_lem,
    h.aux_lem_330.sup_eq_top, top_inf_eq]

theorem aux_lem_1207 (v : aux_sym_7019 p m) (f : ℝ → aux_sym_7932 p) : (X.auxDef_9634 h).AuxNs349 ((X.aux_sym_326 v).aux_sym_262 f) ((X.aux_sym_326 (π v)).aux_sym_262 f) :=
by
  have k : (X.aux_sym_326 v).AuxNs5301 (X.auxDef_9634 h).up := X.aux_lem_5386 v (.inl h.linear_map_lem) h.linear_map_le_lem
  exact AuxNs5727.AuxNs349.aux_sym_262 k (X.aux_lem_29646 h v) (X.aux_lem_31860 h v) f

theorem aux_lem_16834 (v : aux_sym_7019 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    (X.auxDef_9634 h).AuxNs4993 ((X.aux_sym_326 v).tor p D t) ((X.aux_sym_326 (π v)).tor p D t) := by
  rw [AuxNs5727.AuxNs4993, ← map_inv, ← map_inv, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575]
  exact ⟨X.aux_lem_1207 h v _, X.aux_lem_1207 h v _⟩
end AuxNs2134

end aux_sym_4249.AuxNs4096
