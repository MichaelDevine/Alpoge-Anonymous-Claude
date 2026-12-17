module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

structure AuxNs3635 {L : Type*} [aux_sym_7861 L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, AuxStruct315.aux_decl_247 a b < ε) → a ∈ 𝒟

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_6837 (x y : aux_sym_6440 L) (a b : ℝ) :
    (aux_decl_825 x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := aux_decl_825 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, aux_eq_lem_4120, aux_eq_lem_1601] at h
  rw [rel, h, add_sub_cancel_right]

theorem aux_le_lem_2020 (x y : aux_sym_6440 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (aux_decl_825 x y) :=
    ((aux_lem_11108 x y).sub (aux_lem_1879 x y)).integrable_sq
  rw [← aux_eq_lem_6837, aux_sym_4449]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem aux_lt_lem_1277 (x : aux_sym_6440 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have aux_sym_7911 := aux_sym_7861.i_inf_lem_3 dir
  rw [iInf_subtype'', ← x.left a] at aux_sym_7911
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := aux_sym_7911.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end aux_sym_6440

namespace AuxNs3635
open aux_sym_10020 AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {𝒟 : Set L} (h : AuxNs3635 𝒟)
include h

theorem i_sup_mem_lem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_sup_lt_lem a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [aux_eq_lem_10867, aux_eq_lem_3923 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem i_inf_mem_lem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_inf_lt_lem a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [aux_eq_lem_3923 (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem aux_sym_8603 (t : ℝ) : (0 : aux_sym_6440 L).step t ∈ 𝒟 := by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  exacts [h.top, h.bot]

theorem aux_sym_10291 (c : ℝ≥0) {x : aux_sym_6440 L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2]; exact h.aux_sym_8603 t
  · rw [aux_sym_6440.aux_sym_10291 hc]; exact hx _

theorem aux_lem_27740 {x y : aux_sym_6440 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [aux_sym_6440.aux_lem_27740, ← iInf_subtype'']
  exact h.i_inf_mem_lem fun c => h.i_sup_mem_lem fun a => h.inf _ (hx _) _ (hy _)

theorem aux_lem_288 : IsClosed {y : aux_sym_6440 L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, aux_sym_6589⟩ := aux_lt_lem_1277 y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((aux_le_lem_2020 y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((aux_le_lem_2020 z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [aux_eq_lem_3486]
  linarith [aux_le_lem_7259 (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end AuxNs3635

end aux_sym_4249
