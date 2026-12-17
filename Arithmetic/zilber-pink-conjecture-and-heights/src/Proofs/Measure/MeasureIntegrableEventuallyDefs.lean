module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41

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
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), aux_eq_lem_4120, aux_eq_lem_1601, rel]

theorem aux_le_lem_2020 (x y : aux_sym_6440 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (aux_decl_825 x y) :=
    ((aux_lem_11108 x y).sub (aux_lem_1879 x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [aux_sym_4449, ← aux_eq_lem_6837]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem aux_lt_lem_1277 (x : aux_sym_6440 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := aux_sym_7861.tendsto_nhds_lem_204 hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end aux_sym_6440

namespace AuxNs3635
open aux_sym_10020 AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {𝒟 : Set L} (h : AuxNs3635 𝒟)
include h

theorem i_sup_mem_lem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_sup_lt_lem a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [aux_eq_lem_10867, aux_eq_lem_3923 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem i_inf_mem_lem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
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
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    exact h.aux_sym_8603 t
  · rw [aux_sym_6440.aux_sym_10291 hc]
    exact hx _

theorem aux_lem_27740 {x y : aux_sym_6440 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [aux_sym_6440.aux_lem_27740, iInf_subtype']
  exact h.i_inf_mem_lem fun _ => h.i_sup_mem_lem fun b => h.inf _ (hx b) _ (hy _)

theorem aux_lem_288 : IsClosed {y : aux_sym_6440 L | ∀ t, y.step t ∈ 𝒟} :=
  aux_sym_6440.aux_mem_lem_1457 fun a ha => h.lim a ha
end AuxNs3635

end aux_sym_4249
