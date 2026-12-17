module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs3901

theorem card_sum_le_lem_12 (aux_sym_8186 : numberFieldPlaceDef_4) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, aux_sym_2211 (y i) ≤ B) : aux_sym_2211 (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, aux_sym_17, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have aux_sym_1264 := ((aux_sym_8186 F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (aux_sym_2211 (y a)) (aux_sym_2211 (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem aux_lem_8368 {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem norm_of_number_field_lem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end AuxNs3901

open AuxNs3901 in
theorem aux_lem_11980 : AuxNs3901 := by
  intro aux_sym_8186 residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H h_step_39855 h_step_44809 h_step_25786 h_step_12701 hxH hx
  have hD1 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have hH : 1 ≤ H := hD1.trans h_step_44809
  obtain ⟨a, b, hab⟩ := aux_lem_8368 hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 h_step_39855
  obtain ⟨c, hc⟩ := norm_of_number_field_lem L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have aux_sym_9176 : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have aux_sym_2101 : aux_sym_17 (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((aux_sym_8186 F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left h_step_25786 aux_sym_6653)
  have hCD : C * aux_sym_7133 F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left h_step_44809 aux_sym_9176)
  have hr' : ∀ f, aux_sym_2211 (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have h_step_12338 : ∀ f ∈ Finset.univ, aux_sym_2211 (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((aux_sym_8186 F).2 (r f) (L f)).1
    have := hr' f
    have := h_step_12701 f
    nlinarith
  have hS := card_sum_le_lem_12 aux_sym_8186 Finset.univ (fun f => r f * L f) (by nlinarith) h_step_12338
  rw [Finset.card_univ] at hS
  have hneg := ((aux_sym_8186 F).2 (∑ f, r f * L f) 0).2.2.1
  have aux_sym_1264 := ((aux_sym_8186 F).2 x (-∑ f, r f * L f)).2.1
  have aux_sym_2075 := ((aux_sym_8186 F).2 μ L₀).2.2.2.2.1 h_step_39855
  have h_step_24858 := ((aux_sym_8186 F).2 L₀ 0).2.2.2.1
  rw [hd] at aux_sym_2075
  rw [hμ] at aux_sym_2075
  have hmax : max (aux_sym_2211 x) (aux_sym_2211 (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have h_step_40507 : ((d : ℝ) - 1) * aux_sym_2211 L₀ ≤ d * H := by nlinarith
  nlinarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
