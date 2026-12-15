module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace CombinatoricsGraphNs614

theorem card_sum_le_lem_26 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, logHeightFinrankDef_2 (y i) ≤ B) : logHeightFinrankDef_2 (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, artinGaloisDef, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have matrix_linear_le_lem_250 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (logHeightFinrankDef_2 (y a)) (logHeightFinrankDef_2 (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem sum_eq_of_matrix_det_lem_6 {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem combinatorics_graph_dvd_lem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end CombinatoricsGraphNs614

open CombinatoricsGraphNs614 in
theorem combinatorics_graph_eq_lem_2176 : CombinatoricsGraphNs614 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H h_lt_hyp_1648 h_le_hyp_12488 h_step_hyp_29180 h_step_hyp_14410 hxH hx
  have hD1 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have hH : 1 ≤ H := hD1.trans h_le_hyp_12488
  obtain ⟨a, b, hab⟩ := sum_eq_of_matrix_det_lem_6 hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 h_lt_hyp_1648
  obtain ⟨c, hc⟩ := combinatorics_graph_dvd_lem L₀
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
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have val_fld_5594 : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have combinatorics_graph_ne_zero_lem_98 : artinGaloisDef (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left h_step_hyp_29180 core_arithmetic_exists_lem_828)
  have hCD : C * discrLogAbsDef_6 F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left h_le_hyp_12488 val_fld_5594)
  have hr' : ∀ f, logHeightFinrankDef_2 (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have h_abs_hyp_36 : ∀ f ∈ Finset.univ, logHeightFinrankDef_2 (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (r f) (L f)).1
    have := hr' f
    have := h_step_hyp_14410 f
    nlinarith
  have hS := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ (fun f => r f * L f) (by nlinarith) h_abs_hyp_36
  rw [Finset.card_univ] at hS
  have hneg := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (∑ f, r f * L f) 0).2.2.1
  have matrix_linear_le_lem_250 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x (-∑ f, r f * L f)).2.1
  have log_height_le_lem_26 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 μ L₀).2.2.2.2.1 h_lt_hyp_1648
  have h_ne_zero_hyp_890 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 L₀ 0).2.2.2.1
  rw [hd] at log_height_le_lem_26
  rw [hμ] at log_height_le_lem_26
  have hmax : max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have h_finrank_le_hyp_120 : ((d : ℝ) - 1) * logHeightFinrankDef_2 L₀ ≤ d * H := by nlinarith
  nlinarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
