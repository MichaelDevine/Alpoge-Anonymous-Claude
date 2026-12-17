module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureGaloisNumberField77

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

namespace MeasureExpNs

theorem aux_sym_596 {η : ℝ} (hη : 0 ≤ η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))

theorem aux_le_lem_7761 (P : aux_sym_2427) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (a b : ℤ) : 0 ≤ aux_sym_2427.wt P η m a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) (aux_sym_596 hη k)

theorem exp_finset_mem_lem_5 (d : ℤ → ℕ) (η : ℝ) (m : ℕ) (a b : ℤ) (hd : ∀ k, d k ≤ m) :
    aux_sym_2427.wt (aux_sym_2427.aux_decl_583 d) η m a b =
      ∑ k ∈ Finset.Ico a b, (d k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  simp only [aux_sym_2427.wt, aux_sym_2427.aux_decl_583]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hf : (Finset.range m).filter (fun j => j < d k) = Finset.range (d k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hd k
    omega
  have hc : (d k : ℝ) = (((Finset.range m).filter (fun j => j < d k)).card : ℝ) := by
    rw [hf, Finset.card_range]
  rw [hc, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_lem_53 (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem finset_sum_le_lem_125 {A B : ℕ → ℝ} {r n : ℕ} (hrn : r ≤ n) (h0 : A 0 ≤ 0)
    (hs : ∀ s, 1 ≤ s → s ≤ r → A s ≤ B (r - s)) (hB : ∀ j, 0 ≤ B j) :
    ∑ s ∈ Finset.range (r + 1), A s ≤ ∑ j ∈ Finset.range n, B j := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ i ∈ Finset.range r, A (i + 1) ≤ ∑ i ∈ Finset.range r, B (r - 1 - i) :=
    Finset.sum_le_sum fun i hi => by
      have hi' := Finset.mem_range.mp hi
      have := hs (i + 1) (by omega) (by omega)
      rwa [show r - (i + 1) = r - 1 - i by omega] at this
  rw [Finset.sum_range_reflect B r] at h1
  have h2 : ∑ i ∈ Finset.range r, B i ≤ ∑ j ∈ Finset.range n, B j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrn) fun j _ _ => hB j
  linarith

theorem aux_le_lem_5782 {a b L R E l c : ℝ} (h1 : a * L ≤ b * R) (hb : 0 ≤ b) (hR : 0 ≤ R) (he : 0 ≤ E * l)
    (hc : E * l ≤ c) : a * (L * E * l) ≤ b * R * c :=
  calc a * (L * E * l) = (a * L) * (E * l) := by ring
    _ ≤ (b * R) * (E * l) := mul_le_mul_of_nonneg_right h1 he
    _ ≤ (b * R) * c := mul_le_mul_of_nonneg_left hc (mul_nonneg hb hR)

theorem aux_le_lem_5607 (d : ℤ → ℕ) {β₀ η h : ℝ} (hη : 0 < η) (hh : 0 < h) (k₀ : ℤ) (a b : ℤ)
    (hd : ∀ k, d k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) :
    h * Real.exp (-(k₀ * η)) * ∑ k ∈ Finset.Ico a b, (d k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤
      h * ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η),
        (d (k + k₀) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  set F : ℤ → ℝ := fun k => (d k : ℝ) * (Real.exp ((k - k₀ + 1) * η) - Real.exp ((k - k₀) * η)) with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have h1 : Real.exp (-(k₀ * η)) * ∑ k ∈ Finset.Ico a b, (d k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      ∑ k ∈ Finset.Ico a b, F k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF]
    rw [show ((k : ℝ) - k₀ + 1) * η = ((k : ℝ) + 1) * η + -(k₀ * η) by ring,
      show ((k : ℝ) - k₀) * η = (k : ℝ) * η + -(k₀ * η) by ring, Real.exp_add, Real.exp_add]
    ring
  have h2 : ∑ k ∈ Finset.Ico a b, F k ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + auxDef_7627 β₀ η), F k := by
    rw [← Finset.sum_filter_of_ne (p := fun k => d k ≠ 0) (fun k _ hk => by
      intro h0
      apply hk
      simp [hF, h0])]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨aux_sym_6640, aux_sym_969⟩ := hd k hk.2
      have h4 : ((k : ℝ) - k₀ + 1) ≤ β₀ / η := (le_div_iff₀ hη).mpr aux_sym_969
      have h3 : ((k - k₀ + 1 : ℤ) : ℝ) ≤ (auxDef_7627 β₀ η : ℝ) := by
        have := Int.le_ceil (β₀ / η)
        unfold auxDef_7627
        push_cast
        linarith
      have h5 : k - k₀ + 1 ≤ auxDef_7627 β₀ η := by exact_mod_cast h3
      simp only [Finset.mem_Ico]
      omega
    · intro k _ _
      exact hF0 k
  have h3 : ∑ k ∈ Finset.Ico k₀ (k₀ + auxDef_7627 β₀ η), F k = ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η),
      (d (k + k₀) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    have : Finset.Ico k₀ (k₀ + auxDef_7627 β₀ η) = (Finset.Ico 0 (auxDef_7627 β₀ η)).map (addRightEmbedding k₀) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, addRightEmbedding_apply]
      constructor
      · intro hk
        exact ⟨k - k₀, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨c, ⟨hc1, aux_sym_514⟩, rfl⟩
        omega
    rw [this, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, addRightEmbedding_apply, Int.cast_add, add_sub_cancel_right]
  calc h * Real.exp (-(k₀ * η)) * ∑ k ∈ Finset.Ico a b, (d k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      = h * (Real.exp (-(k₀ * η)) *
          ∑ k ∈ Finset.Ico a b, (d k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))) := mul_assoc _ _ _
    _ = h * ∑ k ∈ Finset.Ico a b, F k := by rw [h1]
    _ ≤ h * ∑ k ∈ Finset.Ico k₀ (k₀ + auxDef_7627 β₀ η), F k := mul_le_mul_of_nonneg_left h2 hh.le
    _ = _ := by rw [h3]

end MeasureExpNs

end aux_sym_10207.AuxNs4777
