module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs3542

theorem place_finrank_eq_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem place_finrank_eq_of_number_field_lem_2 (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, place_finrank_eq_of_number_field_lem_7]

theorem sum_le_lem_378 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end AuxNs3542

open AuxNs3542 in
theorem aux_lem_5760 : AuxNs3542 := by
  intro aux_sym_8186 aux_sym_4647 ideal aux_sym_7742 d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨h_step_54600, h_step_53332⟩ := aux_sym_8186 F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have h_step_8519 : 0 ≤ H := by linarith
  have h_step_21006 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have aux_sym_6804 : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with h_step_26333
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [h_step_26333, place_finrank_eq_of_number_field_lem_2, hd]; field_simp
  obtain ⟨n, hnI, aux_sym_1930, hsize⟩ := aux_sym_4647 F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, aux_sym_1930, hden n hnI, ?_, ?_⟩
  ·
    have h_step_15713 : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := sum_le_lem_378 z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ h_step_21006]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have h_step_14704 : 0 ≤ L := by positivity
    have hle : aux_sym_2211 n ≤ L := by
      rw [(h_step_53332 n n).2.2.2.2.2.2.2.2.1 L h_step_14704]
      intro v
      have aux_sym_6589 : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast aux_sym_1930
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [h_step_26333] at h1
        have : 2 * (d : ℝ) * aux_sym_7133 F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log aux_sym_6589).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc aux_sym_2211 n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := aux_sym_7742 F I n hnI aux_sym_1930 {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have aux_sym_2101 : aux_sym_17 (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (h_step_53332 n n).2.2.2.2.2.2.2.1 aux_sym_1930
    have h_step_14635 : aux_sym_17 (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * aux_sym_7133 F := by
      rw [aux_sym_2101]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * aux_sym_7133 F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, place_finrank_eq_of_number_field_lem_2, hd]
            ring
    have h_step_30417 : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * aux_sym_7133 F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * aux_sym_7133 F := by
      have : (0 : ℝ) ≤ aux_sym_7133 F := by linarith
      positivity
    nlinarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
