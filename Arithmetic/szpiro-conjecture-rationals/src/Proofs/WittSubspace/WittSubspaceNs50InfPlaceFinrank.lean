module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceNs588

theorem inf_place_finrank_eq_of_sum_lem_10 (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem inf_place_finrank_eq_of_sum_lem_2 (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, inf_place_finrank_eq_of_sum_lem_10]

theorem card_sum_le_lem_154 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end WittSubspaceNs588

open WittSubspaceNs588 in
theorem card_eq_lem_104 : WittSubspaceNs588 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 ideal submoduleDef_246 d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨h_le_hyp_15032, h_eq_hyp_9320⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have h_lt_hyp_842 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have val_fld_4070 : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with h_step_hyp_29808
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [h_step_hyp_29808, inf_place_finrank_eq_of_sum_lem_2, hd]; field_simp
  obtain ⟨n, hnI, core_arithmetic_le_lem_1142, hsize⟩ := finrank_lt_lem_48 F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, core_arithmetic_le_lem_1142, hden n hnI, ?_, ?_⟩
  ·
    have h_exp_le_hyp_28 : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := card_sum_le_lem_154 z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ h_lt_hyp_842]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have h_le_hyp_4022 : 0 ≤ L := by positivity
    have hle : logHeightFinrankDef_2 n ≤ L := by
      rw [(h_eq_hyp_9320 n n).2.2.2.2.2.2.2.2.1 L h_le_hyp_4022]
      intro v
      have core_arithmetic_eq_lem_15176 : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast core_arithmetic_le_lem_1142
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [h_step_hyp_29808] at h1
        have : 2 * (d : ℝ) * discrLogAbsDef_6 F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log core_arithmetic_eq_lem_15176).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc logHeightFinrankDef_2 n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := submoduleDef_246 F I n hnI core_arithmetic_le_lem_1142 {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have combinatorics_graph_ne_zero_lem_98 : artinGaloisDef (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (h_eq_hyp_9320 n n).2.2.2.2.2.2.2.1 core_arithmetic_le_lem_1142
    have h_step_hyp_16628 : artinGaloisDef (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * discrLogAbsDef_6 F := by
      rw [combinatorics_graph_ne_zero_lem_98]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * discrLogAbsDef_6 F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, inf_place_finrank_eq_of_sum_lem_2, hd]
            ring
    have h_prod_hyp_16 : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * discrLogAbsDef_6 F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * discrLogAbsDef_6 F := by
      have : (0 : ℝ) ≤ discrLogAbsDef_6 F := by linarith
      positivity
    nlinarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
