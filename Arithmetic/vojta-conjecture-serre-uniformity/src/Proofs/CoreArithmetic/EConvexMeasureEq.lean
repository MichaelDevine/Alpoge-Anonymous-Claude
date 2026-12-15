module

public import Proofs.MatrixLinear.ECoreArithmeticNs30

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem convex_measure_eq_zero_of_has_sum_norm_lem {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

theorem CoreArithmeticNs3226.coeff_eq_zero_lem_4 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (m : ℤ) (X : matrixZmodDef_32 p) : c ψ m (-X) = c ψ m X := by
  obtain ⟨-, -, H⟩ := H
  obtain ⟨matrix_linear_eq_lem_5150, hinv, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := H ψ hψ
  have val_fld_6544 : ∀ τ : ℍ, ModularGroup.S • ModularGroup.S • τ = τ := by
    intro τ
    have hS : ModularGroup.S * ModularGroup.S = -1 :=
      Subtype.ext (by simpa using ModularGroup.S_mul_S_eq)
    rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]
  have hsym : ∀ τ, F ψ (-X) τ = F ψ X τ := by
    intro τ
    have h1 := hinv X (ModularGroup.S • τ)
    rw [val_fld_6544] at h1
    simp_rw [hinv _ τ] at h1
    rw [h1, ← (hF p).1 (fun Z => F ψ Z τ) X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  rcases lt_or_ge m (-(m₀ : ℤ)) with hm | hm
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 m _ hm, polynomial_rings_le_of_mvpoly_poly_lem_152 m _ hm]
  have hd : ∀ τ : ℍ, HasSum (fun n : ℕ => ((c ψ ((n : ℤ) - m₀) (-X) : ℂ) -
      c ψ ((n : ℤ) - m₀) X) * qParam p τ ^ n) 0 := by
    intro τ
    have h1 := ((matrix_linear_eq_lem_5150 (-X)).2 τ).sub ((matrix_linear_eq_lem_5150 X).2 τ)
    rw [hsym τ, sub_self] at h1
    simpa only [sub_mul] using h1
  have h0 := convex_measure_eq_zero_of_has_sum_norm_lem (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) hd
    (m + m₀).toNat
  rw [sub_eq_zero, Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h0
  exact_mod_cast h0

end AbelianHeightsNs304.E
