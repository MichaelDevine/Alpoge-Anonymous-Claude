module

public import Proofs.Matrix.MatrixDetFinrank11

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem aux_eq_zero_lem_1825 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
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

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

theorem AuxNs5506.aux_lem_539 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (m : ℤ) (X : matrixZmodDef_42 p) : c ψ m (-X) = c ψ m X := by
  obtain ⟨-, -, H⟩ := H
  obtain ⟨aux_sym_4200, hinv, -, aux_sym_8976, -⟩ := H ψ hψ
  have aux_sym_10652 : ∀ τ : ℍ, ModularGroup.S • ModularGroup.S • τ = τ := by
    intro τ
    have hS : ModularGroup.S * ModularGroup.S = -1 :=
      Subtype.ext (by simpa using ModularGroup.S_mul_S_eq)
    rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]
  have hsym : ∀ τ, F ψ (-X) τ = F ψ X τ := by
    intro τ
    have h1 := hinv X (ModularGroup.S • τ)
    rw [aux_sym_10652] at h1
    simp_rw [hinv _ τ] at h1
    rw [h1, ← (hF p).1 (fun Z => F ψ Z τ) X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  rcases lt_or_ge m (-(m₀ : ℤ)) with hm | hm
  · rw [aux_sym_8976 m _ hm, aux_sym_8976 m _ hm]
  have hd : ∀ τ : ℍ, HasSum (fun n : ℕ => ((c ψ ((n : ℤ) - m₀) (-X) : ℂ) -
      c ψ ((n : ℤ) - m₀) X) * qParam p τ ^ n) 0 := by
    intro τ
    have h1 := ((aux_sym_4200 (-X)).2 τ).sub ((aux_sym_4200 X).2 τ)
    rw [hsym τ, sub_self] at h1
    simpa only [sub_mul] using h1
  have h0 := aux_eq_zero_lem_1825 (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) hd
    (m + m₀).toNat
  rw [sub_eq_zero, Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h0
  exact_mod_cast h0

end AuxNs3512.E
