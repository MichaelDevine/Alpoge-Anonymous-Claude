module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LocalLogLtPred4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1456

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1014 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).CardLogExpStruct ArtinGaloisNs846.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat ArtinGaloisNs846.a₀ (S k) τ j ≠ 0) : (R.L' p).expDef_24 j ≤ ArtinGaloisNs846.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have hN := E.prop_fld_1156
  have ha0 : 0 < ArtinGaloisNs846.a₀ := h.val_fld_4422
  set μ := E.expDef_24 j * Real.exp E.artinGaloisDef_610 with hμ
  have h_step_hyp_24230 : μ ∈ E.artinGaloisDef_566 j := ConvexMeasureNs1634.exp_mem_lem_4 E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (ArtinGaloisNs846.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (ArtinGaloisNs846.a₀ / ν))) '' E.artinGaloisDef_566 j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (ArtinGaloisNs846.a₀ / ν))) '' E.artinGaloisDef_566 j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (ArtinGaloisNs846.a₀ / ν))) '' E.artinGaloisDef_566 j) ≤ S k τ (Real.log (ArtinGaloisNs846.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, h_step_hyp_24230, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have matrix_linear_eq_lem_5150 : ArtinGaloisNs846.a₀ * Real.exp (-Real.log (ArtinGaloisNs846.a₀ / μ)) = μ := by
    have h_ne_zero_hyp_982 : ArtinGaloisNs846.a₀ ≠ 0 := ha0.ne'
    have h_ne_zero_hyp_716 : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [matrix_linear_eq_lem_5150] at hsupp
  have hk : j + 1 ≤ E.CoreArithmeticNs2718 - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.artinGaloisDef_610) ≤ Real.exp (((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.artinGaloisDef_610) ≤
          E.g.β * Real.exp (((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.artinGaloisDef_610 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have core_arithmetic_eq_lem_23628 := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have h_lt_hyp_1456 : (j : ℝ) ≤ (E.CoreArithmeticNs2718 : ℝ) - 1 - E.m₁ := by
    have h_dvd_hyp_98 : j + 1 + E.m₁ ≤ E.CoreArithmeticNs2718 := by omega
    have h_eq_hyp_32 : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.CoreArithmeticNs2718 := by exact_mod_cast h_dvd_hyp_98
    push_cast at h_eq_hyp_32
    linarith
  have val_fld_4070 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_prod_mem_hyp_30 : E.g.β = R.β := R.prop_fld_414 p.1 p.2
  have hmono : E.expDef_24 j ≤ E.g.β * Real.exp (((E.CoreArithmeticNs2718 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_lt_hyp_1456 val_fld_4070) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.CoreArithmeticNs2718 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < ArtinGaloisNs846.h * ArtinGaloisNs846.x := by
    rw [h_prod_mem_hyp_30]
    exact R.exp_lt_fld p.1 p.2
  have ha : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end ArtinDedekindLSeries.ArtinGaloisNs1456
