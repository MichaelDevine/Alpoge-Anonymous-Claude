module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero37
public import Proofs.Galois.GaloisNumberFieldZmodLe4
public import Proofs.Measure.MeasureGaloisNumberField22

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

theorem dist_le_lem_44 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
    ∃ z : AuxStruct101.w.W.M.F, AuxStruct101.w.IsRat z (R.Z ^ 2) (AuxStruct101.I * AuxStruct101.h / 4) ∧ dist z (finsetDef_433 R X) ≤ AuxStruct101.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := MeasureGaloisNs188.aux_eq_zero_lem_723 hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  haveI := AuxStruct101.fld_337
  have hcol := hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hx) X aux_sym_7894 h_step_4137
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ AuxStruct101.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.fld_404
  have aux_sym_6142 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg aux_sym_6142] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hpc : (R.aux_decl_444 : ℝ) ≤ 2 * k * AuxStruct101.x + 4 := R.aux_lem_18852 aux_sym_6142 hx1 R.fld_2985
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_38481 : (1 : ℝ) ≤ AuxStruct101.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : AuxStruct101.x ^ (a + 1) = AuxStruct101.x ^ a * AuxStruct101.x := Real.rpow_add_one hx0.ne' a
  have hN : ((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) ≤ K * AuxStruct101.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.aux_decl_444 : ℝ) ≤ (2 * k + 4) * AuxStruct101.x := by nlinarith
    have h1 := mul_le_mul AuxStruct101.aux_sym_4974 hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ AuxStruct101.x ^ a * AuxStruct101.x := one_le_mul_of_one_le_of_one_le h_step_38481 hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ AuxStruct101.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have h_step_52480 : AuxStruct101.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have aux_sym_2439 : AuxStruct101.x ^ k ≤ (R.q₀ : ℝ) := R.fld_986
    have aux_sym_1386 : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 aux_sym_6142) aux_sym_2439
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have h_step_55426 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ aux_sym_1386 hg
    calc AuxStruct101.x ^ (4 * (a + 30) + k) = AuxStruct101.x ^ (4 * (a + 30)) * AuxStruct101.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ AuxStruct101.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact aux_sym_2439.trans h_step_55426
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.alg_hom_card_fld
  have hS : ((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) * (AuxStruct101.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * AuxStruct101.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : AuxStruct101.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * AuxStruct101.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) * (AuxStruct101.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * AuxStruct101.x ^ (a + 1)) * (3 * AuxStruct101.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (AuxStruct101.x ^ ((a + 12) * (cH + 1)) * AuxStruct101.x ^ (a + 1)) := by ring
  have aux_sym_4735 : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have h_step_6083 : 2 * (((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) * (AuxStruct101.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) * (AuxStruct101.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * AuxStruct101.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ AuxStruct101.x * AuxStruct101.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = AuxStruct101.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ AuxStruct101.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_4735
      _ ≤ R.Z := h_step_52480
  have h_step_34391 : (100 : ℝ) ≤ R.Z := R.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((AuxStruct101.I * R.aux_decl_444 + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := AuxStruct101.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with h_step_38171
  set B₁ : ℝ := AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := AuxStruct101.x ^ (-(2 * a + 20)) with he₀
  have h_step_17173 : R.Z ^ 100 ≤ AuxStruct101.h :=
    le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega : 100 ≤ 10 * (aux_sym_10075 + aux_sym_1105) + 100)) R.fld_2191
  have aux_sym_8602 : 0 ≤ AuxStruct101.h := le_trans (pow_nonneg (by linarith) _) h_step_17173
  have h_step_53240 : 16 * R.Z ^ 4 ≤ AuxStruct101.h := by
    have h_step_44847 : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ aux_sym_1266 (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right h_step_44847 (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have aux_sym_6804 : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have h_step_44574 : N' ≤ S := le_mul_of_one_le_right aux_sym_6804 (by linarith)
  have h_step_18485 : S ≤ R.Z := by linarith
  have h_step_18879 : (1 : ℝ) ≤ AuxStruct101.w.aux_sym_9065 := le_trans (by norm_num) AuxStruct101.w.fld_2853.hundred
  have h_step_11638 : AuxStruct101.w.aux_sym_9065 ≤ R.Z := le_trans (le_self_pow₀ h_step_18879 (by norm_num)) R.aux_sym_5715
  have hxe : AuxStruct101.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) h_step_52480
  have aux_sym_5417 : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have aux_sym_2075 : 2 * S / e₀ = 2 * S * AuxStruct101.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [aux_sym_2075]
    have hpos : 0 < 2 * S * AuxStruct101.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * AuxStruct101.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul h_step_6083 hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have h_step_22814 : AuxStruct101.w.aux_sym_9065 * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have h_step_11511 : 0 ≤ AuxStruct101.w.aux_sym_9065 * N' * S := mul_nonneg (mul_nonneg (by linarith) aux_sym_6804) hS0.le
    have h_step_45628 : AuxStruct101.w.aux_sym_9065 * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul h_step_11638 (h_step_44574.trans h_step_18485) aux_sym_6804 (by linarith)) h_step_18485 hS0.le (by positivity)
    calc AuxStruct101.w.aux_sym_9065 * N' * S * Real.log (2 * S / e₀) ≤ AuxStruct101.w.aux_sym_9065 * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 h_step_11511
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right h_step_45628 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ AuxStruct101.h / 8 := by
    have hxm : AuxStruct101.x ^ (a + 1) * AuxStruct101.x ^ (-(10 * a + 70)) ≤ AuxStruct101.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * AuxStruct101.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * AuxStruct101.x ^ (a + 1)) * (AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg aux_sym_8602 (Real.rpow_nonneg hx0.le _))
      _ = AuxStruct101.h * (K * (AuxStruct101.x ^ (a + 1) * AuxStruct101.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ AuxStruct101.h * (K * AuxStruct101.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) aux_sym_8602
      _ ≤ AuxStruct101.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx aux_sym_8602
      _ = AuxStruct101.h / 8 := by ring
  have hH : N' * B₁ + AuxStruct101.w.aux_sym_9065 * N' * S * Real.log (2 * S / e₀) ≤ AuxStruct101.I * AuxStruct101.h / 4 := by
    have : AuxStruct101.h / 4 ≤ AuxStruct101.I * AuxStruct101.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have h_step_43004 : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_step_1806 : 20 * N' * e₀ ≤ AuxStruct101.x ^ (-12 : ℝ) := by
    have h_step_16703 : AuxStruct101.x ^ (a + 1) * AuxStruct101.x ^ (-(2 * a + 20)) ≤ AuxStruct101.x ^ (-12 : ℝ) * AuxStruct101.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h_step_41701 : 20 * K * AuxStruct101.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ AuxStruct101.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * AuxStruct101.x ^ (a + 1)) * AuxStruct101.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (AuxStruct101.x ^ (a + 1) * AuxStruct101.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (AuxStruct101.x ^ (-12 : ℝ) * AuxStruct101.x⁻¹) := mul_le_mul_of_nonneg_left h_step_16703 (by positivity)
      _ = AuxStruct101.x ^ (-12 : ℝ) * (20 * K * AuxStruct101.x⁻¹) := by ring
      _ ≤ AuxStruct101.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left h_step_41701 hx12
      _ = AuxStruct101.x ^ (-12 : ℝ) := mul_one _
  have h_step_44200 : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ AuxStruct101.sc.ω.Λ := by
    intro V
    have hΛ := AuxStruct101.sc.ω.fld_258
    refine ⟨max 1 (|V| / AuxStruct101.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / AuxStruct101.sc.ω.Λ) := le_max_left _ _
    have h_step_9279 : max 1 (|V| / AuxStruct101.sc.ω.Λ) ≤ max 1 (|V| / AuxStruct101.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have h_step_44576 : |V| ≤ AuxStruct101.sc.ω.Λ * max 1 (|V| / AuxStruct101.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / AuxStruct101.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left h_step_9279 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := h_step_44200 ((Fintype.card AuxStruct101.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + AuxStruct101.w.aux_sym_9065 * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, h_step_24935⟩, -⟩ := AuxStruct101.w.dist_log_le_of_nnreal_lem_2 (Finset.univ : Finset (Fin AuxStruct101.I × Fin R.aux_decl_444))
    (N := AuxStruct101.I * R.aux_decl_444 + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) AuxStruct101.q (X (.inr bi))) (fun _ => 1) AuxStruct101.sc.ω
    AuxStruct101.aux_sym_4392.fld_916.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg aux_sym_8602 (Real.rpow_nonneg hx0.le _)) he0 h_step_43004 he₁ h_step_38171 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (h_step_6083.trans (le_self_pow₀ aux_sym_1266 (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : finsetDef_433 R X = aux_sym_4518 Finset.univ fun bi : Fin AuxStruct101.I × Fin R.aux_decl_444 =>
      (1 : ℝ≥0) • R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) AuxStruct101.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact h_step_24935.trans h_step_1806

end AuxNs3919

end aux_sym_10207

end
