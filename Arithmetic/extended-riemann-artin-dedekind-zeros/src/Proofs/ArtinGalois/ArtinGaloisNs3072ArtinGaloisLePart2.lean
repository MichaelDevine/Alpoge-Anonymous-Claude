module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3760 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.SchemesCurvesNs40 m r E.top →
      E.ArtinGaloisNs1154 m a E.top ∧ E.ArtinGaloisNs1154 m a (E.artinGaloisDef_740 E.υ) := by
  obtain ⟨c, hc⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  refine ⟨c, fun E hE m r a hm h_mem_hyp_2948 hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm h_mem_hyp_2948 hmn hr hS
  refine ⟨⟨hm, hmn, h_mem_hyp_2948, ha, hadm⟩, ⟨hm, hmn, h_mem_hyp_2948, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h_mem_hyp_920 : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have h_le_hyp_5716 : E.artinGaloisDef_740 E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel h_mem_hyp_920]
  have htop : (E.artinGaloisDef_740 E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast h_le_hyp_5716
  have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.exp_eventually_lem_18
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
    have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ h_mem_hyp_3552) hlo
  have h_le_hyp_15214 : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.prop_fld_1228
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ E.artinGaloisDef_740 E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.artinGaloisDef_740 E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.artinGaloisDef_740 E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.artinGaloisDef_740 E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left h_le_hyp_15214 hnn) h2
  · have hle : (E.artinGaloisDef_740 E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have diff_on_diff_exists_lem_8 : Real.log (E.artinGaloisDef_740 E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 core_arithmetic_exists_lem_828) hadm.2

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
