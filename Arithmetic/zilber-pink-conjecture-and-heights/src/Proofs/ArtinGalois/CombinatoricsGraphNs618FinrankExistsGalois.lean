module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealPred20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodEqIdeal

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem finrank_exists_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : CombinatoricsGraphNs232 L, C ≤ w.artinGaloisDef_1328 → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (Y : ℕ), w'.toConvexMeasureReductionNs = w.toConvexMeasureReductionNs ∧ w'.artinGaloisDef_1328 = w.artinGaloisDef_1328 ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.ArtinGaloisNs718 ω Y ζ ∧ ω.ConvexMeasureNs78 Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := AnalyticZeroFree.ideal_finrank_log_exists_lem L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have h_le_hyp_6490 : C₀ ≤ w.artinGaloisDef_1328 := (le_max_left _ _).trans hw
  have h_step_hyp_4244 : (m₀ : ℝ) ≤ w.artinGaloisDef_1328 := (le_max_right _ _).trans hw
  have h_eventually_hyp_208 : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, h_eventually_hyp_208, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 h_le_hyp_6502
  obtain ⟨Y, S, 𝔞, H, 𝔓, h_step_hyp_23250, h_step_hyp_6890, h_witt_hyp_30, sumDef_588, h_sum_hyp_258⟩ := hx ζ hζ1 h_le_hyp_6502
  obtain ⟨-, h_step_hyp_7512, -, hdvd, h_eq_hyp_2418, hS⟩ := sumDef_588
  have prop_fld_972 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have h_step_hyp_11512 : (7 : ℝ) ≤ Y := h7.trans h_step_hyp_23250
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have h_le_hyp_3414 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have h_lt_hyp_366 : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos prop_fld_972 _) h_mem_hyp_2608
  have h_lt_hyp_2188 : 0 < Λ := by
    rw [h_le_hyp_3414]
    exact lt_of_lt_of_le (div_pos hnum hC₀) h_sum_hyp_258
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : ConvexMeasureNs10 :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      val_fld_550 := h_lt_hyp_2188
      prop_fld_2172 := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (diff_on_diff_exists_lem_8 P) h_lt_hyp_2188.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      artin_galois_eq_of_sum_lem_26 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lt_hyp_2188.ne']
      log_card_sum_le_lem_54 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have h_step_hyp_7254 : ∀ P ∈ (↑S' : Set Nat.Primes), CoreArithmeticNs3170 L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have h_step_hyp_36616 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨artin_galois_eq_of_prime_lem_44 h_step_hyp_36616.1, h_step_hyp_36616.2.2.2.1.1, ideal_norm_ideal_eq_of_prime_lem_2 h_step_hyp_36616.1 h_step_hyp_36616.2.2.2.1⟩
  refine ⟨w.idealNormIdealDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_hyp_7254, ω, Y, rfl, rfl, rfl, h_step_hyp_23250, h_step_hyp_6890, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.idealNormIdealDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_hyp_7254).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.idealNormIdealDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_hyp_7254).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, h_step_hyp_4244, h_step_hyp_7512, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := h_eq_hyp_2418 φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right h_le_hyp_6490 hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right h_le_hyp_6490 (Real.rpow_nonneg h_mem_hyp_2608.le _))
    · intro P hP
      have h_step_hyp_36616 := hS _ ((hmem P).1 hP)
      have h_mem_hyp_646 : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := h_step_hyp_36616.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.artin_galois_iff_of_prime_lem_2 _ _ h_step_hyp_7254 h_mem_hyp_646, pow_one]
        exact h_step_hyp_36616.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.artin_galois_iff_of_prime_lem_2 _ _ h_step_hyp_7254 h_mem_hyp_646, pow_one]
        exact hu1
      · rw [Ne, w.artin_galois_iff_of_prime_lem_2 _ _ h_step_hyp_7254 h_mem_hyp_646]
        exact hu2
  · intro P hP
    have h_step_hyp_36616 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_36616.2.1
    refine ⟨h1.le, h_step_hyp_36616.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [h_le_hyp_3414]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans h_sum_hyp_258

end AnalyticZeroFree.Field.Quantitative
