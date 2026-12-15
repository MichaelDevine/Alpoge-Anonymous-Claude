import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2
import Mathlib

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem matrix_linear_le_lem_2016 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem matrix_linear_le_lem_2126 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← matrix_linear_le_lem_2016 z]
  exact house_add_le x (-z)

private theorem matrix_linear_eq_lem_6126 : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem matrix_linear_prop_lem_2092 {x z : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x)
    (hz : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) z) : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_1506 {x z : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x)
    (hz : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) z) : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_2564 {x : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def idealDef_236 (y : F) : Ideal (𝓞 F) where
  carrier := {t | IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact matrix_linear_prop_lem_2092 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact matrix_linear_eq_lem_6126
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact matrix_linear_prop_lem_2564 ht c

theorem matrix_linear_exists_lem_302 : IsWittSubspaceEqPred1304 := by
  intro polynomial_rings_le_of_mvpoly_poly_lem_152 F _ _ g R ε hR hε h_le_hyp_6302
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ h_eq_hyp_66, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) h_eq_hyp_66 ∧ house ((s₀ : F) * g - h_eq_hyp_66) ≤ ε
  · obtain ⟨s₀, hs₀, h_step_hyp_4958, h_eq_hyp_66, val_fld_4128, h_step_hyp_51426⟩ := hex
    have h_ne_zero_hyp_1890 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_eq_hyp_66 / s₀, idealDef_236 (h_eq_hyp_66 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealDef_236 (h_eq_hyp_66 / (s₀ : F)) := by
        change IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_eq_hyp_66 / s₀))
        rwa [mul_div_cancel₀ _ h_ne_zero_hyp_1890]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_lt_hyp_96 ⟨η, hη, h_sum_le_hyp_80⟩
      have h_eq_hyp_322 : (s : F) * h_eq_hyp_66 = (s₀ : F) * η := by
        by_contra coeff_ne_zero_of_val_lem
        have hd : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * h_eq_hyp_66 - (s₀ : F) * η) :=
          matrix_linear_prop_lem_1506 (matrix_linear_prop_lem_2564 val_fld_4128 s) (matrix_linear_prop_lem_2564 hη s₀)
        have hrw : (s : F) * h_eq_hyp_66 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_eq_hyp_66) := by ring
        have h_step_hyp_47216 : house ((s : F) * h_eq_hyp_66 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_eq_hyp_66)) := matrix_linear_le_lem_2126 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_eq_hyp_66) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_step_hyp_4958 h_sum_le_hyp_80 (house_nonneg _) hR)
                  (mul_le_mul h_lt_hyp_96 h_step_hyp_51426 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_eq_hyp_6070 := polynomial_rings_le_of_mvpoly_poly_lem_152 F _ hd (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_eq_hyp_66 / s₀) = η := by
        rw [mul_div_assoc', h_eq_hyp_322, mul_div_cancel_left₀ _ h_ne_zero_hyp_1890]
      refine ⟨?_, ?_⟩
      · change IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * (h_eq_hyp_66 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact h_sum_le_hyp_80
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact matrix_linear_eq_lem_6126
    · rintro s h_lt_hyp_96 ⟨η, hη, h_sum_le_hyp_80⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, h_lt_hyp_96, η, hη, h_sum_le_hyp_80⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module nonZeroDivisors

private lemma ideal_mem_lem_160 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩

private lemma discr_abs_le_lem_2 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x) (hx0 : x ≠ 0) :
    1 ≤ |Algebra.norm ℚ x| * ((discr F).natAbs : ℚ) := by
  set 𝔡 := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have h_ne_zero_hyp_392 : 𝔡 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 𝔡⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hD, ← mul_inv_cancel₀ h_ne_zero_hyp_392]
    gcongr
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr (ideal_mem_lem_160 hx)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, eq_comm, mul_eq_zero,
      FractionalIdeal.spanSingleton_eq_zero_iff, FractionalIdeal.coeIdeal_eq_zero] at matrix_eq_zero_lem_168
    exact matrix_eq_zero_lem_168.elim hx0 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hnorm := congrArg FractionalIdeal.absNorm matrix_eq_zero_lem_168
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)] at hnorm
  rw [← hnorm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero h_lt_hyp_1466⟩)

private lemma finrank_abs_le_lem_6 {F : Type} [Field F] [NumberField F] (x : F) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  calc ‖Algebra.norm ℚ x‖ ≤ ‖σ x‖ * house x ^ (finrank ℚ F - 1) := h
    _ ≤ house x * house x ^ (finrank ℚ F - 1) := by
        gcongr
        · exact pow_nonneg (house_nonneg x) _
        · exact norm_embedding_le_house x σ
    _ = house x ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem finrank_lt_lem_58 : ExpStruct34 := by
  intro F _ _ x hx hx0
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| * |(discr F : ℝ)| := by
    have := discr_abs_le_lem_2 hx hx0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  have deriv_coeff_nat_deg_le_lem_6 : |(discr F : ℝ)|⁻¹ ≤ house x ^ finrank ℚ F :=
    ((inv_le_iff_one_le_mul₀ hD).mpr h1).trans (finrank_abs_le_lem_6 x)
  have hh : 0 < house x := by
    rcases (house_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow finrank_pos.ne'] at deriv_coeff_nat_deg_le_lem_6
      exact absurd deriv_coeff_nat_deg_le_lem_6 (not_le.mpr (inv_pos.mpr hD))
  have diff_on_diff_exists_lem_8 := Real.log_le_log (inv_pos.mpr hD) deriv_coeff_nat_deg_le_lem_6
  rw [Real.log_inv, Real.log_pow] at diff_on_diff_exists_lem_8
  rw [← Real.exp_log hh, Real.exp_le_exp, discrFinrankLogDef_4, ← neg_div, div_le_iff₀ hd]
  linarith

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm

open Matrix Submodule
open scoped InnerProductSpace

private lemma sum_eq_of_euclid_lem {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma matrix_linear_mem_lem_1606 {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

private lemma matrix_linear_prop_of_matrix_abs_lem_4 (hD : IsMatrixSumExistsPred4) (hR : IsMatrixSumExistsPred10)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (h_step_hyp_49306 : ∀ i, M.mulVec (b i) = 0)
    (h_step_hyp_47588 : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (h_step_hyp_29220 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (h_sum_hyp_218 : IsSubmoduleExistsPred112 (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (h_step_hyp_47216 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := h_sum_hyp_218 _ (matrix_linear_mem_lem_1606 b k (h_step_hyp_47588 k hk))
    exact ⟨m, by rw [← hm, sum_eq_of_euclid_lem]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (h_step_hyp_49306 i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have h_step_hyp_7524 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_step_hyp_29220 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ h_step_hyp_7524
  have h_ne_zero_hyp_416 := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans h_step_hyp_47216.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [sum_eq_of_euclid_lem, hξ (b i) (h_step_hyp_49306 i)]
    have h := h_ne_zero_hyp_416 (b i) (h_step_hyp_49306 i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have h_step_hyp_19990 : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 h_step_hyp_19990

theorem matrix_linear_eq_lem_12156 : IsMatrixLinearEqPred398 := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, h_step_hyp_49306, h_step_hyp_47588, h_step_hyp_29220⟩ := hB d N M
  set card_ne_zero_lem_14 : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with h_eq_hyp_6258
  have h_lin_indep_hyp_36 : LinearIndependent ℝ card_ne_zero_lem_14 :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range card_ne_zero_lem_14), y ≠ 0 →
      IsSubmoduleExistsPred112 (span ℤ (Set.range card_ne_zero_lem_14)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 h_sum_hyp_218
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (matrix_linear_prop_of_matrix_abs_lem_4 hD hR M b h_step_hyp_49306 h_step_hyp_47588 h_step_hyp_29220 ε H y hy h_sum_hyp_218 (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range card_ne_zero_lem_14) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_step_hyp_29220 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [h_eq_hyp_6258, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := norm_exists_of_lin_indep_lem card_ne_zero_lem_14 h_lin_indep_hyp_36 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using h_lin_indep_hyp_36.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, h_step_hyp_49306 i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [h_eq_hyp_6258, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have h_le_hyp_14842 : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm

open Matrix

theorem sum_eq_of_lin_indep_matrix_lem {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) :
    ∃ (r : ℕ) (w : Fin r → Fin N → ℤ) (ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)),
      LinearIndependent ℝ (fun l i => ((M.mulVec (w l)) i : ℝ)) ∧
      (∀ z, M.mulVec (ρ z) = 0) ∧ (∀ k, M.mulVec k = 0 → ρ k = k) ∧
      ∀ z, ∃ a : Fin r → ℤ, z = ρ z + ∑ l, a l • w l := by
  classical
  let f : (Fin N → ℤ) →ₗ[ℤ] (Fin d → ℤ) := M.mulVecLin
  obtain ⟨r, U⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (LinearMap.range f)
  choose w hw using fun l => LinearMap.mem_range.1 (U l).2
  let ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) := LinearMap.id -
    Fintype.linearCombination ℤ w ∘ₗ U.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hρ : ∀ z, ρ z = z - ∑ l, U.equivFun (f.rangeRestrict z) l • w l := by
    intro z
    simp only [ρ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Fintype.linearCombination_apply]
  refine ⟨r, w, ρ, ?_, fun z => ?_, fun k hk => ?_, fun z => ⟨_, (sub_add_cancel z _).symm.trans
    (congrArg (· + _) (hρ z).symm)⟩⟩
  · have hU : LinearIndependent ℤ (fun l => ((U l : LinearMap.range f) : Fin d → ℤ)) :=
      U.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hU
    convert h using 1
    funext l i
    simp [← hw l, f]
  · have h := U.sum_equivFun (f.rangeRestrict z)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    change f (ρ z) = 0
    rw [hρ, map_sub, map_sum]
    simp only [map_zsmul, hw]
    rw [h']
    exact sub_self _
  · have h0 : f.rangeRestrict k = 0 := Subtype.ext hk
    rw [hρ, h0]
    simp

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm

open Matrix

theorem matrix_linear_eq_lem_13858 : IsLinIndepSubmoduleMatrixExistsPred := by
  classical
  intro d N M
  obtain ⟨r, w, ρ, hwi, h_step_hyp_22572, -, h_exists_hyp_268⟩ := sum_eq_of_lin_indep_matrix_lem M
  let K : Submodule ℤ (Fin N → ℤ) := LinearMap.ker M.mulVecLin
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) K
  set bv : Fin n → Fin N → ℤ := fun i => (B i : Fin N → ℤ) with hbv
  have hBK : ∀ i, M.mulVec (bv i) = 0 := fun i => LinearMap.mem_ker.1 (B i).2
  have h_step_hyp_22224 : ∀ k : Fin N → ℤ, M.mulVec k = 0 →
      ∃ c : Fin n → ℤ, ∑ i, c i • bv i = k := by
    intro k hk
    refine ⟨B.equivFun ⟨k, LinearMap.mem_ker.2 hk⟩, ?_⟩
    have h := congrArg Subtype.val (B.sum_equivFun ⟨k, LinearMap.mem_ker.2 hk⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  refine ⟨n, bv, ?_, hBK, fun k hk => ?_, fun x hx => ?_⟩
  · have hB : LinearIndependent ℤ bv :=
      B.linearIndependent.map' K.subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hB
    convert h using 1
    funext i j
    simp
  · obtain ⟨c, hc⟩ := h_step_hyp_22224 k hk
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, hc⟩
  · have hunit : ∀ j, ∃ (c : Fin n → ℤ) (a : Fin r → ℤ), ∀ m,
        (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) =
          ∑ i, (c i : ℝ) * (bv i m : ℝ) + ∑ l, (a l : ℝ) * (w l m : ℝ) := by
      intro j
      obtain ⟨a, ha⟩ := h_exists_hyp_268 (Pi.single j 1)
      obtain ⟨c, hc⟩ := h_step_hyp_22224 _ (h_step_hyp_22572 (Pi.single j 1))
      refine ⟨c, a, fun m => ?_⟩
      have h := congrFun ha m
      rw [← hc] at h
      rw [h]
      simp [Finset.sum_apply]
    choose c a hca using hunit
    set α : Fin n → ℝ := fun i => ∑ j, x j * c j i with hα
    set β : Fin r → ℝ := fun l => ∑ j, x j * a j l with h_step_hyp_31898
    have hx' : ∀ m, x m = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
      intro m
      calc x m = ∑ j, x j * (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) := by
            simp [Pi.single_apply]
        _ = ∑ j, x j * (∑ i, (c j i : ℝ) * (bv i m : ℝ) + ∑ l, (a j l : ℝ) * (w l m : ℝ)) := by
            simp_rw [hca]
        _ = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
            simp only [hα, h_step_hyp_31898, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> rw [Finset.sum_comm] <;>
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hβ : β = 0 := by
      have h0 : ∑ l, β l • (fun p => ((M.mulVec (w l)) p : ℝ)) = 0 := by
        funext p
        have h_eq_hyp_7758 : ∀ i, ∑ m, (M p m : ℝ) * (bv i m : ℝ) = 0 := by
          intro i
          have h := congrFun (hBK i) p
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
          exact_mod_cast h
        have hxp := hx p
        simp_rw [hx', mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hxp
        rw [Finset.sum_comm] at hxp
        have h1 : ∑ i, ∑ m, (M p m : ℝ) * (α i * (bv i m : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← mul_zero (α i), ← h_eq_hyp_7758 i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, Finset.sum_comm] at hxp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [← hxp]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact funext (Fintype.linearIndependent_iff.1 hwi β h0)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨α, ?_⟩
    funext m
    rw [hx' m, hβ]
    simp [Finset.sum_apply]

end Arithmetic2.AllDegreesForm
