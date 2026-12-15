module
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsStruct172

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private lemma log_height_le_lem_118 {F : Type} [Field F] [NumberField F] (a b : F) :
    logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv, ← logHeight₁_inv b]
  exact logHeight₁_mul_le a b⁻¹

private lemma log_height_finrank_log_le_lem_16 {F : Type} [Field F] [NumberField F] (a : F) :
    logHeight₁ (1 + a) ≤ logHeight₁ a + finrank ℚ F * Real.log 2 := by
  have h := logHeight₁_add_le (1 : F) a
  rw [logHeight₁_one, totalWeight_eq_finrank F] at h
  linarith

private lemma log_height_sum_le_lem_10 {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι)
    (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l) :
    ∑ i, logHeight₁ (x i) ≤ logHeight₁ (x h_step_hyp_11416) + ∑ l, logHeight₁ (z l) := by
  classical
  have hu : (Finset.univ : Finset ι) =
      Finset.univ.image (fun o : Option (Fin (r + 1)) => o.elim h_step_hyp_11416 wittSubspaceDef_1026) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_image, true_iff]
    rcases hcov i with rfl | ⟨l, rfl⟩
    · exact ⟨none, by simp⟩
    · exact ⟨some l, by simp⟩
  rw [hu]
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => zero_le_logHeight₁ _)).trans ?_
  simp [Fintype.sum_option, hxc]

theorem log_height_finrank_sum_le_lem_8 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [NumberField F] {r m : ℕ} (T : Finset ι) (x : ι → F) (z : Fin (r + 1) → F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l) (hr : r + 1 ≤ m) :
    ∑ j, logHeight₁ (absAbsDef_6 T x z j) ≤
      5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (x h_step_hyp_11416) + m ^ 2 * finrank ℚ F := by
  have hx := log_height_sum_le_lem_10 x z wittSubspaceDef_1026 h_step_hyp_11416 hxc hcov
  set S := ∑ l, logHeight₁ (z l) with hS
  set d : ℝ := (finrank ℚ F : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have hsplit : ∑ j, logHeight₁ (absAbsDef_6 T x z j) = ∑ i, logHeight₁ (x i) +
      ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, absAbsDef_6]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T) (fun i => logHeight₁ (x i)),
      add_assoc]
    convert rfl
  have h_step_hyp_18170 : ∀ b l, logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b) ≤
      2 * logHeight₁ (z l) + 2 * logHeight₁ (z b) + d * Real.log 2 := by
    intro b l
    have h1 := log_height_finrank_log_le_lem_16 (z l / z b)
    have h2 := log_height_le_lem_118 (z l) (z b)
    linarith
  have h_sum_hyp_72 : ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) ≤
      4 * (r + 1) * S + (r + 1) ^ 2 * d * Real.log 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => h_step_hyp_18170 b l).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hS]
    push_cast
    ring
  have hm : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_log_le_hyp_998 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : 4 * ((r : ℝ) + 1) * S ≤ 4 * m * S := by gcongr
  have h2 : S ≤ m * S := le_mul_of_one_le_left hS0 (by linarith)
  have h3 : ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ m ^ 2 * d :=
    calc ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ ((r : ℝ) + 1) ^ 2 * d * 1 := by gcongr
      _ ≤ m ^ 2 * d := by rw [mul_one]; gcongr
  rw [hsplit]
  linarith

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
