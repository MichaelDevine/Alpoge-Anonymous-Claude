module
public import Proofs.AbelianHeights.LogHeightFinrankPart4
public import Proofs.WittSubspace.Subspace2LogExpSqrt
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open Arithmetic2.Roth.Subspace2 (kappa32 witt_subspace_eq_lem_2674)

variable {L : Type} [Field L] [NumberField L]

private def infPlaceInfPlaceDef (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def infPlaceDef_46 (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((infPlaceInfPlaceDef w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def IsInfPlaceFinrankLePred (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then infPlaceDef_46 R (mk φ) else conj (infPlaceDef_46 R (mk φ))

private lemma finrank_le_of_inf_place_lem_2 (w : InfinitePlace L) :
    (infPlaceInfPlaceDef w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : infPlaceInfPlaceDef w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma witt_subspace_eq_of_inf_place_lem_8 (R : ℝ) (w : InfinitePlace L) :
    (infPlaceDef_46 R w).re = R * infPlaceInfPlaceDef w := by
  unfold infPlaceDef_46
  split_ifs <;> simp

private lemma witt_subspace_eq_zero_of_inf_place_lem (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (infPlaceDef_46 R w).im = 0 := by
  unfold infPlaceDef_46
  simp [hw]

private lemma witt_subspace_eq_of_inf_place_lem_20 (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (infPlaceDef_46 R w).im = R := by
  unfold infPlaceDef_46
  simp [hw]

open Classical in
private lemma finrank_norm_le_of_inf_place_lem_2 {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖infPlaceDef_46 R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(infPlaceInfPlaceDef w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (infPlaceInfPlaceDef w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold infPlaceDef_46
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (finrank_le_of_inf_place_lem_2 w)) hR

private lemma witt_subspace_eq_lem_2662 (R : ℝ) (φ : L →+* ℂ) :
    (IsInfPlaceFinrankLePred R φ).re = R * infPlaceInfPlaceDef (mk φ) := by
  unfold IsInfPlaceFinrankLePred
  split_ifs <;> simp [witt_subspace_eq_of_inf_place_lem_8]

private lemma finrank_norm_le_lem_8 {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖IsInfPlaceFinrankLePred R φ‖ ≤ R * finrank ℚ L := by
  unfold IsInfPlaceFinrankLePred
  split_ifs
  · exact finrank_norm_le_of_inf_place_lem_2 hR _
  · rw [Complex.norm_conj]
    exact finrank_norm_le_of_inf_place_lem_2 hR _

private lemma norm_le_of_inf_place_lem_10 {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖infPlaceDef_46 R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖IsInfPlaceFinrankLePred R φ - φ a‖ ≤ ρ := by
  unfold IsInfPlaceFinrankLePred
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have matrix_linear_eq_zero_lem_1192 : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [matrix_linear_eq_zero_lem_1192, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma norm_le_lem_1008 {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma abs_le_lem_498 {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma norm_le_lem_408 {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖IsInfPlaceFinrankLePred R φ - IsInfPlaceFinrankLePred R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have core_arithmetic_eq_of_has_deriv_lem := witt_subspace_eq_of_inf_place_lem_20 R hnr
    unfold IsInfPlaceFinrankLePred
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have coeff_ne_zero_of_val_lem : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact norm_le_lem_1008 hR core_arithmetic_eq_of_has_deriv_lem
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have coeff_ne_zero_of_val_lem : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact norm_le_lem_1008 hR core_arithmetic_eq_of_has_deriv_lem
  · have hk : infPlaceInfPlaceDef (mk φ) ≠ infPlaceInfPlaceDef (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have core_arithmetic_eq_of_has_deriv_lem_2 : (IsInfPlaceFinrankLePred R φ - IsInfPlaceFinrankLePred R ψ).re =
        R * ((infPlaceInfPlaceDef (mk φ) : ℝ) - infPlaceInfPlaceDef (mk ψ)) := by
      rw [Complex.sub_re, witt_subspace_eq_lem_2662, witt_subspace_eq_lem_2662]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(infPlaceInfPlaceDef (mk φ) : ℝ) - infPlaceInfPlaceDef (mk ψ)| :=
        mul_le_mul_of_nonneg_left (abs_le_lem_498 hk) hR
      _ = |(IsInfPlaceFinrankLePred R φ - IsInfPlaceFinrankLePred R ψ).re| := by
        rw [core_arithmetic_eq_of_has_deriv_lem_2, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem finrank_computable_le_lem_2 : IsComputableExistsPred48 := by
  refine ⟨fun N => kappa32 N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ h_le_hyp_7720 L _ _ h_lt_hyp_1648 H hH
  have hL : finrank ℚ L ≤ N := h_lt_hyp_1648.trans h_le_hyp_7720
  have hF : (((kappa32 N + N + 3 : ℕ)) : ℝ) = (kappa32 N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (kappa32 N : ℝ) + N + 3 with h_step_hyp_33144
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (kappa32 n : ℝ) ≤ kappa32 N := by
    unfold kappa32
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have h_le_hyp_1804 : (0 : ℝ) ≤ kappa32 N := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have val_fld_5594 : 3 ≤ C := by rw [h_step_hyp_33144]; linarith
  have hsplit : C * (x + 1) = (kappa32 N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [h_step_hyp_33144]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (kappa32 n : ℝ) * (1 + x) ≤
      (kappa32 N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have h_le_hyp_768 : 3 ≤ H := by
    have := mul_nonneg h_le_hyp_1804 (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have h_step_hyp_14068 : 0 ≤ R := (Real.exp_pos H).le
  have h_lt_hyp_346 : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := witt_subspace_eq_lem_2674 n L rfl
    (infPlaceDef_46 R) (fun w hw => witt_subspace_eq_zero_of_inf_place_lem R hw)
  set ρ := Real.exp ((kappa32 n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have h_log_le_hyp_508 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have matrix_linear_eq_lem_5150 : 4 * ρ = Real.exp (Real.log 4 + (kappa32 n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [matrix_linear_eq_lem_5150]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_eq_hyp_3334 := norm_le_of_inf_place_lem_10 hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := norm_le_lem_408 h_step_hyp_14068 h
    have h2 := h_eq_hyp_3334 φ
    have h3 := h_eq_hyp_3334 ψ
    have e : IsInfPlaceFinrankLePred R φ - IsInfPlaceFinrankLePred R ψ =
        (IsInfPlaceFinrankLePred R φ - φ a) - (IsInfPlaceFinrankLePred R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((IsInfPlaceFinrankLePred R φ - φ a) - (IsInfPlaceFinrankLePred R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (IsInfPlaceFinrankLePred R φ - φ a) (IsInfPlaceFinrankLePred R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := finrank_norm_le_lem_8 h_step_hyp_14068 φ
    have h2 := h_eq_hyp_3334 φ
    have h3 : ‖φ a‖ ≤ ‖IsInfPlaceFinrankLePred R φ‖ + ‖IsInfPlaceFinrankLePred R φ - φ a‖ := by
      have := norm_sub_le (IsInfPlaceFinrankLePred R φ) (IsInfPlaceFinrankLePred R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd h_step_hyp_14068
    have core_arithmetic_eq_lem_23628 : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 h_step_hyp_14068
    rw [Real.exp_add]
    linarith
  have h_step_hyp_59062 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have h_le_hyp_2630 : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have abs_sum_le_lem_246 : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg abs_sum_le_lem_246]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact h_step_hyp_59062 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra coeff_ne_zero_of_val_lem
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => coeff_ne_zero_of_val_lem (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => h_step_hyp_59062 φ, fun φ ψ h => ?_, h_le_hyp_2630⟩
  have h := hsep φ ψ h
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log h_lt_hyp_346 h

end Arithmetic2.AbelianHeights
