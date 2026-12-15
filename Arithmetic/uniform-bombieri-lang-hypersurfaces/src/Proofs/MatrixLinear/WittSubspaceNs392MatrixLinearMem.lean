import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial
noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem matrix_linear_mem_of_prime_lem_12 {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ submoduleDef_190 p K m v e g) (hg : g' ≤ g) : P ∈ submoduleDef_190 p K m v e g' := by
  refine witt_subspace_iff_lem_34.2 fun I => ?_
  have h1 := witt_subspace_iff_lem_34.1 hP I
  rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at h1 ⊢
  intro a ha
  have h2 := h1 ha
  simp only [Set.mem_ofPred_eq] at h2 ⊢
  linarith

private theorem matrix_linear_mem_lem_2200 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ} (hg : g ≤ 0) :
    P ∈ submoduleDef_190 p K m v e g := by
  refine witt_subspace_iff_lem_34.2 fun I => ?_
  rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff]
  intro a _
  have h0 : 0 ≤ ((e : ℝ) + m + 1) * deg_ne_lem p 1 I :=
    mul_nonneg (by positivity) (witt_subspace_le_lem_98 (fun _ => zero_le_one) I)
  have h1 : 0 ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := by positivity
  simp only [Set.mem_ofPred_eq]
  linarith

private theorem mvpoly_poly_supp_eq_zero_lem_32 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) ∈ IsSubmoduleAbsLePred p _ K ω γ := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [deg_ne_lem] using hγ

private theorem submodule_le_lem_196 {l : ℕ} (hl : l < 3) (k : ℕ) : WittSubspaceNs70.IsArtinGaloisPropPred28 4 l k (wittMvpolyPolyDef_88 l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, witt_subspace_iff_lem_44.2 ⟨fun i => mvpoly_poly_supp_eq_zero_lem_32 (by positivity), fun v e he _ =>
    matrix_linear_mem_lem_2200 _ ?_⟩, 1, mvpoly_poly_supp_eq_zero_lem_32 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 matrix_linear_eq_zero_lem_1192) (sub_nonneg.2 hl')]

theorem polynomial_rings_eq_lem_5310 : IsDetEqPred := by
  intro exp_eventually_lem_18 aux elim l
  by_cases hl : l < 3
  · exact submodule_le_lem_196 hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have hcd : wittSubspaceDef_748 (h + 3) = 2 ^ h := by simp [wittSubspaceDef_748]
  intro p _ K _ _ _ r hr hκ
  unfold wittMvpolyPolyDef_88 at hκ
  rw [hcd] at hκ ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (2 ^ h + 1) ^ 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h_le_hyp_8344 : 5 ≤ t := by rw [ht]; nlinarith
  have h_card_lt_hyp := exp_eventually_lem_18 h t h_le_hyp_8344
  have hT : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, h_step_hyp_5184⟩ := aux p K (2 ^ h) _ _ _ _ hT hm1 (by omega) h_card_lt_hyp
  have hN : 8 * t * (h + 3) + 17 * t = coreArithmeticDef_1962 (h + 3) := by
    rw [coreArithmeticDef_1962, hcd, ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, core_arithmetic_eq_zero_lem_46, hf, hδ, hI⟩ := elim p K 2 (2 ^ h) (coreArithmeticDef_1962 (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold coreArithmeticDef_1962; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, core_arithmetic_eq_zero_lem_46, hf, hδ, Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hPN (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos _) hf) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, witt_subspace_iff_lem_44.2 ⟨fun j => ?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩, A, hA, rfl⟩
  · have h1 := witt_subspace_mem_lem_516 I (hPdeg j)
    have h0 : 0 ≤ deg_ne_lem p (wittSubspaceDef_564 {j}) I := witt_subspace_le_lem_98 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num) I
    refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h1 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)
    refine matrix_linear_mem_of_prime_lem_12 (witt_subspace_mem_lem_396 (h_step_hyp_5184 v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) = ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have h_eq_hyp_7790 : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hm1
    have core_arithmetic_exists_lem_828 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
    have hd : deg_ne_lem p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      have h2 := hIc
      push_cast at h2 ⊢
      linarith
    have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, h_eq_hyp_7790]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have linear_recurrence_eq_lem_486 : ((e : ℝ) + x + 1) * deg_ne_lem p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) core_arithmetic_exists_lem_828 (by positivity)
    have linear_recurrence_eq_lem_500 : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    linarith

end Arithmetic2.WittSubspaceNs392
