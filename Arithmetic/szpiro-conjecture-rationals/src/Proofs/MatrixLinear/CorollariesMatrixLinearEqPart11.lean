module
public import Proofs.MatrixLinear.CorollariesMatrixDet32

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma matrix_linear_eq_lem_10532 (a b d : ℝ) (matrix_det_le_of_cont_lem : 0 ≤ a * d) (c : ℂ) :
    σ (matrixDetDef_32 a b d) c = c := by
  unfold matrixDetDef_32
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne matrix_det_le_of_cont_lem (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma matrix_linear_eq_lem_6922 (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma matrix_linear_eq_lem_5286 (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    sumDef_366 M h l g (G + H) = sumDef_366 M h l g G + sumDef_366 M h l g H := by
  unfold sumDef_366
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma matrix_linear_eq_zero_lem_386 (M h l : ℕ) (g : SL(2, ℤ)) : sumDef_366 M h l g 0 = 0 := by
  unfold sumDef_366
  simp [SlashAction.zero_slash]

private lemma matrix_linear_eq_lem_828 (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    sumDef_366 M h l g (c • G) = c • sumDef_366 M h l g G := by
  unfold sumDef_366
  have h1 : ∀ j : ℕ, σ (matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    matrix_linear_eq_lem_10532 _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * matrixDetDef_32 l 0 1) c = c := by
    rw [σ_mul, matrix_linear_eq_lem_10532 _ _ _ (by positivity), matrix_linear_eq_lem_6922]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma sum_mem_lem_130 {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    sumDef_366 M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, sumDef_366 M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_386]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matrix_linear_eq_lem_5286, ih]

private lemma matrix_linear_eq_lem_9366 {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    sumDef_366 M h l g F = sumDef_366 M h l 1 F := by
  unfold sumDef_366
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma matrix_linear_mem_lem_2672 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma has_sum_coeff_prop_lem_8 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma matrix_linear_eq_of_prime_lem_52 (h_computable_hyp_72 : IsHasSumPrimeDvdPred) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : CoreArithmeticNs2810 f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    sumDef_366 M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using has_sum_coeff_prop_lem_8 f τ
  funext τ
  refine (h_computable_hyp_72.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma matrix_linear_eq_lem_9338 (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma matrix_linear_eq_lem_1998 (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma matrix_abs_exists_lem_8 (n k : ℕ) : matrixDetDef_74 n ^ k = matrixDetDef_74 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDetDef_74]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [matrixDetDef_74, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma matrix_linear_exists_lem_414 (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma matrix_linear_exists_lem_522 {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((matrixDetDef_74 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have diff_det_eq_of_matrix_lem_6 : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, diff_det_eq_of_matrix_lem_6⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrix_linear_eq_lem_9338, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [matrixDetDef_74, hM, hγ] <;> field_simp <;> ring

private lemma matrix_linear_dvd_lem_54 {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma matrix_linear_dvd_lem_42 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have h_coeff_eq_hyp_48 : (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((matrixDetDef_74 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← matrix_linear_eq_lem_1998, matrix_abs_exists_lem_8]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have h_step_hyp_40394 : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨h_step_hyp_4932, h_tendsto_hyp_62, h_step_hyp_19722⟩ := matrix_linear_exists_lem_414 M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, h_step_hyp_40394, ← h_step_hyp_19722,
        matrix_linear_dvd_lem_54 hF h_tendsto_hyp_62, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, h_step_hyp_29266⟩ := matrix_linear_exists_lem_522 hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, h_coeff_eq_hyp_48, ← h_step_hyp_29266,
        mul_assoc, matrix_linear_dvd_lem_54 hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma matrix_linear_dvd_of_zmod_lem_4 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [matrix_linear_dvd_lem_42 hh hM hF N K, matrix_linear_dvd_lem_42 hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma matrix_linear_eq_lem_4006 (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma matrix_linear_eq_lem_11936 (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← matrix_linear_eq_lem_1998, σ_mul, matrix_linear_eq_lem_6922]
  simp [σ, Matrix.det_fin_two]

theorem matrix_linear_eq_lem_2258 : IsMatrixLinearEqPred1274 := by
  intro h_computable_hyp_72 h_step_hyp_16870 h_step_hyp_6654 formHeight a M h l _ e t hM h_log_height_eq_hyp_6 h_step_hyp_24042 hl hlh hrec n
  obtain ⟨f, hf⟩ := h_step_hyp_24042
  have hh : h ≠ 0 := NeZero.ne h
  have h_log_height_hyp : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans h_log_height_eq_hyp_6
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set IsSubmoduleAbsExistsPred58 : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have h_coprime_zmod_eq_hyp : (IsSubmoduleAbsExistsPred58 : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((IsSubmoduleAbsExistsPred58⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have h_zmod_eq_hyp_10 : (l' : ZMod h) = ((IsSubmoduleAbsExistsPred58⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h_zmod_eq_hyp_10, ← h_coprime_zmod_eq_hyp, Units.mul_inv]
  obtain ⟨g, hg, h_step_hyp_8726⟩ := h_step_hyp_16870 M h l l' hM h_log_height_eq_hyp_6 hl hlh hll'
  have hF := matrix_linear_mem_lem_2672 f
  have h_le_hyp_352 : sumDef_366 M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (matrix_linear_eq_lem_9366 hg hF).trans (matrix_linear_eq_of_prime_lem_52 h_computable_hyp_72 a f hf hl hlh hrec)
  have core_arithmetic_exists_lem_630 : ∀ j k : ZMod h, sumDef_366 M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * IsSubmoduleAbsExistsPred58).val *
        (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ (k * ((IsSubmoduleAbsExistsPred58⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [h_step_hyp_8726 f hF, h_le_hyp_352, ModularForm.smul_slash, matrix_linear_eq_lem_11936]
    congr 1
    refine matrix_linear_dvd_of_zmod_lem_4 hh h_log_height_hyp hF ?_ ?_
    · push_cast
      simp [h_coprime_zmod_eq_hyp]
    · push_cast
      simp [h_zmod_eq_hyp_10]
  have htp : sumZmodZmodDef_8 a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (matrixDetDef_74 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold sumZmodZmodDef_8
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_step_hyp_6654 M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, matrix_linear_eq_lem_1998, SlashAction.slash_mul, matrix_linear_eq_lem_4006]
  have hT : sumDef_366 M h l g (sumZmodZmodDef_8 a M h t) = (e : ℂ) • sumZmodZmodDef_8 a M h t := by
    rw [htp]
    simp only [sum_mem_lem_130, matrix_linear_eq_lem_828, core_arithmetic_exists_lem_630, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft IsSubmoduleAbsExistsPred58⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight IsSubmoduleAbsExistsPred58⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight IsSubmoduleAbsExistsPred58) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((IsSubmoduleAbsExistsPred58⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((IsSubmoduleAbsExistsPred58⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * IsSubmoduleAbsExistsPred58.mul_inv
    have e2 : -(j * (IsSubmoduleAbsExistsPred58 : ZMod h) * ((IsSubmoduleAbsExistsPred58⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * IsSubmoduleAbsExistsPred58.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (formHeight a M h hM h_log_height_eq_hyp_6 ⟨f, hf⟩).2 t
  have h_matrix_eq_hyp : ∀ γ ∈ Gamma0 M, sumZmodZmodDef_8 a M h t ∣[(2 : ℤ)] γ = sumZmodZmodDef_8 a M h t := by
    rw [← hG]
    exact matrix_linear_mem_lem_2672 G
  have val_fld_5822 : sumDef_366 M h l 1 (sumZmodZmodDef_8 a M h t) = (e : ℂ) • sumZmodZmodDef_8 a M h t :=
    (matrix_linear_eq_lem_9366 hg h_matrix_eq_hyp).symm.trans hT
  have h_sum_hyp_50 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (sumZmodZmodDef_8 a M h t τ) := by
    intro τ
    have := has_sum_coeff_prop_lem_8 G τ
    rwa [hG] at this
  have h1 := h_computable_hyp_72.1 M h l _ (fun m ↦ (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff m) hl hlh h_sum_hyp_50
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (sumDef_366 M h l 1 (sumZmodZmodDef_8 a M h t) τ) := by
    intro τ
    rw [val_fld_5822]
    simpa [mul_assoc] using (h_sum_hyp_50 τ).mul_left (e : ℂ)
  have hcd := congrFun (h_computable_hyp_72.2 _ _ _ h1 h2) n
  linear_combination hcd

end Corollaries
