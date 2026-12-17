module
public import Proofs.Matrix.MatrixZmodPrime29

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma eq_of_complex_lem_815 (a b d : ℝ) (aux_sym_5150 : 0 ≤ a * d) (c : ℂ) :
    σ (matrixDef_103 a b d) c = c := by
  unfold matrixDef_103
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne aux_sym_5150 (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma eq_of_complex_lem_524 (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma eq_of_complex_lem_409 (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    complexFinsetSumDef_5 M h l g (G + H) = complexFinsetSumDef_5 M h l g G + complexFinsetSumDef_5 M h l g H := by
  unfold complexFinsetSumDef_5
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma aux_eq_zero_lem_544 (M h l : ℕ) (g : SL(2, ℤ)) : complexFinsetSumDef_5 M h l g 0 = 0 := by
  unfold complexFinsetSumDef_5
  simp [SlashAction.zero_slash]

private lemma eq_of_complex_lem_66 (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    complexFinsetSumDef_5 M h l g (c • G) = c • complexFinsetSumDef_5 M h l g G := by
  unfold complexFinsetSumDef_5
  have h1 : ∀ j : ℕ, σ (matrixDef_103 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    eq_of_complex_lem_815 _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * matrixDef_103 l 0 1) c = c := by
    rw [σ_mul, eq_of_complex_lem_815 _ _ _ (by positivity), eq_of_complex_lem_524]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma sum_eq_of_complex_finset_lem {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    complexFinsetSumDef_5 M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, complexFinsetSumDef_5 M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_544]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_complex_lem_409, ih]

private lemma eq_of_complex_lem_735 {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    complexFinsetSumDef_5 M h l g F = complexFinsetSumDef_5 M h l 1 F := by
  unfold complexFinsetSumDef_5
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma complex_eq_lem_719 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma complex_coeff_lem_4 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma complex_eq_of_prime_lem_9 (h_step_40647 : primeComplexDef_3) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : AuxNs4803 f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    complexFinsetSumDef_5 M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using complex_coeff_lem_4 f τ
  funext τ
  refine (h_step_40647.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma aux_eq_lem_10972 (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma aux_eq_lem_2481 (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma aux_eq_lem_8443 (n k : ℕ) : aux_sym_9510 n ^ k = aux_sym_9510 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aux_sym_9510]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [aux_sym_9510, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma aux_eq_lem_4583 (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma aux_mem_lem_946 {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((aux_sym_9510 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have aux_sym_6395 : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, aux_sym_6395⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, aux_eq_lem_10972, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [aux_sym_9510, hM, hγ] <;> field_simp <;> ring

private lemma eq_of_complex_lem_636 {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma of_complex_lem_380 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have h_step_45126 : (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((aux_sym_9510 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← aux_eq_lem_2481, aux_eq_lem_8443]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have h_step_35656 : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨h_step_4340, h_step_24948, h_step_17461⟩ := aux_eq_lem_4583 M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, h_step_35656, ← h_step_17461,
        eq_of_complex_lem_636 hF h_step_24948, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, h_step_25849⟩ := aux_mem_lem_946 hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, h_step_45126, ← h_step_25849,
        mul_assoc, eq_of_complex_lem_636 hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma of_zmod_complex_lem_4 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [of_complex_lem_380 hh hM hF N K, of_complex_lem_380 hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma aux_eq_lem_4798 (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma eq_of_complex_lem_961 (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← aux_eq_lem_2481, σ_mul, eq_of_complex_lem_524]
  simp [σ, Matrix.det_fin_two]

theorem aux_lem_5345 : auxDef_9199 := by
  intro h_step_40647 h_step_14868 h_step_5812 aux_sym_9179 a M h l _ e t hM h_step_18574 h_step_21305 hl hlh hrec n
  obtain ⟨f, hf⟩ := h_step_21305
  have hh : h ≠ 0 := NeZero.ne h
  have h_step_269 : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans h_step_18574
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set aux_sym_6587 : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have h_step_30157 : (aux_sym_6587 : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((aux_sym_6587⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have h_step_8721 : (l' : ZMod h) = ((aux_sym_6587⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h_step_8721, ← h_step_30157, Units.mul_inv]
  obtain ⟨g, hg, h_step_7668⟩ := h_step_14868 M h l l' hM h_step_18574 hl hlh hll'
  have hF := complex_eq_lem_719 f
  have h_step_1233 : complexFinsetSumDef_5 M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (eq_of_complex_lem_735 hg hF).trans (complex_eq_of_prime_lem_9 h_step_40647 a f hf hl hlh hrec)
  have aux_sym_5024 : ∀ j k : ZMod h, complexFinsetSumDef_5 M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * aux_sym_6587).val *
        (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ (k * ((aux_sym_6587⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [h_step_7668 f hF, h_step_1233, ModularForm.smul_slash, eq_of_complex_lem_961]
    congr 1
    refine of_zmod_complex_lem_4 hh h_step_269 hF ?_ ?_
    · push_cast
      simp [h_step_30157]
    · push_cast
      simp [h_step_8721]
  have htp : aux_sym_1911 a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (aux_sym_9510 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold aux_sym_1911
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_step_5812 M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, aux_eq_lem_2481, SlashAction.slash_mul, aux_eq_lem_4798]
  have hT : complexFinsetSumDef_5 M h l g (aux_sym_1911 a M h t) = (e : ℂ) • aux_sym_1911 a M h t := by
    rw [htp]
    simp only [sum_eq_of_complex_finset_lem, eq_of_complex_lem_66, aux_sym_5024, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft aux_sym_6587⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight aux_sym_6587⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight aux_sym_6587) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((aux_sym_6587⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((aux_sym_6587⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * aux_sym_6587.mul_inv
    have e2 : -(j * (aux_sym_6587 : ZMod h) * ((aux_sym_6587⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * aux_sym_6587.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (aux_sym_9179 a M h hM h_step_18574 ⟨f, hf⟩).2 t
  have h_step_4121 : ∀ γ ∈ Gamma0 M, aux_sym_1911 a M h t ∣[(2 : ℤ)] γ = aux_sym_1911 a M h t := by
    rw [← hG]
    exact complex_eq_lem_719 G
  have aux_sym_9572 : complexFinsetSumDef_5 M h l 1 (aux_sym_1911 a M h t) = (e : ℂ) • aux_sym_1911 a M h t :=
    (eq_of_complex_lem_735 hg h_step_4121).symm.trans hT
  have h_step_7784 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (aux_sym_1911 a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (aux_sym_1911 a M h t τ) := by
    intro τ
    have := complex_coeff_lem_4 G τ
    rwa [hG] at this
  have h1 := h_step_40647.1 M h l _ (fun m ↦ (qExpansion 1 (aux_sym_1911 a M h t)).coeff m) hl hlh h_step_7784
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (aux_sym_1911 a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (complexFinsetSumDef_5 M h l 1 (aux_sym_1911 a M h t) τ) := by
    intro τ
    rw [aux_sym_9572]
    simpa [mul_assoc] using (h_step_7784 τ).mul_left (e : ℂ)
  have hcd := congrFun (h_step_40647.2 _ _ _ h1 h2) n
  linear_combination hcd

end AuxNs3019
