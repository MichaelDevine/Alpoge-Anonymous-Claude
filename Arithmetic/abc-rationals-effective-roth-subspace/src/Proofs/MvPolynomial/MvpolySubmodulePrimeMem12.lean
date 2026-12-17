import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial
namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem aux_mem_lem_1652 {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ submoduleComapIInfDef_2 p K m v e g) (hg : g' ≤ g) : P ∈ submoduleComapIInfDef_2 p K m v e g' :=
  aux_iff_lem_488.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (aux_iff_lem_488.1 hP I) ha)

private theorem aux_mem_lem_2190 (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ}
    (hg : g ≤ 0) : P ∈ submoduleComapIInfDef_2 p K m v e g :=
  aux_iff_lem_488.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (aux_le_lem_931 (fun _ => zero_le_one) I)))).trans (by positivity)

private theorem aux_mem_lem_2257 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : AuxStruct4 K (auxDef_2553 2 (m + 1))) ∈ submoduleDef_45 p _ K ω γ := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [aux_sym_377] using hγ

private theorem aux_lem_23540 {l : ℕ} (hl : l < 3) (k : ℕ) :
    aux_sym_349.auxDef_1961 4 l k (auxDef_14221 l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, aux_iff_lem_707.2 ⟨fun i => aux_mem_lem_2257 (by positivity),
    fun v e he _ => aux_mem_lem_2190 _ ?_⟩, 1, aux_mem_lem_2257 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith

theorem aux_lem_23797 : auxDef_13142 := by
  intro aux_sym_7415 aux elim l
  by_cases hl : l < 3
  · exact aux_lem_23540 hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have h_step_30186 : auxDef_9730 (h + 3) = 2 ^ h := by simp [auxDef_9730]
  intro p _ K _ _ _ r hr hκ
  unfold auxDef_14221 at hκ
  rw [h_step_30186] at hκ ⊢
  generalize ht : 2 * (2 ^ h + 1) ^ 2 = t
  have aux_sym_5406 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h_step_29868 : 5 ≤ t := by rw [← ht]; nlinarith
  have h_step_4520 := aux_sym_7415 h t h_step_29868
  have aux_sym_3318 : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, h_step_4562⟩ := aux p K (2 ^ h) _ _ _ _ aux_sym_3318 aux_sym_5406 (by omega) h_step_4520
  have hN : 8 * t * (h + 3) + 17 * t = auxDef_9395 (h + 3) := by
    rw [auxDef_9395, h_step_30186, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, aux_sym_706, hf, hδ, h_step_30888⟩ := elim p K 2 (2 ^ h) (auxDef_9395 (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold auxDef_9395; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, aux_sym_706, hf, hδ, Submodule.span_mono ?_
    (submodule_le_lem_8 hPN (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos _) hf) h_step_30888)⟩
  rintro _ ⟨I, h_step_53927, A, hA, rfl⟩
  refine ⟨_, aux_iff_lem_707.2 ⟨fun j => ?_, fun v e he aux_sym_3326 => ?_⟩, A, hA, rfl⟩
  ·
    have h_step_26455 := aux_mem_lem_2196 I (hPdeg j)
    have hI0 : 0 ≤ aux_sym_377 p (aux_sym_5845 {j}) I :=
      aux_le_lem_931 (fun l => by unfold aux_sym_5845; split_ifs <;> norm_num) I
    refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h_step_26455 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (aux_sym_3326.trans_lt hr)
    refine aux_mem_lem_1652 (aux_mem_lem_1656 (h_step_4562 v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have h_step_44833 : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast aux_sym_5406
    have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
    have h_step_52025 : aux_sym_377 p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      push_cast at h_step_53927 ⊢
      linarith
    have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, h_step_44833, Nat.cast_ofNat]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have h_step_19785 : ((e : ℝ) + x + 1) * aux_sym_377 p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have h_step_12352 : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    linarith

end aux_sym_5167.AuxNs2379
