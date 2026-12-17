import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.General.LogEnnrealNnreal2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9554 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b'), AuxStruct315.aux_le_lem_9554 a b a']

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9678 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b'), AuxStruct315.aux_le_lem_9678 a b a']

private theorem aux_le_lem_5470 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n} (hK : K.AuxNs2514) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_35289 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.aux_lt_lem_780
  have hμ := hK.aux_le_lem_9047
  have hq := hK.aux_lt_lem_883 60
  have h_step_256 := hK.aux_le_lem_2126 (i := 9) (j := 20) (by norm_num)
  have h_step_46337 := (hK.aux_lt_lem_883 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.aux_sym_5341.2.2.trans e1)
  have aux_sym_7858 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right aux_sym_7858 hq.le).trans e2

theorem aux_lem_29892 : auxDef_8841 := by
  intro aux_sym_8572 A d n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_25787 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, h_step_4540, -⟩ := aux_sym_8572.aux_sym_5317
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := aux_sym_8572.steps
  obtain ⟨h_step_51267, aux_sym_3391, aux_sym_4469⟩ := hT
  have hD := hK.aux_lt_lem_780
  have hμ := hK.aux_le_lem_9047
  refine ⟨fun h_step_2350 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨h_step_51267, aux_sym_3391.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ aux_sym_4469 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_step_2350⟩⟩
  obtain ⟨h_step_21062, h_step_47367, h_step_5355⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' h_step_51267 h_step_21062
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.auxDef_9267 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (aux_sym_4249.AuxNs6456.log_lem_21 d h_step_51267 h_step_21062).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AuxNs1675.logSumDef_10 at hi
    calc ∑ P ∈ s, A.auxDef_9267 P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.auxDef_9267 P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have aux_sym_6263 := h_step_4540 K.S (fun P => A.auxDef_9267 P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.aux_lt_lem_883 60; positivity) hsum
  have h_step_113 := both K.S _ _ _ _ (both K.S _ _ _ _ aux_sym_4469 h_step_5355) aux_sym_6263
  have h_step_40890 := aux_le_lem_5470 hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨aux_sym_279.aux_lem_28282 h_step_51267 h_step_21062, ?_, mono K.S _ _ _ _ h_step_113 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨aux_sym_279.aux_lem_2807 h_step_51267 h_step_21062, ?_, mono K.S _ _ _ _ h_step_113 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' h_step_51267 h_step_21062).1
    have s := aux_le_lem_7228 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [AuxStruct315.aux_le_lem_7107 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' h_step_51267 h_step_21062).2
    have s := aux_le_lem_6183 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [AuxStruct315.aux_le_lem_7107 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end aux_sym_5167.E.AuxStruct286
