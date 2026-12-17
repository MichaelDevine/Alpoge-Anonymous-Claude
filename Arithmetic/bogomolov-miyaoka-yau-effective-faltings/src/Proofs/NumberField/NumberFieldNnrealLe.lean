import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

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

private theorem aux_le_lem_5470 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_35289 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.aux_lt_lem_780
  have hq := hK.aux_lt_lem_883 60
  have h_step_256 := hK.aux_le_lem_2126 (i := 9) (j := 20) (by norm_num)
  have h_step_46337 := (hK.aux_lt_lem_883 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.aux_le_lem_1147
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.aux_le_lem_9047
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have aux_sym_7858 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have aux_sym_755 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right aux_sym_7858 hq.le).trans e2

theorem aux_lem_29892 : auxDef_8841 := by
  intro aux_sym_4862 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_25787 c c' hT
  have aux_sym_1167 := aux_sym_4862 K.S
  obtain ⟨h_step_51267, aux_sym_3391, aux_sym_4469⟩ := hT
  have hD := hK.aux_lt_lem_780
  have hμ := hK.aux_le_lem_9047
  refine ⟨fun h_step_2350 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_step_51267, aux_sym_3391.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      aux_sym_1167.mono aux_sym_4469 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_step_2350⟩
  obtain ⟨h_step_21062, h_step_47367, h_step_5355⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_step_11869⟩ := K.S.aux_sym_8186.box.sup T T' h_step_51267 h_step_21062
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.aux_lt_lem_883 60
    positivity
  have hX : 4 - A.aux_sym_377 T - A.aux_sym_377 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_step_40890 := aux_le_lem_5470 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.aux_sym_377 T - A.aux_sym_377 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_step_43459 := aux_sym_1167.and (aux_sym_1167.and aux_sym_4469 h_step_5355) (aux_sym_1167.fld_937 bsup hsum hε)
  have h_step_31289 := aux_sym_1167.and (aux_sym_1167.and aux_sym_4469 h_step_5355) (aux_sym_1167.fld_937 h_step_11869 hsum hε)
  refine ⟨⟨AuxStruct6.aux_lem_28282 h_step_51267 h_step_21062, ?_, aux_sym_1167.mono h_step_43459 count fun P _ hP E hE => ?_⟩,
    ⟨AuxStruct6.aux_lem_2807 h_step_51267 h_step_21062, ?_, aux_sym_1167.mono h_step_31289 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [aux_le_lem_7228 (A.aux_sym_27 P T) (A.aux_sym_27 P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.aux_sym_27 P (T ⊔ T')) (A.aux_sym_27 P T ⊔ A.aux_sym_27 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [aux_le_lem_6183 (A.aux_sym_27 P T) (A.aux_sym_27 P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.aux_sym_27 P (T ⊓ T')) (A.aux_sym_27 P T ⊓ A.aux_sym_27 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
