module
public import Proofs.Measure.MeasurableMeasureIntegral66
public import Proofs.Measure.MeasureSubgroupComplexEq
public import Proofs.Measure.MeasureMatrixSubgroupMem
public import Proofs.Measure.MeasureComplexNormLe2
public import Proofs.Measure.MeasurableMeasureComplexLt
public import Proofs.Measure.MeasurableMeasureComplexEq
public import Proofs.Measure.MeasurableMeasureIntegrable60

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exp_le_lem_308 : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma exp_ennreal_le_lem_2 : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_le_lem_308])

private lemma le_of_ennreal_nnreal_lem_10 {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem aux_lem_30948 : auxDef_2824 := by
  intro h_step_55330 h_step_47246 M f hM
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_34714 : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (aux_sym_314 M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, aux_sym_989, hb⟩ := complex_eq_zero_lem_49 hM f γ
    exact (h_step_55330 _ M Y b aux_sym_7333 hY aux_sym_989 hb).2
  have h_step_13266 : ∀ Y : ℝ, aux_sym_314 1 Y ⊆ aux_sym_314 M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      aux_sym_6545 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        aux_sym_6545 h (aux_sym_314 1 Y) + aux_sym_6545 (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (aux_sym_314 1 Y) := by
    intro h Y
    calc aux_sym_6545 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ aux_sym_6545 h (aux_sym_314 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' aux_sym_314 1 Y) :=
          aux_sym_9290 _ (aux_le_lem_1256 Y)
      _ ≤ _ := aux_sym_4400 _ _ _
      _ = _ := by rw [h_step_47246 h ModularGroup.T⁻¹ _ (measurable_complex_lem_3 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, aux_sym_5074 hτ⟩
    refine ne_top_of_le_ne_top ?_ ((aux_sym_9290 _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (h_step_34714 _ _ hY) (aux_sym_9290 _ (h_step_13266 _)),
        ne_top_of_le_ne_top (h_step_34714 _ _ hY) (aux_sym_9290 _ (h_step_13266 _))⟩
  have hP := complex_ennreal_lem_2 hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with h_step_45036
  have h_step_41164 : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have h_step_46554 : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 1 Y) := by
    intro Y
    simp_rw [finset_sum_mem_of_complex_lem_6 _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ h_step_47246 g γ _ (measurable_complex_lem_3 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [complex_sum_of_ennreal_lem f _ (fun h ↦ aux_sym_6545 h (aux_sym_314 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have aux_sym_3753 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            aux_sym_6545 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (aux_sym_9290 _ aux_subset_lem_179).trans ((aux_sym_4400 _ _ _).trans ?_)
          rw [h_step_47246 _ ModularGroup.T _ measurable_complex_lem_2]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, complex_sum_of_ennreal_lem f _ (fun h ↦ aux_sym_6545 h ModularGroup.fd)]
          exact (two_mul P).symm
  have h_step_48614 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, aux_sym_989, hb⟩ := complex_eq_zero_lem_49 hM f (σ.out)⁻¹
    rw [(h_step_55330 _ M (2 * M) b aux_sym_7333 (by positivity) aux_sym_989 hb).1, (h_step_55330 _ M 1 b aux_sym_7333 one_pos aux_sym_989 hb).1]
    exact norm_exp_le_of_complex_lem_45 M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 1 (2 * M)) with hX
  have h_step_53387 : X ≤ 2 * E * P := by
    have h_step_47355 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (h_step_46554 _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 M 1) := h_step_48614
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 1 1)) := by
            rw [h_step_46554 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right h_step_47355 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (aux_sym_314 1 (2 * M)) +
            aux_sym_6545 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (aux_sym_314 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            complex_sum_of_ennreal_lem f _ (fun h ↦ aux_sym_6545 h (aux_sym_314 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (aux_sym_9290 _ ?_).trans (aux_sym_4400 _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact le_of_ennreal_nnreal_lem_10 h_step_41164 exp_ennreal_le_lem_2 hsplit

end AuxNs3019
