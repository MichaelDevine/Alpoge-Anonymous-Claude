module
public import Proofs.Measure.MeasureNumberFieldKaehler

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma mvpoly_complex_of_matrix_lem_3 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => aux_sym_3667 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma mvpoly_eval_iff_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  simp only [mvpoly_complex_of_matrix_lem_3, Pi.zero_apply]

private lemma mvpoly_continuous_of_matrix_lem (hAn : matrixComplexDef_198) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => aux_sym_3667 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma mvpoly_nhds_of_matrix_lem (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (P₀ Q₀ : MvPolynomial (aux_sym_10374 g M) L) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ w c) Q₀ := by
  have aux_sym_1515 : ∀ P w, mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ w c) P := by
    intro P w
    simp [mvpolyMatrixRingHomDef_3]
  by_cases h_step_38679 : ρ Q₀ = 0
  · have h0 := (mvpoly_eval_iff_of_matrix_lem hρ Q₀).1 h_step_38679
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [h_step_38679, div_zero, h0 w, div_zero]
    unfold mvpolyMatrixRingHomDef_22
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [aux_sym_1515, aux_sym_1515, (mvpoly_eval_iff_of_matrix_lem hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), h_step_38679, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have h_step_9400 : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff h_step_38679 hQ).mp hk
    have hcz := (mvpoly_eval_iff_of_matrix_lem hρ _).1 h_step_9400
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ mvpolyMatrixIdealDef_10 L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [h_step_6393 g M τ hτ L i _ (hnot _ hQ), h_step_6393 g M τ hτ L i _ (hnot _ h_step_38679)]
      with z hz hz₀
    filter_upwards [(mvpoly_continuous_of_matrix_lem hAn hτ i _).continuousAt.eventually_ne hz,
      (mvpoly_continuous_of_matrix_lem hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold mvpolyMatrixRingHomDef_22
    simp only [hrep, ↓reduceDIte, aux_sym_1515]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma ne_zero_of_mvpoly_alg_hom_lem_2 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (hg : 0 < g) :
    ρ (X (aux_sym_5276 hM)) ≠ 0 := by
  intro h0
  have hbot : intermediateFieldMvpolyAlgHomDef_5 hM ρ = ⊥ := by
    rw [intermediateFieldMvpolyAlgHomDef_5, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have h_step_51736 : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : aux_sym_10374 g M)) = 0 := h0
    simp only [h_step_51736, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
      algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma of_mvpoly_alg_hom_lem_2 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (hd : ρ (X (aux_sym_5276 hM)) ≠ 0) (c b : aux_sym_10374 g M) :
    ((auxDef_13540 hM ρ c / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [auxDef_13540, auxDef_13540]
  exact div_div_div_cancel_right₀ hd _ _

private lemma matrix_det_ne_zero_lem_7 (hAn : matrixComplexDef_198) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (b : aux_sym_10374 g M) (I : Fin g → aux_sym_10374 g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
        (Pi.single k 1)).det) {z | aux_sym_3667 M τ z b ≠ 0} := by
  intro z hz
  have h_step_1308 : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b)
        {z | aux_sym_3667 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h_step_1308 (σ j) j)

public theorem aux_lem_7735 : auxDef_4285 := by
  intro hAn h_step_6393 h_step_28865 h_step_31251 h_step_3579 g
  obtain ⟨M₁, hM₁, hD⟩ := h_step_31251 g
  obtain ⟨M₂, hM₂, hR⟩ := h_step_3579 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, h_step_2414⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, h_step_8307, h_step_35811⟩ := h_step_28865 g M hM τ hτ L i F ρ hρ m
    (fun j => auxDef_13540 hM ρ (I j) / auxDef_13540 hM ρ b)
  have aux_sym_6395 : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((auxDef_13540 hM ρ (I j) / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := ne_zero_of_mvpoly_alg_hom_lem_2 hM ρ m hg
    have aux_sym_3246 : ∀ᵐ z, ∀ j, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((auxDef_13540 hM ρ (I j) / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [of_mvpoly_alg_hom_lem_2 hM ρ hd]
      simpa using mvpoly_nhds_of_matrix_lem hAn h_step_6393 hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [aux_sym_3246] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [h_step_2414, h_step_35811, aux_sym_6395] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (matrix_det_ne_zero_lem_7 hAn hτ b I z hz).div_const, ?_⟩, h_step_8307, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end aux_sym_5167.aux_sym_6953
