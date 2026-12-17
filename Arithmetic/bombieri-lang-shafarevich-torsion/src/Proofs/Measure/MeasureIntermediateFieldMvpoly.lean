module
public import Proofs.General.AuxLemmas308

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma aux_lem_4444 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => aux_sym_3667 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma mvpoly_continuous_of_matrix_lem_2 (hAn : matrixComplexDef_198) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => aux_sym_3667 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma ring_hom_eq_of_mvpoly_matrix_lem {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) :
    RingHom.ker ρ = mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_7, one_mul, Equiv.refl_apply]

private lemma mvpoly_continuous_ne_zero_of_matrix_lem (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h0 : ρ (X (aux_sym_5276 hM)) ≠ 0)
    (c : aux_sym_10374 g M) :
    ∃ Q : MvPolynomial (aux_sym_10374 g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q ≠ 0 →
        aux_sym_3667 M τ z (aux_sym_5276 hM) ≠ 0 →
        mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (aux_sym_5276 hM))) z =
          aux_sym_3667 M τ z c / aux_sym_3667 M τ z (aux_sym_5276 hM) := by
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (aux_sym_5276 hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (aux_sym_5276 hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have h_step_24317 : hex.choose.2 ∉ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (aux_sym_5276 hM) ∈
      mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, mvpoly_continuous_of_matrix_lem_2 hAn i hτ _, h_step_6393 g M τ hτ L i _ h_step_24317,
    fun z hQz h_step_54736 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [aux_lem_4444] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [mvpolyMatrixRingHomDef_22, hex, ↓reduceDIte]
  simp only [mvpolyMatrixRingHomDef_3, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz h_step_54736]
  exact (sub_eq_zero.mp hz).symm

theorem aux_lem_6247 : auxDef_8901 := by
  intro h_step_3579 h_step_7988 hAn h_step_6393 h_step_877 h_step_28865 g
  obtain ⟨M₁, hM₁, hS⟩ := h_step_7988 g
  obtain ⟨M₂, hM₂, hI⟩ := h_step_877 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have aux_sym_5181 := ring_hom_eq_of_mvpoly_matrix_lem hρ
  have hnorm : ∀ c : aux_sym_10374 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm aux_sym_5181
  obtain ⟨c, hc⟩ := h_step_3579 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm aux_sym_5181 hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have aux_sym_6647 : ∀ r : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, aux_sym_5952⟩ := h_step_28865 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [aux_sym_5952, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (aux_sym_5276 hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : intermediateFieldMvpolyAlgHomDef_5 hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have h_step_51736 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [h_step_51736, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) =
          algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (aux_sym_6647 isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => aux_sym_3667 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, aux_sym_3667 M τ z₀ (aux_sym_5276 hM) ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply h0
    have hX : X (aux_sym_5276 hM) ∈ RingHom.ker ρ := by
      rw [hρ, mvpolyMatrixIdealDef_10, RingHom.mem_ker]
      funext z
      rw [aux_lem_4444]
      simpa using aux_sym_3246 z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (aux_sym_5276 hM) z₀ hz₀
  choose Q aux_sym_9943 h_step_37849 hQ using fun j => mvpoly_continuous_ne_zero_of_matrix_lem hAn h_step_6393 hM i hτ hρ h0 (I j)
  have h_step_3241 : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z (aux_sym_5276 hM)) z
        (Pi.single k 1)).det) z₀ := by
    have h_step_47478 : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z (aux_sym_5276 hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp h_step_47478
  obtain ⟨U, hU, hUo, h_step_39225⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (h_step_3241.eventually_ne hI))
  obtain ⟨z, h_step_25586, h_step_8841, h_step_28206⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, h_step_39225⟩)
    (ae_restrict_of_ae ((aux_sym_6647 fun j => auxDef_13540 hM ρ (I j)).and (ae_all_iff.2 h_step_37849)))
  obtain ⟨h_step_18726, hDz⟩ := hU z h_step_25586
  refine hDz (Eq.trans ?_ h_step_8841)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne h_step_18726).and
    ((aux_sym_9943 j).continuousAt.eventually_ne (h_step_28206 j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end aux_sym_5167.aux_sym_6953
