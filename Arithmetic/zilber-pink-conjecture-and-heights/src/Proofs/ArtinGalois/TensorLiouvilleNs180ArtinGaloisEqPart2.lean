import Proofs.LinearRecurrence.TensorLiouvilleNs180LinearRecurrenceEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.TensorLiouvilleNs180ArtinGaloisEq
import Proofs.ArtinGalois.TensorLiouvilleNs180MatrixDetExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)
open Top.ArtinGaloisNs3056
open Top (CoreArithmeticNs2402)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)
theorem artin_galois_eq_lem_8806 : IsArtinGaloisEqPred886 := by
  classical
  intro _ matrix_linear_lt_lem_352 matrix_le_lem_16 sep h_step_hyp_21122 fin good h_step_hyp_55886 S ord D IsCoreArithmeticExistsPred526
  obtain ⟨k, h_eq_hyp_3286, h_step_hyp_30152⟩ := ord D IsCoreArithmeticExistsPred526
  haveI := h_eq_hyp_3286
  obtain ⟨CoreArithmeticNs3984, h_step_hyp_52152, h_le_hyp_9864⟩ := artin_galois_eq_lem_3392 k
  refine ⟨CoreArithmeticNs3984 * D.n.factorial, (S.C D).ζ 3, mul_pos h_step_hyp_52152 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf IsMatrixLinearLePred76 artin_galois_eq_lem_782 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨card_le_lem_444, hIn, hkx⟩ := (good D (S.C D)).2 x (linear_recurrence_le_lem_8 D IsMatrixLinearLePred76)
  haveI : FiniteDimensional ℚ card_le_lem_444 := hIn.2.1
  have h_eq_hyp_368 := (S.C D).wf _ x x u artin_galois_eq_lem_782
  rcases Nat.eq_zero_or_pos f with rfl | linear_recurrence_eq_lem_96
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).SchemesCurvesNs244 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x IsMatrixLinearLePred76.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction], fun N _ i j => by simp⟩
    have h_le_hyp_5362 : (S.C D).SchemesCurvesNs244 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at artin_galois_eq_lem_782; exact artin_galois_eq_lem_782
    obtain ⟨hf1, -⟩ := fin D (S.C D) card_le_lem_444 x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_le_hyp_5362
    obtain ⟨j, A, e⟩ := matrix_eq_lem_2102 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show matrixMatrixDef_106 (1 : CoreArithmeticNs1920 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, matrix_linear_eq_of_mvpoly_poly_lem_444, CoreArithmeticNs3006, hPc⟩ := sep D 𝔱 x IsMatrixLinearLePred76
  obtain ⟨N, MatrixLinearNs996, hN⟩ := h_step_hyp_30152 𝔱 x δ₀ IsMatrixLinearLePred76 hsep
  obtain ⟨-, -, h_step_hyp_32686, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hsep.1.2.2)
  haveI : Finite (IsMvpolyPolyCoeffNeZeroPred δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : CoreArithmeticNs2402 := k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ⊔ card_le_lem_444
  have h_step_hyp_7588 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer LinearRecurrenceNs94 ((S.C D).ζ 3)) hζ f
  have h_step_hyp_52560 : ConvexMeasureConeNs2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : CoreArithmeticNs3984 ∣ CoreArithmeticNs3984 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ CoreArithmeticNs3984 * D.n.factorial).trans cf
    have h1 : ConvexMeasureConeNs2 k τ := by
      show ConvexMeasureConeNs2 k (v.σ ^ f); rw [hs, pow_mul]; exact (abs_exists_lem k).pow_mem (h_le_hyp_9864 v.σ) s
    have h2 : ConvexMeasureConeNs2 (IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) τ := by
      show ConvexMeasureConeNs2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (abs_exists_lem _).pow_mem (linear_recurrence_mem_lem_122 δ₀ v.σ) s'
    exact card_iff_lem_38.2 (sup_le (sup_le (card_iff_lem_38.1 h1) (card_iff_lem_38.1 h2)) (card_iff_lem_38.1 (hkx τ u h_step_hyp_7588 artin_galois_eq_lem_782)))
  let mk : LinearRecurrenceNs94 → ℕ → CoreArithmeticNs1920 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).SchemesCurvesNs244 σ x x w then h.choose else 1
  have h_step_hyp_51912 : ∀ σ, ConvexMeasureConeNs2 k' σ → (S.C D).SchemesCurvesNs244 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact artin_galois_eq_lem_782
    · have ex := (matrix_linear_lt_lem_352 D (S.C D) card_le_lem_444 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_step_hyp_25480 : ∀ σ, (S.C D).SchemesCurvesNs244 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact artin_galois_eq_lem_782
    · by_cases ex : ∃ w, (S.C D).SchemesCurvesNs244 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_step_hyp_11652 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006)
  obtain ⟨P, hPb, hPe⟩ := h_step_hyp_55886 D.n N δ₀ wt k' mk MatrixLinearNs996 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀))
        (IntermediateField.subset_adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) hb)), h_step_hyp_32686 b hb, abs_exists_lem_36 _, by
      obtain ⟨z, hz, hzb⟩ := linear_recurrence_ne_zero_lem_36 δ₀ hb
      show IsAbsLePred86 (Complex.I * eval b⁻¹ CoreArithmeticNs3006) = -IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006)
      rw [linear_recurrence_ne_zero_of_norm_lem (h_step_hyp_32686 b hb)]; exact (linear_recurrence_eq_lem_418 D IsMatrixLinearLePred76.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_step_hyp_7802, hE⟩ := fin D (S.C D) card_le_lem_444 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_step_hyp_51912 _ ((abs_exists_lem k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_step_hyp_51912 σ' hσ') (h_step_hyp_51912 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_step_hyp_51912 σ hσ)).2.2.2.1 M' M hM hd, E, h_step_hyp_7802, fun σ hσ => ?_⟩
      rcases h_step_hyp_25480 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : ConvexMeasureConeNs2 k' w.σ := hw.polynomial_rings_exists_lem
      obtain ⟨ψ, hψ, h_norm_mem_hyp_6, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_step_hyp_51912 _ hfw)
      obtain ⟨P', hP'⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 ψ hψ
      obtain ⟨-, -, h_step_hyp_55556, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 ψ hψ.1.1 hψ.2.1 (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_norm_mem_hyp_6 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := linear_recurrence_ne_zero_lem_36 δ₀ hb
      obtain ⟨e1, e2⟩ := linear_recurrence_mem_lem_124 hP' hz hzb
      exact ⟨h_step_hyp_55556 _ e2, hψs z _ _ hz (linear_recurrence_eq_lem_418 D IsMatrixLinearLePred76.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_step_hyp_52560 (linear_recurrence_eq_lem_732 v linear_recurrence_eq_lem_96)
  rw [h_step_hyp_11652] at hPe
  have hom := linear_recurrence_eq_of_prime_coprime_lem hp D.L hPe fun M M0 a => (h_eq_hyp_368.2.2.2.2 M M0 a).1
  have det := det_ne_zero_of_separable_lem δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_ne_zero_hyp_38, a', ha'⟩ := prod_eq_lem_136 a
    have mt : submoduleDef_248 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := linear_recurrence_eq_of_prime_coprime_lem_2 hp hPe a' fun M i M0 => matrix_le_lem_16 D (S.C D) τ x u artin_galois_eq_lem_782 a' (linear_recurrence_eq_zero_lem_80 D IsMatrixLinearLePred76 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_ne_zero_hyp_38.ne') this
  obtain ⟨iso, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 _ hom det (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine linear_recurrence_prop_of_separable_lem_12 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end PureShimura.TensorLiouvilleNs180
