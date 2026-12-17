import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq16
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLt4
import Proofs.IntermediateField.IntermediateFieldPolyMatrix23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv AuxNs34 aux_sym_3308)
open Top.AuxNs6648
open Top (aux_sym_6424)
open aux_sym_4504 (AuxNs6081 AuxNs742)
theorem aux_lem_27806 : auxDef_5534 := by
  classical
  intro _ aux_sym_8421 aux_sym_1003 sep h_step_18688 fin good h_step_49498 S ord D aux_sym_10991
  obtain ⟨k, h_step_18766, h_step_26621⟩ := ord D aux_sym_10991
  haveI := h_step_18766
  obtain ⟨aux_sym_10933, h_step_46173, h_step_35146⟩ := aux_lt_lem_455 k
  refine ⟨aux_sym_10933 * D.n.factorial, (S.C D).ζ 3, mul_pos h_step_46173 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf aux_sym_4537 aux_sym_1068 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨aux_sym_4128, hIn, hkx⟩ := (good D (S.C D)).2 x (aux_lem_1587 D aux_sym_4537)
  haveI : FiniteDimensional ℚ aux_sym_4128 := hIn.2.1
  have h_step_2409 := (S.C D).wf _ x x u aux_sym_1068
  rcases Nat.eq_zero_or_pos f with rfl | aux_sym_1305
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).AuxNs1714 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x aux_sym_4537.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [aux_sym_47], fun N _ i j => by simp⟩
    have h_step_19234 : (S.C D).AuxNs1714 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at aux_sym_1068; exact aux_sym_1068
    obtain ⟨hf1, -⟩ := fin D (S.C D) aux_sym_4128 x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_step_19234
    obtain ⟨j, A, e⟩ := aux_lem_22988 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show aux_sym_3395 (1 : aux_sym_5046 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, aux_sym_8159, aux_sym_8100, hPc⟩ := sep D 𝔱 x aux_sym_4537
  obtain ⟨N, aux_sym_3759, hN⟩ := h_step_26621 𝔱 x δ₀ aux_sym_4537 hsep
  obtain ⟨-, -, h_step_28807, -⟩ := h_step_18688 D x aux_sym_4537.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hsep.1.2.2)
  haveI : Finite (aux_sym_638 δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : aux_sym_6424 := k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ⊔ aux_sym_4128
  have h_step_6654 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer aux_sym_5908 ((S.C D).ζ 3)) hζ f
  have h_step_46522 : aux_sym_34 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : aux_sym_10933 ∣ aux_sym_10933 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ aux_sym_10933 * D.n.factorial).trans cf
    have h1 : aux_sym_34 k τ := by
      show aux_sym_34 k (v.σ ^ f); rw [hs, pow_mul]; exact (aux_decl_371 k).pow_mem (h_step_35146 v.σ) s
    have h2 : aux_sym_34 (IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) τ := by
      show aux_sym_34 _ (v.σ ^ f); rw [hs', pow_mul]; exact (aux_decl_371 _).pow_mem (intermediate_field_lem_58 δ₀ v.σ) s'
    exact aux_iff_lem_1644.2 (sup_le (sup_le (aux_iff_lem_1644.1 h1) (aux_iff_lem_1644.1 h2)) (aux_iff_lem_1644.1 (hkx τ u h_step_6654 aux_sym_1068)))
  let mk : aux_sym_5908 → ℕ → aux_sym_5046 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).AuxNs1714 σ x x w then h.choose else 1
  have h_step_45975 : ∀ σ, aux_sym_34 k' σ → (S.C D).AuxNs1714 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact aux_sym_1068
    · have ex := (aux_sym_8421 D (S.C D) aux_sym_4128 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_step_22536 : ∀ σ, (S.C D).AuxNs1714 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact aux_sym_1068
    · by_cases ex : ∃ w, (S.C D).AuxNs1714 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_step_10250 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => aux_sym_4928 (Complex.I * eval b aux_sym_8100)
  obtain ⟨P, hPb, hPe⟩ := h_step_49498 D.n N δ₀ wt k' mk aux_sym_3759 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀))
        (IntermediateField.subset_adjoin ℚ (aux_sym_638 δ₀) hb)), h_step_28807 b hb, le_of_complex_lem_8 _, by
      obtain ⟨z, hz, hzb⟩ := complex_ne_zero_lem_86 δ₀ hb
      show aux_sym_4928 (Complex.I * eval b⁻¹ aux_sym_8100) = -aux_sym_4928 (Complex.I * eval b aux_sym_8100)
      rw [complex_eq_of_norm_lem_2 (h_step_28807 b hb)]; exact (complex_eval_eq_of_poly_lem D aux_sym_4537.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_step_6867, hE⟩ := fin D (S.C D) aux_sym_4128 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_step_45975 _ ((aux_decl_371 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_step_45975 σ' hσ') (h_step_45975 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_step_45975 σ hσ)).2.2.2.1 M' M hM hd, E, h_step_6867, fun σ hσ => ?_⟩
      rcases h_step_22536 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : aux_sym_34 k' w.σ := hw.aux_sym_35
      obtain ⟨ψ, hψ, h_step_17533, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_step_45975 _ hfw)
      obtain ⟨P', hP'⟩ := aux_sym_8159 ψ hψ
      obtain ⟨-, -, h_step_49185, -⟩ := h_step_18688 D x aux_sym_4537.1.1 ψ hψ.1.1 hψ.2.1 (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_step_17533 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := complex_ne_zero_lem_86 δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eq_of_poly_complex_lem_7 hP' hz hzb
      exact ⟨h_step_49185 _ e2, hψs z _ _ hz (complex_eval_eq_of_poly_lem D aux_sym_4537.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_step_46522 (aux_lem_24097 v aux_sym_1305)
  rw [h_step_10250] at hPe
  have hom := eq_of_prime_coprime_lem hp D.L hPe fun M M0 a => (h_step_2409.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero_of_poly_lem δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_step_1023, a', ha'⟩ := aux_lt_lem_362 a
    have mt : aux_sym_7755 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := eq_of_prime_coprime_lem_4 hp hPe a' fun M i M0 => aux_sym_1003 D (S.C D) τ x u aux_sym_1068 a' (aux_eq_zero_lem_1858 D aux_sym_4537 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_step_1023.ne') this
  obtain ⟨iso, -⟩ := h_step_18688 D x aux_sym_4537.1.1 _ hom det (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine aeval_of_poly_lem_10 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end aux_sym_6671.AuxNs5964
