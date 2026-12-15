import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev ValStruct24 (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def IsValLePred18 (w : Valuation F ℝ≥0) (f : F) : ValStruct24 w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def valDef_2 (b : Valuation Ω ℝ≥0) (hb : CoreArithmeticCountNs L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.abelian_heights_le_lem_6 c

noncomputable def artinGaloisDef_488 (b : Valuation Ω ℝ≥0) (hb : CoreArithmeticCountNs L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (ValStruct24 w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (valDef_2 b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem ideal_val_iff_lem_22 (a : w.valuationSubring) : IsValLePred18 w a = IsLocalRing.residue _ a := by
  rw [IsValLePred18, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem ideal_val_iff_lem_12 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem artin_galois_eq_lem_4350 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    IsValLePred18 w (f + f') = IsValLePred18 w f + IsValLePred18 w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [IsValLePred18, IsValLePred18, IsValLePred18, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem artin_galois_eq_lem_6806 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    IsValLePred18 w (f * f') = IsValLePred18 w f * IsValLePred18 w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [IsValLePred18, IsValLePred18, IsValLePred18, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem artin_galois_iff_lem_102 {f : F} (hf : w f ≤ 1) : IsValLePred18 w f = 0 ↔ w f < 1 := by
  rw [IsValLePred18, dif_pos hf, IsLocalRing.residue_eq_zero_iff, ideal_val_iff_lem_12]

theorem artin_galois_exists_lem_508 : IsValLePred18 w 0 = 0 :=
  (artin_galois_iff_lem_102 w (by simp)).mpr (by simp)

theorem artin_galois_exists_lem_88 (y : ValStruct24 w) : ∃ f, w f ≤ 1 ∧ IsValLePred18 w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, ideal_val_iff_lem_22 w a⟩

theorem artin_galois_eq_lem_4070 (b : Valuation Ω ℝ≥0) (hb : CoreArithmeticCountNs L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    IsValLePred18 w (algebraMap Ω F c) = IsLocalRing.residue _ (valDef_2 b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.core_arithmetic_le_lem_884 h
  rw [IsValLePred18, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ideal_val_iff_lem_12]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem artin_galois_eq_of_poly_lem_8 (b : Valuation Ω ℝ≥0) (hb : CoreArithmeticCountNs L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : CoeffStruct8 L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : IsPrimeExistsPred196 b P p') :
    IsValLePred18 w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (valDef_2 b hb w hw)) (IsValLePred18 w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have IsPolyCoeffNatDegLePred6 : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra coeff_ne_zero_of_val_lem
    rw [hb.const _ coeff_ne_zero_of_val_lem] at h0
    exact lt_irrefl _ h0
  rw [h1, ideal_val_iff_lem_22, map_sum, eval₂_eq_sum_range' _ IsPolyCoeffNatDegLePred6,
    show IsValLePred18 w z = IsLocalRing.residue _ ⟨z, hz⟩ from ideal_val_iff_lem_22 w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← ideal_val_iff_lem_22 w ⟨_, hc k⟩]
  exact congrArg (· * _) (artin_galois_eq_lem_4070 w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem artin_galois_le_lem_3594 {z : F} (hw : ArtinGaloisNs1820 b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem artin_galois_prop_lem_2402 (hC : LinearRecurrenceNs64) (hP : CoeffStruct8 L b) (h_eq_hyp_2758 : IsPolyExistsPred10) (hb : CoreArithmeticCountNs L b) [MatrixLinearNs232 Ω F]
    (z : F) (hw : ArtinGaloisNs1820 b w z) :
    letI := artinGaloisDef_488 b hb w (fun c => (hw c).1)
    MatrixLinearNs232 L (ValStruct24 w) ∧ Transcendental L (IsValLePred18 w z) := by
  letI := artinGaloisDef_488 b hb w (fun c => (hw c).1)
  have schemes_curves_eq_lem_3492 : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := artin_galois_le_lem_3594 w hw
  obtain ⟨h_step_hyp_53734, h_step_hyp_3774, h_step_hyp_4304⟩ := h_eq_hyp_2758 L Ω F b hb w z hw
  have matrix_linear_ne_zero_lem_686 : ∀ p' : Polynomial L, aeval (IsValLePred18 w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (valDef_2 b hb w schemes_curves_eq_lem_3492)) (IsValLePred18 w z) p' := fun p' => rfl
  have matrix_linear_mem_lem_1702 : Transcendental L (IsValLePred18 w z) := by
    intro halg
    obtain ⟨p', h_deriv_ne_zero_hyp_8, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : mvpolyPolySuppDef_90 b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => h_deriv_ne_zero_hyp_8 (hs.2.mpr h))
    have h1 := h_step_hyp_53734 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := artin_galois_eq_of_poly_lem_8 w b hb schemes_curves_eq_lem_3492 hP hz _ _ hr
    rw [← matrix_linear_ne_zero_lem_686, hp'] at h2
    have h3 := (artin_galois_iff_lem_102 w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => h_step_hyp_3774 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.artinGaloisDef_748 Ω F z hnc).1
  have hind : ∀ s : Finset (ValStruct24 w),
      LinearIndependent L⟮IsValLePred18 w z⟯ (fun i : s => (i : ValStruct24 w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y h_le_hyp_11368 h_mem_hyp_2592 using fun y : s => artin_galois_exists_lem_88 w (y : ValStruct24 w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg ideal_zmod_eventually_lem
    by_contra hj0
    haveI : Nonempty s := ⟨ideal_zmod_eventually_lem⟩
    obtain ⟨p, q, hq, hpq⟩ := h_step_hyp_4304 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p ideal_zmod_eventually_lem ≠ 0 := by
      intro h
      apply hj0
      have := (hpq ideal_zmod_eventually_lem).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨mvpolyPolyDef_950, hj1⟩ := Finite.exists_max fun j => mvpolyPolySuppDef_90 b (p j)
    obtain ⟨k, hk⟩ := hP.core_arithmetic_le_of_exp_norm_lem (p mvpolyPolyDef_950)
    have hc0 : (p mvpolyPolyDef_950).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc mvpolyPolySuppDef_90 b (p ideal_zmod_eventually_lem) ≤ mvpolyPolySuppDef_90 b (p mvpolyPolyDef_950) := hj1 ideal_zmod_eventually_lem
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p mvpolyPolyDef_950).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p mvpolyPolyDef_950).coeff k)⁻¹ * p j
    have h_step_hyp_13988 : ∀ j, mvpolyPolySuppDef_90 b (P j) = (b ((p mvpolyPolyDef_950).coeff k))⁻¹ * mvpolyPolySuppDef_90 b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, mvpolyPolySuppDef_90 b (P j) ≤ 1 := fun j => by
      rw [h_step_hyp_13988]
      calc (b ((p mvpolyPolyDef_950).coeff k))⁻¹ * mvpolyPolySuppDef_90 b (p j) ≤ (b ((p mvpolyPolyDef_950).coeff k))⁻¹ * b ((p mvpolyPolyDef_950).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have h_step_hyp_44620 : mvpolyPolySuppDef_90 b (P mvpolyPolyDef_950) = 1 := by rw [h_step_hyp_13988, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have h_ne_hyp_438 : p' mvpolyPolyDef_950 ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' mvpolyPolyDef_950)).2.mp h
      rw [h_step_hyp_44620] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p mvpolyPolyDef_950).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [h_step_hyp_53734]; exact hP1 j
    have h_step_hyp_26672 : ∑ j, eval₂ ((IsLocalRing.residue _).comp (valDef_2 b hb w schemes_curves_eq_lem_3492)) (IsValLePred18 w z) (p' j) *
        (j : ValStruct24 w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, h_le_hyp_11368 j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (IsValLePred18 w) hsum'
      rw [e1, ideal_val_iff_lem_22, map_sum, artin_galois_exists_lem_508] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← ideal_val_iff_lem_22 w ⟨aeval z (P j), hwP j⟩, ← ideal_val_iff_lem_22 w ⟨Y j, h_le_hyp_11368 j⟩]
      exact congrArg₂ (· * ·) (artin_galois_eq_of_poly_lem_8 w b hb schemes_curves_eq_lem_3492 hP hz _ _ (hp' j)).symm (h_mem_hyp_2592 j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (IsValLePred18 w z)) (p' j)) (by
      rw [← h_step_hyp_26672]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) mvpolyPolyDef_950
    apply matrix_linear_mem_lem_1702
    refine ⟨p' mvpolyPolyDef_950, h_ne_hyp_438, ?_⟩
    have := congrArg (algebraMap L⟮IsValLePred18 w z⟯ (ValStruct24 w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮IsValLePred18 w z⟯ (ValStruct24 w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮IsValLePred18 w z⟯ (ValStruct24 w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.val_fld_5836, hb.char, ⟨_, matrix_linear_mem_lem_1702, inferInstance⟩⟩, matrix_linear_mem_lem_1702⟩

theorem artin_galois_prop_lem_352 (hC : LinearRecurrenceNs64) (hP : CoeffStruct8 L b) (h_eq_hyp_2758 : IsPolyExistsPred10) (hb : CoreArithmeticCountNs L b) [MatrixLinearNs232 Ω F]
    (z : F) (hw : ArtinGaloisNs1820 b w z) :
    letI := artinGaloisDef_488 b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (ValStruct24 w) (ValStruct24 w), D (IsValLePred18 w z) = 1 := by
  letI := artinGaloisDef_488 b hb w (fun c => (hw c).1)
  obtain ⟨h_mem_hyp_2336, matrix_linear_mem_lem_1702⟩ := artin_galois_prop_lem_2402 w hC hP h_eq_hyp_2758 hb z hw
  exact hC.val_fld_2444 L (ValStruct24 w) (IsValLePred18 w z) fun c h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_algebraMap c)

noncomputable def artinGaloisDef_340 (hC : LinearRecurrenceNs64) (hP : CoeffStruct8 L b) (h_eq_hyp_2758 : IsPolyExistsPred10) (hb : CoreArithmeticCountNs L b) [MatrixLinearNs232 Ω F]
    (z : F) (hw : ArtinGaloisNs1820 b w z) : @Frame L (ValStruct24 w) _ _ (artinGaloisDef_488 b hb w (fun c => (hw c).1)) :=
  letI := artinGaloisDef_488 b hb w (fun c => (hw c).1)
  ⟨IsValLePred18 w z, Classical.choose (artin_galois_prop_lem_352 w hC hP h_eq_hyp_2758 hb z hw),
    Classical.choose_spec (artin_galois_prop_lem_352 w hC hP h_eq_hyp_2758 hb z hw)⟩

end

theorem artin_galois_eq_lem_6944 : IsMatrixLinearEqPred518 := by
  intro hC hP h_mem_hyp_2910 h_eq_hyp_2758 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have schemes_curves_eq_lem_3492 : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : MatrixLinearNs2202 L :=
    { ι := ι
      K := fun i => ValStruct24 (v i)
      alg := fun i => artinGaloisDef_488 b hb (v i) (fun c => (hg i c).1)
      polynomial_rings_mem_of_has_deriv_deriv_lem := fun i => (artin_galois_prop_lem_2402 (v i) hC hPK h_eq_hyp_2758 hb (z i) (hg i)).1
      X := fun i => artinGaloisDef_340 (v i) hC hPK h_eq_hyp_2758 hb (z i) (hg i)
      matrix_linear_eq_lem_3368 := id
      pos := inferInstance
      prop_fld_1118 := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => IsValLePred18 (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := schemes_curves_eq_lem_3492
      inj := hinj
      zmod_le_lem_42 := fun i f f' hf hf' => artin_galois_eq_lem_4350 (v i) hf hf'
      zmod_le_lem_74 := fun i f f' hf hf' => artin_galois_eq_lem_6806 (v i) hf hf'
      val_iff_lem_208 := fun i c => ideal_val_iff_lem_22 (v i) (valDef_2 b hb (v i) (schemes_curves_eq_lem_3492 i) c)
      core_arithmetic_eq_zero_lem_196 := fun i f hf => artin_galois_iff_lem_102 (v i) hf
      prop_fld_1048 := fun i y => artin_galois_exists_lem_88 (v i) y
      frame := fun i => ⟨artin_galois_le_lem_3594 (v i) (hg i), rfl⟩ }

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
