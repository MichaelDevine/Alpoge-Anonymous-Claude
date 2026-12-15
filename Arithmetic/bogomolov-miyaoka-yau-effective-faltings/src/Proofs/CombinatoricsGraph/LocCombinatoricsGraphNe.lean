import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

namespace CombinatoricsGraphNs586

theorem combinatorics_graph_ne_zero_lem_190 (T : PolynomialRingsNs54) {L : Type} [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (β : S.CoreArithmeticNs3758) :
    S.gen β ^ n ≠ 0 ∧ β.2.nat_deg_exists_lem (S.gen β ^ n) = (n • (S.X β.1).K + n • S.matrixLinearDef_696 β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.artin_galois_eq_zero_lem_668 T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem sum_exists_lem_64 (T : PolynomialRingsNs54) {L : Type} [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (i : S.ι)
    (Z : Finset (Place L (S.K i))) (c : Place L (S.K i) → L)
    (h : 2 * (genus L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + (0 : ∀ j, SchemesCurvesNs8 L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have IsPolyCoeffNatDegLePred6 : (n • (S.X i).K + n • S.matrixLinearDef_696 i).deg_ne_lem = n * S.d i := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708, MatrixLinearNs2202.d, SchemesCurvesNs8.witt_subspace_le_lem_1044]
    ring
  obtain ⟨q, hq, core_arithmetic_eq_lem_15176⟩ := T.matrix_linear_eq_lem_7804.form.eval L (S.K i) (n • (S.X i).K + n • S.matrixLinearDef_696 i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => combinatorics_graph_ne_zero_lem_190 T S n ⟨i, P⟩) (by rw [IsPolyCoeffNatDegLePred6]; exact h)
  refine ⟨q, ?_, core_arithmetic_eq_lem_15176⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem card_zmod_eq_lem_24 {L : Type} [Field L] (S : MatrixLinearNs2202 L) (i : S.ι) :
    (S.convexMeasureDef_14.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold MatrixLinearNs2202.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end CombinatoricsGraphNs586

open CombinatoricsGraphNs586 in
theorem combinatorics_graph_eq_lem_3714 : CombinatoricsGraphNs586 := by
  intro T L _ S E n l hB hE h_norm_le_hyp_172 hn
  obtain ⟨hd, -, -, h_step_hyp_23904, h_mem_hyp_1056, hmem, -⟩ := T.loc.skel L S
  have h_le_hyp_810 : ∀ β ∈ E, β ∈ S.convexMeasureDef_14 ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [MatrixLinearNs2202.coreArithmeticDef_324, Finset.mem_filter] at this
    exact this
  have h_step_hyp_47926 : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + (0 : ∀ j, SchemesCurvesNs8 L (S.K j)) i),
      ∀ P ∈ (E.image S.matrix_linear_eq_lem_3368).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.matrix_linear_eq_lem_3368 ⟨i, P⟩) := by
    intro i hi
    apply sum_exists_lem_64 T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.matrix_linear_eq_lem_3368).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, h_step_hyp_9710, hβ⟩ := hP
      obtain ⟨β', h_step_hyp_27056, hβ'⟩ := hP'
      have h_le_hyp_8284 := (h_le_hyp_810 β h_step_hyp_9710).1
      have h_eq_hyp_3740 := (h_le_hyp_810 β' h_step_hyp_27056).1
      obtain ⟨matrix_linear_eq_lem_4296, -⟩ := (h_mem_hyp_1056 hB β h_le_hyp_8284).2 (hE h_step_hyp_9710)
      obtain ⟨-, -, -, hiff⟩ := h_step_hyp_23904 β h_le_hyp_8284 matrix_linear_eq_lem_4296
      have hc := (hiff (S.matrix_linear_eq_lem_3368 β') (S.artin_galois_ne_zero_lem_92.mpr h_eq_hyp_3740)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact h_norm_le_hyp_172 β h_step_hyp_9710 (S.inj_bij_eq_lem_2 h ▸ h_step_hyp_27056)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb h_val_hyp_304 using h_step_hyp_47926
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + (0 : ∀ j, SchemesCurvesNs8 L (S.K j)) i),
      ∀ P ∈ S.convexMeasureDef_14.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).2.val (y₁ (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 * S.gen (S.matrix_linear_eq_lem_3368 ⟨i, P⟩) ^ n) := by
    intro i hi
    apply sum_exists_lem_64 T S n i
    rw [card_zmod_eq_lem_24]
    have := hd i
    nlinarith
  choose artinGaloisDef_1116 core_arithmetic_eq_lem_9086 h_step_hyp_8510 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else artinGaloisDef_1116 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = artinGaloisDef_1116 i h := fun i h => by simp [y, h.ne']
  have h_lt_hyp_2266 : ∀ β ∈ S.convexMeasureDef_14, 0 < S.d β.1 → S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.matrix_linear_eq_lem_3368 β) (S.artin_galois_ne_zero_lem_92.mpr hβ)).mpr (by rw [S.prop_fld_1118]; exact h)
    exact this
  have h_eq_hyp_1098 : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact core_arithmetic_eq_lem_9086 i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.artin_galois_ne_zero_lem_92.mpr hβ
      generalize hγ : S.matrix_linear_eq_lem_3368 ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.matrix_linear_eq_lem_3368 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.prop_fld_1118]
      have core_arithmetic_eq_lem_15176 := h_step_hyp_8510 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at core_arithmetic_eq_lem_15176
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, core_arithmetic_eq_lem_15176, h_eq_hyp_1098]
    ·
      have core_arithmetic_eq_lem_15176 := h_step_hyp_8510 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (h_lt_hyp_2266 _ hβ h)]
      exact core_arithmetic_eq_lem_15176
  · obtain ⟨h_le_hyp_8284, h_eq_hyp_6626⟩ := h_le_hyp_810 β hβ
    obtain ⟨i, P⟩ := β
    have hj := h_lt_hyp_2266 _ h_le_hyp_8284 h_eq_hyp_6626
    have core_arithmetic_eq_lem_15176 := h_step_hyp_8510 i h_eq_hyp_6626 P (Finset.mem_preimage.mpr h_le_hyp_8284)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i h_eq_hyp_6626, core_arithmetic_eq_lem_15176]
    generalize hγ : S.matrix_linear_eq_lem_3368 ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.matrix_linear_eq_lem_3368 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.prop_fld_1118]
    have hb := h_val_hyp_304 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, h_eq_hyp_1098]

end Arithmetic2.Parshin.Loc
