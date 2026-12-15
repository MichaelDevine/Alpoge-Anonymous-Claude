import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisNs3182

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem polynomial_rings_eq_lem_1690 (Q : Place k F) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single Q 1 : SchemesCurvesNs8 k F) = 1 := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

private theorem artin_galois_le_lem_3652 (E : SchemesCurvesNs8 k F) (Q : Place k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem artin_galois_eq_lem_7816 (E : SchemesCurvesNs8 k F) (Q : Place k F) :
    (E - Finsupp.single Q 1 : SchemesCurvesNs8 k F) Q = E Q - 1 := by
  simp

private theorem artin_galois_eq_lem_8516 (E : SchemesCurvesNs8 k F) {P Q : Place k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : SchemesCurvesNs8 k F) P = E P := by
  simp [Ne.symm h]

variable [MatrixLinearNs232 k F]

private theorem artin_galois_exists_lem_946 (hN : FinrankStruct118) (hI : ArtinGaloisStruct230) (E : SchemesCurvesNs8 k F) (Q : Place k F)
    (h : 2 * (genus k F : ℤ) ≤ E.deg_ne_lem) : ∃ f ∈ matrixDef_200 k E, f ∉ matrixDef_200 k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have h_zmod_eq_hyp_14 : matrixDef_200 k E = matrixDef_200 k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (artin_galois_le_lem_3462 hI (artin_galois_le_lem_3652 E Q))
  have := hN k F E Q h
  rw [← h_zmod_eq_hyp_14] at this
  omega

private theorem artin_galois_ne_zero_lem_764 (hI : ArtinGaloisStruct230) {E : SchemesCurvesNs8 k F} {Q : Place k F} {f : F}
    (hf : f ∈ matrixDef_200 k E) (hn : f ∉ matrixDef_200 k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.nat_deg_exists_lem f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra coeff_ne_zero_of_val_lem
    apply hP
    rw [artin_galois_eq_lem_8516 E coeff_ne_zero_of_val_lem]
    exact hf P
  subst hPQ
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨core_arithmetic_eq_zero_lem_46, ?_⟩
  have h1 := (P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : SchemesCurvesNs8 k F) P) ≤ P.nat_deg_exists_lem f) := fun h => hP (Or.inr h)
  rw [artin_galois_eq_lem_7816] at h2
  omega

private theorem card_norm_ne_lem (hN : FinrankStruct118) (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (E : SchemesCurvesNs8 k F)
    (hE : 2 * (genus k F : ℤ) + 1 ≤ E.deg_ne_lem) {Q₁ Q₂ : Place k F} (coeff_ne_zero_of_val_lem : Q₁ ≠ Q₂) :
    ∃ q ∈ matrixDef_200 k E, ∃ q' ∈ matrixDef_200 k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.nat_deg_exists_lem (q / q') ∧ Q₂.nat_deg_exists_lem (q / q') ≤ -1 := by
  have hd : ∀ Q : Place k F, 2 * (genus k F : ℤ) ≤ (E - Finsupp.single Q 1).deg_ne_lem := by
    intro Q
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, polynomial_rings_eq_lem_1690]
    omega
  obtain ⟨q, hq, matrix_linear_lt_lem_254⟩ := artin_galois_exists_lem_946 hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := artin_galois_exists_lem_946 hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨polynomial_rings_eq_lem_1442, norm_le_lem_540⟩ := artin_galois_ne_zero_lem_764 hI hq matrix_linear_lt_lem_254
  obtain ⟨h_step_hyp_23164, h_step_hyp_41626⟩ := artin_galois_ne_zero_lem_764 hI hq' hqn'
  rw [artin_galois_eq_lem_8516 E (Ne.symm coeff_ne_zero_of_val_lem)] at norm_le_lem_540
  rw [artin_galois_eq_lem_8516 E coeff_ne_zero_of_val_lem] at h_step_hyp_41626
  have polynomial_rings_eq_lem_774 := (Q₁.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).mp (((hI k F _ q).mp hq) Q₁)
  have h_le_hyp_12590 := (Q₂.matrix_linear_iff_lem_570 h_step_hyp_23164).mp (((hI k F _ q').mp hq') Q₂)
  rw [artin_galois_eq_lem_7816] at polynomial_rings_eq_lem_774 h_le_hyp_12590
  refine ⟨q, artin_galois_le_lem_3462 hI (artin_galois_le_lem_3652 E Q₁) hq, q', artin_galois_le_lem_3462 hI (artin_galois_le_lem_3652 E Q₂) hq',
    polynomial_rings_eq_lem_1442, h_step_hyp_23164, ?_, ?_⟩
  · rw [Q₁.sum_prod_ne_zero_lem_10 hM polynomial_rings_eq_lem_1442 h_step_hyp_23164]
    omega
  · rw [Q₂.sum_prod_ne_zero_lem_10 hM polynomial_rings_eq_lem_1442 h_step_hyp_23164]
    omega

private theorem artin_galois_prop_lem_1422 (h_step_hyp_56208 : FinrankStruct102) (IsConvexMeasureExistsPred82 : AbsStruct76) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (hC : ArtinGaloisStruct412) : Infinite (Place k F) := by
  obtain ⟨x, hx, -⟩ := (MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (F := F)
  have witt_subspace_eq_zero_lem_174 : ∀ c : k, ∃ P : Place k F, P.suppSumProdDef 1 (x - algebraMap k F c) := by
    intro c
    have coeff_ne_zero_of_val_lem : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero coeff_ne_zero_of_val_lem
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_56208 k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (core_arithmetic_eq_lem_300 k (x - algebraMap k F c)⁻¹).artinGaloisDef_748 := by
      rw [IsPolyCoeffNatDegLePred6]
      exact_mod_cast hpos
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hz : (core_arithmetic_eq_lem_300 k (x - algebraMap k F c)⁻¹).artinGaloisDef_748 = 0 := by
      unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := core_arithmetic_eq_lem_7230 P
      rw [supp_eq_lem IsConvexMeasureExistsPred82 hy0 P, P.artin_galois_eq_lem_9850 hM coeff_ne_zero_of_val_lem]
      rw [P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using witt_subspace_eq_zero_lem_174
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').matrix_linear_eq_lem_4472 hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').abs_eq_zero_lem_240 hC h3)).symm

end ArtinGaloisNs3182

open ArtinGaloisNs3182 in
theorem artin_galois_eq_lem_4412 : IsArtinGaloisEqPred510 := by
  intro _ h_ne_zero_hyp_1494 _ hN hSub hSR h_step_hyp_18912 hH h_step_hyp_56208 hI IsConvexMeasureExistsPred82 hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k F : ℤ) + 1 ≤ (n • Φ.K + 0).deg_ne_lem := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, h_ne_zero_hyp_1494 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (Place k F) := artin_galois_prop_lem_1422 h_step_hyp_56208 IsConvexMeasureExistsPred82 hM hA hC
  have hsep : ∀ Q₁ Q₂ : Place k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.nat_deg_exists_lem f ∧ Q₂.nat_deg_exists_lem f ≤ -1 := by
    intro Q₁ Q₂ coeff_ne_zero_of_val_lem
    obtain ⟨q, hq, q', hq', polynomial_rings_eq_lem_1442, h_step_hyp_23164, h1, h2⟩ := card_norm_ne_lem hN hI hM _ IsPolyCoeffNatDegLePred6 coeff_ne_zero_of_val_lem
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', h_step_hyp_23164, rfl⟩,
      div_ne_zero polynomial_rings_eq_lem_1442 h_step_hyp_23164, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Place k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (Place k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, h_le_hyp_8228, core_arithmetic_eq_zero_lem_46, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at h_le_hyp_8228
    obtain ⟨c, rfl⟩ := h_le_hyp_8228
    have hc : c ≠ 0 := by
      rintro rfl
      exact core_arithmetic_eq_zero_lem_46 (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨prop_fld_2202, hfin⟩ := hSub k F L hbot
  have := prop_fld_2202
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.IsPolynomialRingsLePred L)
  have h_step_hyp_55370 : Q ∈ T := (hT Q).1 rfl
  have h_sum_eq_zero_hyp : Q.matrix_linear_ne_zero_lem_412 L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, h_log_le_hyp_482, coeff_ne_zero_of_val_lem⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have val_fld_5822 : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h_step_hyp_55370, h⟩
    rw [val_fld_5822, Finset.sum_singleton, h_sum_eq_zero_hyp] at hsum
    omega
  obtain ⟨f, h_le_hyp_8228, core_arithmetic_eq_zero_lem_46, h1, h2⟩ := hsep Q Q₂ coeff_ne_zero_of_val_lem.symm
  have h_ne_zero_hyp_494 : (⟨f, h_le_hyp_8228⟩ : L) ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (congrArg Subtype.val h)
  have r1 := h_step_hyp_18912 k L F Q ⟨f, h_le_hyp_8228⟩ h_ne_zero_hyp_494
  have r2 := h_step_hyp_18912 k L F Q₂ ⟨f, h_le_hyp_8228⟩ h_ne_zero_hyp_494
  rw [(hT Q₂).2 h_log_le_hyp_482] at r2
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap L F ⟨f, h_le_hyp_8228⟩ = f := rfl
  rw [mvpoly_poly_coeff_eq_lem_106] at r1 r2
  rw [h_sum_eq_zero_hyp] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.matrix_linear_ne_zero_lem_412 L : ℤ) := Int.natCast_nonneg _
  nlinarith

end Arithmetic2.CoreArithmeticNs3662
