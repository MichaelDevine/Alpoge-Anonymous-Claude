import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

private theorem core_arithmetic_eq_lem_9328 (cl : LinearRecurrenceNs64) (hD : CoreArithmeticNs1114) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (Y : Frame k F) (R : Place k F) {t : F} (ht : Y.D t = 1) (h : R.nat_deg_exists_lem t ≠ 0) : Y.K R = R.nat_deg_exists_lem t - 1 := by
  have hz := R.matrix_linear_exists_lem_1188 cl.val_fld_3306
  obtain ⟨h0, hK⟩ := Y.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 R hz
  have := (((hD k F Y R _ hz).1 0 _ (matrix_linear_eq_lem_294 ((Y.D R.polynomial_rings_exists_lem_18)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308]) t h).2
  rw [hK, ← R.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h0, ← this]
  simp [ht]

open IntermediateField in
theorem artin_galois_eq_lem_1614 : IsMatrixLinearEqPred64 := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.val_fld_5046
  obtain ⟨E, hE⟩ : ∃ E : SchemesCurvesNs8 k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.deg_ne_lem = 2 := by rw [hE, witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690, polynomial_rings_eq_lem_1690]; rfl
  have coreArithmeticDef_660 : E P = 1 := by simp [hE, hPQ]
  have coreArithmeticDef_482 : E Q = 1 := by simp [hE, hPQ]
  have coreArithmeticDef_1016 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, IsCombinatoricsGraphLePred42⟩ := hex (by rw [hg, deg]; norm_num) P
  replace IsCombinatoricsGraphLePred42 : P.nat_deg_exists_lem f = -1 := by omega
  have low : ∀ R, -E R ≤ R.nat_deg_exists_lem f := fun R => (R.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).1 ((cl.val_fld_2362 k F E f).1 hf R)
  have core_arithmetic_le_lem_4224 : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.val_fld_270 k F P c (by rintro rfl; exact core_arithmetic_eq_zero_lem_46 (by simpa using h))
    rw [← h] at this
    omega
  have mvpolyPolyProdDef_12 : Q.nat_deg_exists_lem f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ matrixDef_200 k (Finsupp.single P 1 : SchemesCurvesNs8 k F) := (cl.val_fld_2362 k F _ _).2 fun R => Or.inr (by
      rw [R.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ matrixDef_200 k (Finsupp.single P 1 : SchemesCurvesNs8 k F) := (cl.val_fld_2362 k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, IsCombinatoricsGraphLePred42]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [coreArithmeticDef_1016 R hR hR'] at this)
    have h3 := cl.val_fld_3828 k F (Finsupp.single P 1) (by rw [hg, polynomial_rings_eq_lem_1690]; norm_num)
    rw [hg, polynomial_rings_eq_lem_1690] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : matrixDef_200 k (Finsupp.single P 1 : SchemesCurvesNs8 k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact core_arithmetic_le_lem_4224 c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, IsPolyCoeffNatDegLePred6⟩ := cl.artinGaloisDef_748 k F f core_arithmetic_le_lem_4224
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.nat_deg_exists_lem f = -1 → R ∈ (core_arithmetic_eq_lem_300 k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46]
      omega
    rw [SchemesCurvesNs8.artinGaloisDef_748, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P IsCombinatoricsGraphLePred42) (mem Q mvpolyPolyProdDef_12) hPQ fun R _ h => by
      have := low R
      rw [coreArithmeticDef_1016 R h.1 h.2] at this
      rw [supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46]
      omega, supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46, supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46, IsCombinatoricsGraphLePred42, mvpolyPolyProdDef_12] at IsPolyCoeffNatDegLePred6
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.val_fld_4124 k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact core_arithmetic_le_lem_4224 c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have h_ne_zero_hyp_766 : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : Place k F) g, (R.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ)).nat_deg_exists_lem (σ g) = R.nat_deg_exists_lem g := fun R g =>
    (cl.val_fld_4910 k F F (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) R g).1
  have hQ : Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = P := by
    by_contra h
    by_cases h' : Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.artin_galois_eq_lem_9850 cl.val_eq_lem_308 core_arithmetic_eq_zero_lem_46, mvpolyPolyProdDef_12]; rfl)).2 σ 1 h'
        (artin_galois_eq_lem_1044 (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ))
      have h2 := tr Q f
      rw [coreArithmeticDef_1016 _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.val_fld_2444 k F f core_arithmetic_le_lem_4224
  let Y : Frame k F := ⟨f, D, hD1⟩
  have polynomialRingsDef_192 := core_arithmetic_eq_lem_9328 cl hD Y P hD1 (by omega)
  have h_eq_hyp_6208 := core_arithmetic_eq_lem_9328 cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ matrixDef_200 k E := fun c => Submodule.sub_mem _ hf
    ((cl.val_fld_2362 k F _ _).2 fun R => R.sum_mem_lem_1812 (by have := e0 R; omega) (R.artin_galois_eq_lem_1500 cl.val_fld_270 c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.nat_deg_exists_lem (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [coreArithmeticDef_1016 R hR.2.1 hR.1] at h0
    have h1 := (R.matrix_linear_iff_lem_570 (sub_ne_zero.2 (core_arithmetic_le_lem_4224 _))).1 (R.core_arithmetic_eq_lem_11278 cl (Or.inr h0))
    have h2 := core_arithmetic_eq_lem_9328 cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (core_arithmetic_le_lem_4224 _)) {R}
    rw [Finset.sum_singleton, coreArithmeticDef_1016 R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.val_fld_2456 k F Y
    rw [hg, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (core_arithmetic_le_lem_4224 _)) {R.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ), R}
      rw [map_sub, σf, h_ne_zero_hyp_766] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ))
      omega
    have h := tr R g
    rwa [this] at h

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
