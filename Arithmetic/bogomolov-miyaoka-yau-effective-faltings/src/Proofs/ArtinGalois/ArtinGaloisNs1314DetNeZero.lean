import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGalois94

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem det_ne_zero_lem_178 (o : CoreArithmeticNs14) (hN : IsMatrixEqPred56) : IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => ∀ B z G' D',
    ArtinGaloisStruct472 L t x B → CoreArithmeticNs1444 L t B (D' + PolynomialRingsNs1076) PolynomialRingsNs2010 PolynomialRingsNs1076 z → IsMatrixLinearLePred8 L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    IsMatrixEqPred64 ε e → CoreArithmeticNs908 L Ω G e M → B PolynomialRingsNs2010 (M (.last _) - D) = B PolynomialRingsNs2010 PolynomialRingsNs2010 ∧
      B (convex_measure_eq_lem_120 K t) (M (.last _) - D) = B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 ∧ (∀ i : Fin (r + 1),
        B PolynomialRingsNs2010 (M i.castSucc - D) = matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 ∧ B (convex_measure_eq_lem_120 K t) (M i.castSucc - D) = 0) ∧
      ∀ a, General ν P a ε → (∀ b : ArtinGaloisDefsNs6 L t, b.1 a = 1 → ∀ V, MatrixLinearNs622 b.1 V → GeneralPosition PolynomialRingsNs1076 V 1) →
        B PolynomialRingsNs2010 PolynomialRingsNs2010 - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, abs_exists_lem_148, convexMeasureDef_662, hT, hB, hG⟩ : ArtinGaloisNs206 ∧ MatrixLinearStruct228 ∧ IsAbelianHeightsExistsPred240 ∧ MatrixLinearLocalNs2 ∧ ArtinGaloisNs1784 ∧ MatrixLinearNs820 :=
    ⟨o.k, o.abs_exists_lem_148, o.gen, o.det_eq_lem_342, o.val_fld_2028, o.val_fld_134⟩
  have := hK.closed
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.val_fld_1726 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h ε e m M he hm hM
  have hf : IsMatrixLinearLePred8 L Ω B (convex_measure_eq_lem_120 K t) := by
    rw [convex_measure_eq_lem_120, IsSubmoduleIffPred, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.core_arithmetic_eq_lem_8186 _
  have top : ∀ N, B N (M (.last _) - D) = B N (PolynomialRingsNs2010 - PolynomialRingsNs1076) := fun N =>
    (abs_exists_lem_148.statement_type_bridge L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (abs_exists_lem_148.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (convexMeasureDef_662 K V).1 (PolynomialRingsNs2010 - PolynomialRingsNs1076)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, IsMatrixLinearLePred8 L Ω B N → matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B N (convex_measure_eq_lem_120 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B N (convex_measure_eq_lem_120 K t) + B N PolynomialRingsNs1076 := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -matrixLinearDef_900 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (m b i i)) :=
      funext fun b => by simp [log_le_lem_40]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ mvpolyPolySumDef_62.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, mvpolyPolySumDef_62.val_fld_2324.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have artinGaloisDef_670 : ∀ i : Fin (r + 1), B (convex_measure_eq_lem_120 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.artin_galois_prop_of_ideal_lem_22, hn.IsArtinGaloisExistsPred252] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.MatrixLinearNs1342, sub_zero], by rw [top, map_sub, hn.IsArtinGaloisExistsPred252, sub_zero], fun i => ⟨?_, artinGaloisDef_670 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.val_fld_2798
    rw [hn.MatrixLinearNs1342, hI.symm PolynomialRingsNs2010 (convex_measure_eq_lem_120 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(abs_exists_lem_148.statement_type_bridge L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, artinGaloisDef_670, mul_zero]
  have polynomial_rings_not_lem_24 := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + B PolynomialRingsNs1076 PolynomialRingsNs1076 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.MatrixLinearNs1342, hI.symm PolynomialRingsNs1076 PolynomialRingsNs2010]
    ring
  have t2 := hn.PolynomialRingsNs1028
  have a2 := (two (.last r) _ polynomial_rings_not_lem_24).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (convex_measure_eq_lem_120 K t), artinGaloisDef_670, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.coreArithmeticDef_2528]

theorem artin_galois_eq_lem_9760 : WittSubspaceNs1142 := by
  intro o polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : MatrixLinearLocalNs2 ∧ ArtinGaloisNs1554 ∧ ArtinGaloisNs2064 ∧ MatrixLinearNs566 := ⟨o.det_eq_lem_342, o.core_arithmetic_eq_lem_6186, o.thin, o.flag⟩
  have hS := det_ne_zero_lem_178 o hS L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.val_fld_1726 ha0
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := polynomial_rings_eq_lem_2330 L Ω K t x hb hK _ _ G e mvpoly_poly_submodule_exists_lem_6
  obtain ⟨M', hM'⟩ := polynomial_rings_eq_lem_2330 L Ω K t x hb hK _ _ G e' mvpoly_poly_submodule_exists_lem_6
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hS ε e M hε he hM
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := hS 1 e' M' (by simp) matrix_linear_eq_zero_lem_1192 hM'
  have s1 := (hT L Ω t hb _ ν h.val_fld_1726 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.val_fld_1726 1 (by simp)).2.1
  set δ := submoduleDef_78 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : IsMatrixLinearLePred8 L Ω B (convex_measure_eq_lem_120 K t) := artin_galois_prop_lem_94 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have matrixDef_200 := hn.matrixDef_200
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := hδ.trans_lt polynomial_rings_eq_lem_774
  have ev : ∀ N, B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) N = B PolynomialRingsNs2010 N + q * B (convex_measure_eq_lem_120 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by
    rw [ev, hI.symm PolynomialRingsNs2010, hI.symm (convex_measure_eq_lem_120 K t) (_ + _), ev, ev, hn.artin_galois_prop_of_ideal_lem_22, hI.symm PolynomialRingsNs2010 (convex_measure_eq_lem_120 K t)]
    ring
  have Hc : B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) (∑ i, (M i - D)) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + (q + δ) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (core_arithmetic_ne_zero_lem_70 i).1, (core_arithmetic_ne_zero_lem_70 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by positivity
  have key := polynomial_rings_eq_lem L Ω K t x hb hK B hI _ _ G e e' M M' D (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h)
  · rw [HH, Hc] at key
    have linear_recurrence_eq_lem_486 : (B PolynomialRingsNs2010 PolynomialRingsNs2010 + (q + δ) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010) ^ 2 ≤ (B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have linear_recurrence_eq_lem_500 := matrix_linear_le_lem_512 a hg ha
    have linear_recurrence_eq_lem_320 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have linear_recurrence_eq_lem_844 := mul_lt_mul_of_pos_right norm_le_lem_540 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at linear_recurrence_eq_lem_844
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182]
      positivity
    · rw [(matrix_linear_ne_zero_lem_334 i).1, (matrix_linear_ne_zero_lem_334 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.val_fld_2798 N hN') (mul_nonneg polynomial_rings_eq_lem_1442.le (hf N hN'))

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
