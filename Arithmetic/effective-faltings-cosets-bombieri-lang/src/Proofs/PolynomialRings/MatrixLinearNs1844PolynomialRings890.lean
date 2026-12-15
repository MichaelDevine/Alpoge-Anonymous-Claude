module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_lem_890 {S : MatrixLinearNs708} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.CoreArithmeticNs62 S.E)} (hAB : A ⊆ B) {δ : S.G.CoreArithmeticNs62 K} (h : S.IsMvpolyPolyEqZeroPred46 A δ) :
    S.IsMvpolyPolyEqZeroPred46 B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem polynomial_rings_prop_lem_1012 (h_step_hyp_43276 : MatrixLinearNs1694) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_ne_zero_hyp_832 : PolynomialRingsNs1600 G)
    (val_fld_1746 : PolynomialRingsNs394 G) (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) (hS : S.PolynomialRingsNs1340 g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.PolynomialRingsNs368 g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (artinGaloisDef_1172 : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hspec : PolynomialRingsNs808 S.E W artinGaloisDef_1172)
    (h_eq_hyp_1274 : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval artinGaloisDef_1172 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (ArtinGaloisNs1088 : Fin (N + 1) → S.G.CoreArithmeticNs62 Ω₁)
    (pt : Fin (N + 1) → S.G.CoreArithmeticNs62 S.E) (artinGaloisDef_450 : Fin (N + 1) → Fin (S.r + 1) → ι)
    (h_step_hyp_29500 : ∀ i, (ArtinGaloisNs1088 i).ConvexMeasureNs74 fun l => W (artinGaloisDef_450 i l)) (matrix_linear_exists_lem_288 : ∀ i, (pt i).ConvexMeasureNs74 fun l => artinGaloisDef_1172 (artinGaloisDef_450 i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (h_step_hyp_22892 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) W artinGaloisDef_1172 hspec
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have h_mem_hyp_576 : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval artinGaloisDef_1172 q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval artinGaloisDef_1172 := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (ArtinGaloisNs1088 i, pt i) ∈ J := by
    intro i
    refine (matrix_eq_zero_lem_168 _ _).2 ⟨fun l => ⟨W (artinGaloisDef_450 i l), X (artinGaloisDef_450 i l), aeval_X W _⟩, h_step_hyp_29500 i, ?_⟩
    convert matrix_linear_exists_lem_288 i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • ArtinGaloisNs1088 i with hδ
  set y := ∑ i, c i • pt i with hy
  have h_step_hyp_30588 : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (ArtinGaloisNs1088 i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, h_step_hyp_48538, hzy⟩ := (matrix_eq_zero_lem_168 δ y).1 h_step_hyp_30588
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have h_lt_hyp_1472 : δ.ConvexMeasureNs74 fun l => aeval W (q l) := by
    convert h_step_hyp_48538 using 2 with l
    exact hq l
  have h_step_hyp_50516 : y.ConvexMeasureNs74 fun l => aeval artinGaloisDef_1172 (q l) := by
    convert hzy using 2 with l
    rw [← h_mem_hyp_576]
    congr 1
    exact Subtype.ext (by simp [hq])
  have matrix_linear_eq_zero_lem_508 : m ≤ 2 * m := by omega
  have h_mem_hyp_1064 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, h_le_hyp_232, hb₁⟩ := val_fld_1746 S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N ArtinGaloisNs1088
    (fun i l => W (artinGaloisDef_450 i l)) c h_mem_hyp_1064 hind fun i =>
      ⟨h_step_hyp_29500 i, (hc i).trans matrix_linear_eq_zero_lem_508, fun l => (hsize (artinGaloisDef_450 i l)).mono matrix_linear_eq_zero_lem_508⟩
  have h_le_hyp_4158 : 2 * m ≤ G^[1] m := hG.log_le_lem_14 (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.abelian_heights_le_lem_2 h_le_hyp_4158
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.abelian_heights_le_lem_2 hg₁) (by norm_num)
  have ideal_iff_lem_88 : 2 * m ≤ G (2 * m) := (hG.core_arithmetic_le_lem_36 _).le
  obtain ⟨o', b', T'', log_height_finrank_log_le_lem_8⟩ := Ψ.combinatorics_graph_le_lem_2338
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : General (G (G (2 * m))) W T' artinGaloisDef_1172 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_750 hspec hind fun h hb h0 =>
      h_eq_hyp_1274 h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have h_mem_hyp_1712 : y ∈ S.abelianHeightsDef_224 (P - Ψ.Q) := by
    rw [Ψ.val_fld_3694]
    exact h_step_hyp_22892
  have h_eq_hyp_2086 : (P - Ψ.Q).Specialises S.E δ :=
    h_ne_zero_hyp_832 S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (log_height_finrank_log_le_lem_8.mono (by omega)) ι W T' artinGaloisDef_1172 (hcard.trans (by omega)) hind
      hgen δ y q b₁ h_lt_hyp_1472 h_step_hyp_50516 h_le_hyp_232 hb₁ h_mem_hyp_1712
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P : Set (S.G.CoreArithmeticNs62 S.E)) δ := by
    have h := (S.matrix_linear_iff_lem_322 _ _).2 h_eq_hyp_2086
    rw [Ψ.val_fld_3694] at h
    exact polynomial_rings_prop_lem_890 (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, h_step_hyp_52370, hP₀⟩ := S.core_arithmetic_exists_lem_110 P
  have hloc : S.abelianHeightsDef_224 P = S.abelianHeightsDef_224 P₀ := by rw [← hP₀, S.matrix_linear_eq_lem_944]
  have hstab : S.artinGaloisDef_1462 P = S.artinGaloisDef_1462 P₀ := by
    unfold MatrixLinearNs708.artinGaloisDef_1462
    rw [hloc]
  have matrix_linear_ne_zero_lem_686 : S.CoreArithmeticNs3258 P₀ δ := h_step_hyp_43276 S K₀ Ω₁ P₀ δ h_step_hyp_52370 (hstab ▸ polynomial_rings_eq_lem_148)
  have hsum := matrix_linear_ne_zero_lem_686 (Ψ.lam b) (fun v core_arithmetic_eq_lem_15176 => by
    have h1 := (S.matrix_linear_eq_lem_11296 K₀.val P₀ v).2 core_arithmetic_eq_lem_15176
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have core_arithmetic_eq_lem_15176 : ∀ a, S.artinGaloisDef_1510 D δ a = ∑ i, (c i : Ω₁) * S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i) a := by
    intro a
    simp only [δ, MatrixLinearNs708.artinGaloisDef_1510, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [core_arithmetic_eq_lem_15176, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end Corollaries.LogCotangent.MatrixLinearNs1844
