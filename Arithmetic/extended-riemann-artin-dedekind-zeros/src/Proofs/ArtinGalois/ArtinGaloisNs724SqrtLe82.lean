module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_le_lem_82 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r F → ∀ (cF : ℕ) (K : ArtinGaloisStruct606 E m r F cF),
      dist (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166))
          (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.convex_measure_ne_zero_lem_166 (K.G.n - i.1.1))
            (fun i => K.G.CoreArithmeticNs3984 i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 h_mem_hyp_2948 hmn hr1 h_lin_indep_hyp_70 hch cF K
  classical
  set G := K.G with h_step_hyp_17858
  set n := G.n with h_step_hyp_60768
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set coreArithmeticDef_1844 : ℕ → E.w.W.M.F := fun j => E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (n - j)) (G.CoreArithmeticNs3984 j) (G.X j) with h_le_hyp_5110
  have h_step_hyp_35408 : ∀ j, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (K.C.convex_measure_ne_zero_lem_166 (n - j)) := fun j => K.core_arithmetic_prop_of_prime_lem_8 _ (Nat.sub_le _ _)
  have h_step_hyp_25760 : MatrixLinearNs1134 fun o (j : Fin n) => G.X j o := by
    have h0 := G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (convex_measure_iff_lem_316 (E := fun j : Fin n => G.X j)).1 h_step_hyp_25760
  have combinatoricsGraphDef_90 : ∀ j : Fin n, ConvexMeasureNs1540 E.w E.sc m (G.CoreArithmeticNs3984 j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  obtain ⟨𝒦, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := E.w.W) hI (x := fun j : Fin n => coreArithmeticDef_1844 j)
    (fun j => ⟨E.ℛ.coreArithmeticDef_824 _ (h_step_hyp_35408 j) (combinatoricsGraphDef_90 j) (hu j), E.ℛ.fix _ (h_step_hyp_35408 j) (combinatoricsGraphDef_90 j) (hu j)⟩)
  have h_lt_hyp_1170 : ∀ j < n, coreArithmeticDef_1844 j ∈ 𝒦 := fun j hj => h_step_hyp_17542 ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : artinGaloisDef_1188 E.ℛ G K.C.convex_measure_ne_zero_lem_166 = coreArithmeticDef_1844 0 ⊞₂ core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844 := by
    show core_arithmetic_prop_lem_1546 (Finset.range n) coreArithmeticDef_1844 = _
    rw [hrange]
    exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5106 hK h0s fun j hj => h_lt_hyp_1170 j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have h_prod_mem_hyp_4 : E.artinGaloisDef_332 (fun i : {j : Fin n // 1 ≤ j.1} => K.C.convex_measure_ne_zero_lem_166 (n - i.1.1)) (fun i => G.CoreArithmeticNs3984 i.1.1)
      (fun i => G.X i.1.1) = core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844 := by
    rw [hs, PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hK emb (fun i _ => h_lt_hyp_1170 _ i.1.2)]
    rfl
  rw [h_prod_mem_hyp_4, hsplit]
  refine (AnalyticZeroFree.Field.CoreArithmeticNs2216.core_arithmetic_le_of_prime_lem_46 E.S.res _ _).trans ?_
  have prod_prop_lem : dist (coreArithmeticDef_1844 0 ⊞₂ core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844) (core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844) ≤ norm_integral_eq_of_measurable_lem (coreArithmeticDef_1844 0) := by
    have h := convex_measure_eq_lem_7224 (coreArithmeticDef_1844 0) (core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844) 0 (core_arithmetic_prop_lem_1546 s coreArithmeticDef_1844)
    rw [convex_measure_eq_lem_2438, dist_self, add_zero] at h
    exact h
  refine prod_prop_lem.trans ?_
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have hP : K.C.convex_measure_ne_zero_lem_166 (n - 0) = E.IsSubmoduleIffPred (F r) := by
    rw [Nat.sub_zero, K.prop_fld_2302 n le_rfl, hn]
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) norm_le_lem_26 (h_step_hyp_35408 0) (h_step_hyp_35408 0) (combinatoricsGraphDef_90 ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  change norm_integral_eq_of_measurable_lem (coreArithmeticDef_1844 0) ≤ _
  have h2 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1844 0) ^ 2 - sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1844 0) ^ 2 - sumDef_634 m (K.C.convex_measure_ne_zero_lem_166 (n - 0)) (K.C.convex_measure_ne_zero_lem_166 (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := h_eq_hyp_8490
    rwa [hP] at h3
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ IsConvexMeasureExistsPred82 (by omega)
    linarith
  have h_lt_hyp_1728 : 0 < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_lt_hyp_1880 : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82) k
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h_mem_hyp_1064 : 0 < E.sc.T ^ E.matrixDef_284 := pow_pos h_lt_hyp_1728 _
    have h_step_hyp_47176 : 0 < (E.Z ^ k) ^ 2 := pow_pos h_lt_hyp_1880 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.matrixDef_284 := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ h_lt_hyp_1880.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hE.1
      nlinarith [pow_pos h_lt_hyp_1728 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.matrixDef_284 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ h_mem_hyp_1064, inv_mul_eq_div, le_div_iff₀ h_step_hyp_47176]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 h_lt_hyp_1880.le
  have hsq : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1844 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, h_ideal_eq_hyp_18]
  exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end ArtinDedekindLSeries.ArtinGaloisNs724

end
