import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.PolynomialRings.MPolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs610LogHeightLog
import Proofs.MatrixLinear.EMatrixLinearEq
import Proofs.WittSubspace.PolynomialRingsNs1890AbelianHeightsLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1032LogCardSum
import Proofs.ArtinGalois.MatrixLinearNs1530IntegralArtinGaloisEq
import Proofs.CoreArithmetic.ECoreArithmeticEqPart12
import Proofs.CoreArithmetic.XCoreArithmeticEq
import Proofs.AbelianHeights.PolynomialRingsNs188AbsAbelianHeightsEq
import Proofs.ArtinGalois.PolynomialRingsPolyNs4ArtinGaloisEq
import Proofs.CoreArithmetic.XCoreArithmeticEqPart2
import Proofs.CoreArithmetic.MCoreArithmeticEq
import Proofs.CoreArithmetic.MAbelianHeightsEq
import Proofs.PolynomialRings.MTotDegLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.WittSubspaceNs610

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

theorem val_le_of_mvpoly_poly_lem_26 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem abelian_heights_eq_lem_2394 (h_step_hyp_5708 : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (P : MvpolyPolyStruct20) :
    bind₁ (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) P) = P :=
  (h_step_hyp_5708 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem abelian_heights_eq_lem_672 (h_step_hyp_5708 : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (P : MvpolyPolyStruct20) :
    bind₁ (wittSubspaceDef_454 j c) (bind₁ (IsMvpolyPolyLtPred6 j c) P) = P :=
  (h_step_hyp_5708 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem abelian_heights_eq_lem_2688 (h_step_hyp_5708 : IsMvpolyPolyTotDegLePred10) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : MvpolyPolyStruct20) :
    aeval (fun i => aeval η (IsMvpolyPolyLtPred6 j c i)) (bind₁ (wittSubspaceDef_454 j c) P) = aeval η P := by
  have h := aeval_bind₁ η (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) P)
  rw [abelian_heights_eq_lem_2394 h_step_hyp_5708] at h
  exact h.symm

theorem abelian_heights_eq_lem_1962 {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : MvpolyPolyStruct20) :
    aeval η (bind₁ (IsMvpolyPolyLtPred6 j c) P) = aeval (fun i => aeval η (IsMvpolyPolyLtPred6 j c i)) P :=
  aeval_bind₁ η (IsMvpolyPolyLtPred6 j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → MvpolyPolyStruct20} {η : Fin 10 → MvpolyPolyStruct378} (hG : IsMvpolyPolyPropPred194 z δ ξ m η)
    (P : MvpolyPolyStruct20) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem abelian_heights_eq_of_poly_lem_2 {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial MvpolyPolyStruct20) (u : MvpolyPolyStruct20) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem coeff_nat_deg_mem_of_poly_lem_4 {R : Type} [CommRing R] (MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (η : Fin 10 → R) (U V : MvpolyPolyStruct20) :
    coeffNatDegSumDef_20 MatrixLinearNs2128 η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (MatrixLinearNs2128.natDegree + 1),
        MatrixLinearNs2128.coeff n * U ^ n * V ^ (MatrixLinearNs2128.natDegree - n)) := by
  simp [coeffNatDegSumDef_20, ev, map_sum, map_mul, map_pow]

theorem val_le_of_prime_spectrum_lem_36 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (mvpolyPolyDef_302 y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem abelian_heights_eq_lem_1064 {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → MvpolyPolyStruct20} (hLP : IsMvpolyPolyMvpolyLePred δ lam mu)
    (ξ x : Fin 10 → F) (val_fld_4140 : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext val_fld_4140] at h
  exact h.symm

theorem convex_measure_le_lem_3816 {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → MvpolyPolyStruct20)
    (val_fld_4140 : ∀ i, aeval ξ (lam i) = x i) (P : MvpolyPolyStruct20) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext val_fld_4140]

theorem abelian_heights_eq_lem_2778 {F : Type} [Field F] (y q : Fin 5 → F) : aeval (mvpolyPolyDef_302 y q) abelianHeightsDef_110 = q 0 - y 0 := by
  simp only [abelianHeightsDef_110, mvpolyPolyDef_1216, mvpolyPolyDef_290, map_sub, aeval_X, mvpolyPolyDef_302, Fin.append_left, Fin.append_right]

theorem abelian_heights_eq_lem_2204 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (lam : Fin 10 → MvpolyPolyStruct20) (η : Fin 10 → MvpolyPolyStruct378) :
    mvpolyPolyMvpolyDef_136 lam η = aeval η (bind₁ lam abelianHeightsDef_110) := by
  simp [mvpolyPolyMvpolyDef_136, mvpolyPolyMvpolyDef_294, mvpolyPolyMvpolyDef_70, abelianHeightsDef_110, mvpolyPolyDef_1216, mvpolyPolyDef_290]

theorem abelian_heights_prop_lem_660 {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.MatrixLinearNs1300 y M) : Core.MatrixLinearNs1300 y M' := by
  intro i hi
  obtain ⟨G, hG, IsPolyCoeffNatDegLePred6, hD⟩ := hL i hi
  exact ⟨G, hG, IsPolyCoeffNatDegLePred6.trans h, hD⟩

theorem abelian_heights_subset_lem_6 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (wittSubspaceDef_454 j c i).vars ⊆ {i, j} := by
  unfold wittSubspaceDef_454
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : MvpolyPolyStruct20) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem abelian_heights_subset_lem (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (IsMvpolyPolyLtPred6 j c i).vars ⊆ {i, j} := by
  unfold IsMvpolyPolyLtPred6
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : MvpolyPolyStruct20).vars ⊆ (X i : MvpolyPolyStruct20).vars ∪ (C (c i : ℤ) * X j : MvpolyPolyStruct20).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : MvpolyPolyStruct20) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem abelian_heights_subset_lem_10 (f : Fin 10 → MvpolyPolyStruct20) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : MvpolyPolyStruct20) (hP : P.vars ⊆ IsPolynomialRingsLtPred94 z) :
    (bind₁ f P).vars ⊆ IsPolynomialRingsLtPred94 z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [IsPolynomialRingsLtPred94, hj]

theorem coeff_nat_deg_eq_of_poly_lem_4 (lam : Fin 10 → MvpolyPolyStruct20) (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20) :
    (polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β').coeff 0 =
      C (((T' + μ).factorial ^ MatrixLinearNs2128.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff) := by
  unfold polyPolyDef_4
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range MatrixLinearNs2128.natDegree,
      (Polynomial.C (MatrixLinearNs2128.coeff (MatrixLinearNs2128.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (MatrixLinearNs2128.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem abelian_heights_le_lem_986 (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.abelianHeightsDef_240 K := by
  unfold Core.abelianHeightsDef_240
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem log_abs_ne_zero_lem (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem abelian_heights_le_of_log_abs_lem (I H d IsMvpolyPolyTotDegEqZeroPred2 : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (core_arithmetic_le_lem_1142 : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < IsMvpolyPolyTotDegEqZeroPred2) : I ≤ H / d / IsMvpolyPolyTotDegEqZeroPred2 + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr core_arithmetic_le_lem_1142
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_le_lem_1616 E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have core_arithmetic_eq_lem_23628 : 0 ≤ H / d / IsMvpolyPolyTotDegEqZeroPred2 := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end AbelianHeightsNs446.X.WittSubspaceNs610

namespace AbelianHeightsNs446.X

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E Height

attribute [local irreducible] AbelianHeightsNs446.Core.abelianHeightsDef_240

theorem abelian_heights_prop_lem_402 (h_step_hyp_45120 : MvpolyPolyStruct374) (h_step_hyp_36316 : MvpolyPolyStruct120) (h_step_hyp_31976 : MvpolyPolyStruct382) (h_step_hyp_47538 : MvpolyPolyStruct192) (h_step_hyp_47266 : MvpolyPolyStruct296) (h_mem_hyp_1612 : PureShimura)
    (h_step_hyp_55540 : PolyCoeffNatDegStruct2) (h_step_hyp_31468 : AbelianHeightsStruct152) (h_step_hyp_5624 : AbelianHeightsNs446.M.PolynomialRingsStruct72) (h_le_hyp_9894 : AbelianHeightsNs446.M.MatrixLinearNs2616) (h_step_hyp_43756 : AbelianHeightsNs446.M.MatrixLinearNs228)
    (hX1 : PolynomialRingsNs1846) (hX2 : PolynomialRingsNs1210) (h_le_hyp_8760 : PolynomialRingsNs1130) (h_step_hyp_14252 : PrimeSpectrumStruct) (h_step_hyp_662 : PolyPrimeSpectrumValStruct) (h_step_hyp_11922 : PolyCoeffNatDegStruct6) : SchemesCurvesNs568 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m h_le_hyp_11792 h_log_abs_hyp_18 hS h_step_hyp_20206 hlm hm
  classical
  have h_step_hyp_5708 := AbelianHeightsNs446.E.polynomial_rings_eq_lem_3948
  have h_eq_hyp_5768 := AbelianHeightsNs446.X.witt_subspace_ne_zero_lem_24
  have hδ : 1024 ≤ δ := hK.trans h_le_hyp_11792
  have hK1 : 1 ≤ K := by omega
  have h_ne_zero_hyp_806 : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.abelianHeightsDef_240 K := fun e he =>
    WittSubspaceNs610.abelian_heights_le_lem_986 K δ e hK1 h_log_abs_hyp_18 he
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h_step_hyp_53500 : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => WittSubspaceNs610.log_abs_ne_zero_lem δ a (by omega)
  have h_lt_hyp_842 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h_ideal_norm_ideal_lt_hyp_12 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h_ne_zero_hyp_280 : 0 ≤ Height.logHeight (Core.primeSpectrumDef_30 y q) := logHeight_nonneg _
  have h_eq_hyp_742 : ∀ i, ξ i = aeval (mvpolyPolyDef_302 y q) (mu i) := WittSubspaceNs610.abelian_heights_eq_lem_1064 hS.2.1 ξ (mvpolyPolyDef_302 y q) hS.2.2.1
  have h_step_hyp_13328 : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [h_eq_hyp_742 i]
    exact WittSubspaceNs610.val_le_of_mvpoly_poly_lem_26 w _ (WittSubspaceNs610.val_le_of_prime_spectrum_lem_36 w y q hy' hq') _
  have h_step_hyp_6366 : aeval ξ (bind₁ lam abelianHeightsDef_110) = q 0 - y 0 := by
    rw [WittSubspaceNs610.convex_measure_le_lem_3816 ξ (mvpolyPolyDef_302 y q) lam hS.2.2.1, WittSubspaceNs610.abelian_heights_eq_lem_2778]
  obtain ⟨MvpolyPolyStruct378, _, _, η, hη⟩ := h_step_hyp_45120 F (mvpolyPolyDef_302 y q) z δ ξ lam mu m hδ hS
  obtain ⟨h_step_hyp_12974, h_step_hyp_59172, h_step_hyp_58784, h_step_hyp_50728, h_step_hyp_59602, -⟩ := h_step_hyp_47538 F y q hy hq ht z δ ξ lam mu m hδ hS h_step_hyp_20206 MvpolyPolyStruct378 η hη
  have h_sum_hyp_218 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378, TorusFourierNs6 z η d i :=
    h_step_hyp_31976 F MvpolyPolyStruct378 z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378 := fun i =>
    if h : i.val < z then (h_sum_hyp_218 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (h_sum_hyp_218 i h).exists.choose_spec
  by_cases h_mem_hyp_3830 : ∀ i : Fin 10, i.val < z → d i (mvpolyPolyMvpolyDef_70 lam η 0) = 0
  · left
    have h := h_step_hyp_47266 F y q z δ ξ lam mu m MvpolyPolyStruct378 η d hδ hS hη hd h_mem_hyp_3830
    have hΘ : ConvexMeasureNs86 δ ≤ Core.abelianHeightsDef_240 K := by
      unfold ConvexMeasureNs86
      exact h_ne_zero_hyp_806 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at h_mem_hyp_3830
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, h_step_hyp_55018⟩ := h_mem_hyp_3830
  have h_le_hyp_8876 : z ≤ 10 := hS.1
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, val_fld_4070, h_nat_deg_le_hyp_108, h_le_hyp_4490, h_step_hyp_34784⟩ := h_step_hyp_55540 F y q ht z δ ξ lam mu m hδ hS MvpolyPolyStruct378 η hη
  have h_eq_zero_hyp_124 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← h_step_hyp_6366, WittSubspaceNs610.abelian_heights_eq_of_poly_lem_2]
    apply WittSubspaceNs610.transfer hη
    rw [← WittSubspaceNs610.abelian_heights_eq_of_poly_lem_2, ← WittSubspaceNs610.abelian_heights_eq_lem_2204]
    exact h_step_hyp_34784

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with h_step_hyp_26602
    have core_arithmetic_le_lem_1142 : n0 ≠ 0 := by
      intro h
      apply val_fld_4070
      rw [hC, h, map_zero]
    have hI := h_eq_hyp_5768 F S ξ (q 0 - y 0) N n0 core_arithmetic_le_lem_1142 hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨h_step_hyp_13328 w' hy' hq', ht', ?_⟩
      rw [h_eq_zero_hyp_124]
      simp only [Core.primeSpectrumPrimeSpectrumDef_4, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (h_le_hyp_4490 0).2.2
      rw [hC, ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact WittSubspaceNs610.abelian_heights_le_of_log_abs_lem _ _ _ _ n0 (δ ^ 312) (Core.abelianHeightsDef_240 K) hI hn (h_ne_zero_hyp_806 312 (by norm_num)) core_arithmetic_le_lem_1142
      h_ne_zero_hyp_280 h_lt_hyp_842 h_ideal_norm_ideal_lt_hyp_12

  have h_le_hyp_10988 : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, h_step_hyp_17248, -, h_step_hyp_14646, h_step_hyp_11374⟩ := h_step_hyp_31468 F z δ ξ m MvpolyPolyStruct378 η hη w hw (mvpolyPolyMvpolyDef_70 lam η 0) d hd
    ⟨i0, matrix_linear_eq_zero_lem_1390, h_step_hyp_55018⟩ (N.coeff 0) (h_le_hyp_4490 0).1 h_le_hyp_10988
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (h_step_hyp_17248 i).trans (by have := (h_le_hyp_4490 0).2.1; omega)
  let h_eq_hyp_4026 := abelianHeightsDef_824 w c1 ξ
  let sum_eq_lem_1224 := abelianHeightsDef_584 w c1 lam
  let abs_le_lem_452 := abelianHeightsDef_480 w c1 mu
  let m1 := abelianHeightsDef_584 w c1 m
  let h_norm_le_hyp_56 : Fin 10 → MvpolyPolyStruct378 := fun i => aeval η (IsMvpolyPolyLtPred6 w c1 i)
  have hS1 : IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ h_eq_hyp_4026 sum_eq_lem_1224 abs_le_lem_452 m1 :=
    (h_mem_hyp_1612 F (mvpolyPolyDef_302 y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have val_fld_1682 : ∀ i, aeval h_eq_hyp_4026 (sum_eq_lem_1224 i) = mvpolyPolyDef_302 y q i := hS1.2.2.1
  have h_le_hyp_6070 : IsMvpolyPolyPropPred194 z δ h_eq_hyp_4026 m1 h_norm_le_hyp_56 := h_step_hyp_36316 F MvpolyPolyStruct378 z δ ξ m η w c1 hwz hη
  have h_eventually_hyp_10 : ∀ P : MvpolyPolyStruct20, aeval h_norm_le_hyp_56 (bind₁ (wittSubspaceDef_454 w c1) P) = aeval η P := fun P =>
    WittSubspaceNs610.abelian_heights_eq_lem_2688 h_step_hyp_5708 η w c1 P
  have h_step_hyp_7964 : ∀ P : MvpolyPolyStruct20, aeval h_eq_hyp_4026 (bind₁ (wittSubspaceDef_454 w c1) P) = aeval ξ P := fun P =>
    WittSubspaceNs610.abelian_heights_eq_lem_2688 h_step_hyp_5708 ξ w c1 P
  have hy1 : mvpolyPolyMvpolyDef_70 sum_eq_lem_1224 h_norm_le_hyp_56 = mvpolyPolyMvpolyDef_70 lam η := funext fun i => h_eventually_hyp_10 _
  have polynomial_rings_eq_lem_774 : mvpolyPolyMvpolyDef_294 sum_eq_lem_1224 h_norm_le_hyp_56 = mvpolyPolyMvpolyDef_294 lam η := funext fun i => h_eventually_hyp_10 _
  have core_arithmetic_eq_lem_1284 : mvpolyPolyMvpolyDef_136 sum_eq_lem_1224 h_norm_le_hyp_56 = mvpolyPolyMvpolyDef_136 lam η := by simp only [mvpolyPolyMvpolyDef_136, hy1, polynomial_rings_eq_lem_774]
  have h_step_hyp_8494 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378, TorusFourierNs6 z h_norm_le_hyp_56 d i :=
    h_step_hyp_31976 F MvpolyPolyStruct378 z δ h_eq_hyp_4026 m1 h_norm_le_hyp_56 h_le_hyp_6070
  let d1 : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378 := fun i =>
    if h : i.val < z then (h_step_hyp_8494 i h).exists.choose else 0
  have core_arithmetic_eq_lem_3242 : ∀ i : Fin 10, i.val < z → TorusFourierNs6 z h_norm_le_hyp_56 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (h_step_hyp_8494 i h).exists.choose_spec
  have h_step_hyp_20208 : d1 w (mvpolyPolyMvpolyDef_70 sum_eq_lem_1224 h_norm_le_hyp_56 0) ≠ 0 := by
    rw [hy1]
    exact h_step_hyp_11374 (d1 w) (core_arithmetic_eq_lem_3242 w hwz)
  by_cases core_arithmetic_eq_lem_7230 : ∀ i : Fin 10, i.val < z → AbelianHeightsNs446.M.IsSumEqPred14 (d1 i) (mvpolyPolyMvpolyDef_70 sum_eq_lem_1224 h_norm_le_hyp_56) 0
  · right; left
    exact WittSubspaceNs610.abelian_heights_prop_lem_660 y _ _ (h_ne_zero_hyp_806 14 (by norm_num))
      (h_le_hyp_9894 F y q hy hq ht z δ h_eq_hyp_4026 sum_eq_lem_1224 abs_le_lem_452 m1 hδ matrix_linear_eq_lem_13028 hS1 MvpolyPolyStruct378 h_norm_le_hyp_56 d1 h_le_hyp_6070 (by rw [hy1]; exact h_step_hyp_12974)
        core_arithmetic_eq_lem_3242 w hw h_step_hyp_20208 core_arithmetic_eq_lem_7230)
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨core_arithmetic_le_lem_4728, hi1, h_step_hyp_55270⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨n, hn, -⟩ := h_step_hyp_5624 MvpolyPolyStruct378 (d1 core_arithmetic_le_lem_4728) (mvpolyPolyMvpolyDef_70 sum_eq_lem_1224 h_norm_le_hyp_56) (by rw [hy1]; exact h_step_hyp_50728)
  obtain ⟨n', hn', -⟩ := h_step_hyp_5624 MvpolyPolyStruct378 (d1 core_arithmetic_le_lem_4728) (mvpolyPolyMvpolyDef_294 sum_eq_lem_1224 h_norm_le_hyp_56) (by rw [polynomial_rings_eq_lem_774]; exact h_step_hyp_59602)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact h_step_hyp_55270 hn
  have h_eq_hyp_1676 := h_step_hyp_43756 F y q hy hq ht z δ h_eq_hyp_4026 sum_eq_lem_1224 abs_le_lem_452 m1 hδ matrix_linear_eq_lem_13028 hS1 MvpolyPolyStruct378 h_norm_le_hyp_56 d1 h_le_hyp_6070
    ⟨by rw [hy1]; exact h_step_hyp_12974, by rw [polynomial_rings_eq_lem_774]; exact h_step_hyp_59172⟩ core_arithmetic_eq_lem_3242 w hw h_step_hyp_20208 core_arithmetic_le_lem_4728 hi1 n n' hn hn' hnn
  let complex_analytic_mem_lem_96 : MvpolyPolyStruct20 →+* MvpolyPolyStruct20 := (bind₁ (wittSubspaceDef_454 w c1)).toRingHom
  let N' := N.map complex_analytic_mem_lem_96
  have h_coeff_hyp_74 : ∀ i, N'.coeff i = bind₁ (wittSubspaceDef_454 w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have val_fld_2826 := fun H => h_step_hyp_5708 10 w c1 (δ ^ 14 + 1) hc1 H
  have h_step_hyp_42300 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [h_coeff_hyp_74, (val_fld_2826 _).1]
    exact (h_le_hyp_4490 i).2.1
  have h_step_hyp_25462 : ∀ i, mvpolyPolySuppDef_6 (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [h_coeff_hyp_74]
    calc _ ≤ mvpolyPolySuppDef_6 (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (val_fld_2826 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (h_le_hyp_4490 i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (h_le_hyp_4490 i).2.1
  have h_step_hyp_3684 : ∀ i, (N'.coeff i).vars ⊆ IsPolynomialRingsLtPred94 z := fun i => by
    rw [h_coeff_hyp_74]
    exact WittSubspaceNs610.abelian_heights_subset_lem_10 _ z w hwz (WittSubspaceNs610.abelian_heights_subset_lem_6 w c1) _ (h_le_hyp_4490 i).1
  have h_step_hyp_58478 : CombinatoricsGraphNs888 w (N'.coeff 0) := by
    rw [h_coeff_hyp_74]
    exact h_step_hyp_14646
  have h_nat_deg_le_hyp_86 : N'.natDegree ≤ mvpolyPolyDef_1386 δ := Polynomial.natDegree_map_le.trans h_nat_deg_le_hyp_108
  have h_eq_zero_hyp_10 : (N'.map (ev h_eq_hyp_4026)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev h_eq_hyp_4026).comp complex_analytic_mem_lem_96 = ev ξ := RingHom.ext fun P => h_step_hyp_7964 P
    rw [this]
    exact h_eq_zero_hyp_124
  have h_ne_zero_hyp_448 : mvpolyPolyMvpolyDef_136 sum_eq_lem_1224 h_norm_le_hyp_56 ≠ 0 := by
    rw [core_arithmetic_eq_lem_1284]
    exact h_step_hyp_58784
  obtain ⟨c, hc, abs_sum_le_lem_246, h_step_hyp_40142⟩ := hX1 F z δ h_eq_hyp_4026 sum_eq_lem_1224 m1 hδ MvpolyPolyStruct378 h_norm_le_hyp_56 h_le_hyp_6070 w hw (N'.coeff 0) h_step_hyp_58478
    (h_step_hyp_42300 0) h_ne_zero_hyp_448 h_eq_hyp_1676
  obtain ⟨MatrixLinearNs2128, h_step_hyp_25710, hPdeg, h_step_hyp_11224, h_step_hyp_59982, hcop⟩ := hX2 F y q z δ h_eq_hyp_4026 sum_eq_lem_1224 abs_le_lem_452 m1 hδ hS1 MvpolyPolyStruct378 h_norm_le_hyp_56 h_le_hyp_6070
    w hw (N'.coeff 0) h_step_hyp_58478 (h_step_hyp_42300 0) c hc h_ne_zero_hyp_448 abs_sum_le_lem_246 (fun nu π hp h0 => (h_step_hyp_40142 nu π hp h0).2)
  have h_tot_deg_le_hyp_4 : MatrixLinearNs2128.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg MatrixLinearNs2128.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have h_le_hyp_12190 : mvpolyPolySuppDef_6 MatrixLinearNs2128.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ MatrixLinearNs2128.natDegree)).trans h_step_hyp_11224
  obtain ⟨α, β', h_step_hyp_8196, h_eq_hyp_9166, h_ne_zero_hyp_1856, h_eq_hyp_3232, h_step_hyp_8860, h_step_hyp_24480, h_step_hyp_48460, h_le_hyp_7408, h_le_hyp_8284, h_step_hyp_2134⟩ :=
    h_le_hyp_8760 z δ w hw hδ (N'.coeff 0) MatrixLinearNs2128.leadingCoeff h_step_hyp_58478 (h_step_hyp_42300 0) (h_step_hyp_25462 0) (h_step_hyp_25710 _) h_tot_deg_le_hyp_4
      h_le_hyp_12190 hcop
  have h_step_hyp_47172 : coeffNatDegSumDef_20 MatrixLinearNs2128 h_eq_hyp_4026 ((q 0 - y 0) ^ polynomialRingsDef_702 δ) (aeval (mvpolyPolyDef_302 y q) (polySumDef_12 (polynomialRingsDef_702 δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ polynomialRingsDef_702 δ = aeval h_eq_hyp_4026 ((bind₁ sum_eq_lem_1224 abelianHeightsDef_110) ^ polynomialRingsDef_702 δ) := by
      rw [map_pow, WittSubspaceNs610.convex_measure_le_lem_3816 h_eq_hyp_4026 _ sum_eq_lem_1224 val_fld_1682, WittSubspaceNs610.abelian_heights_eq_lem_2778]
    have e2 : aeval (mvpolyPolyDef_302 y q) (polySumDef_12 (polynomialRingsDef_702 δ) c) = aeval h_eq_hyp_4026 (bind₁ sum_eq_lem_1224 (polySumDef_12 (polynomialRingsDef_702 δ) c)) :=
      (WittSubspaceNs610.convex_measure_le_lem_3816 h_eq_hyp_4026 _ sum_eq_lem_1224 val_fld_1682 _).symm
    rw [e1, e2, WittSubspaceNs610.coeff_nat_deg_mem_of_poly_lem_4]
    apply WittSubspaceNs610.transfer h_le_hyp_6070
    rw [← WittSubspaceNs610.coeff_nat_deg_mem_of_poly_lem_4, map_pow, ← WittSubspaceNs610.abelian_heights_eq_lem_2204]
    exact h_step_hyp_59982

  have h_step_hyp_17196 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (h_eq_hyp_4026 i) ≤ 1 := by
    intro w' hy' hq' i
    exact WittSubspaceNs610.val_le_of_mvpoly_poly_lem_26 w' ξ (h_step_hyp_13328 w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.abelianHeightsDef_240 K, Core.WittSubspaceNs48 w' y q T) → ∀ T', 1 ≤ T' →
      T' + polynomialRingsDef_702 δ ≤ Core.abelianHeightsDef_240 K → ∀ w' ∈ S,
      Core.primeSpectrumPrimeSpectrumDef_4 w' (((polyPolyDef_4 sum_eq_lem_1224 (polynomialRingsDef_702 δ) T' c N' MatrixLinearNs2128 α β').map (ev h_eq_hyp_4026)).eval (q 0 - y 0)) ≤
        Core.primeSpectrumPrimeSpectrumDef_4 w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' h_step_hyp_10942 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact h_step_hyp_662 F w' y q h_eq_hyp_4026 sum_eq_lem_1224 val_fld_1682 (h_step_hyp_17196 w' hy' hq') (polynomialRingsDef_702 δ) T' c N' MatrixLinearNs2128 α β' ht h_eq_zero_hyp_10 h_step_hyp_47172
      (h_step_hyp_14252 F w' y q (polynomialRingsDef_702 δ) T' c hT' ht (hSt w' hw' _ h_step_hyp_10942))
  have h_le_hyp_5812 : 1 + polynomialRingsDef_702 δ ≤ δ ^ 29 := by
    unfold polynomialRingsDef_702
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := h_step_hyp_53500 28
    omega
  have h_nat_deg_le_hyp_32 : MatrixLinearNs2128.natDegree ≤ δ ^ 43 := by
    have := hPdeg MatrixLinearNs2128.natDegree le_rfl
    omega
  by_cases h_step_hyp_6416 : (α * N'.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp h_step_hyp_6416
    set nb : ℤ := (α * N'.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).coeff 0 with h_step_hyp_96
    have hnb : nb ≠ 0 := by
      intro h
      apply h_ne_zero_hyp_1856
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + polynomialRingsDef_702 δ).factorial ^ MatrixLinearNs2128.natDegree : ℕ) : ℤ) * nb with h_step_hyp_26602
    have core_arithmetic_le_lem_1142 : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have h_step_hyp_40776 : (polyPolyDef_4 sum_eq_lem_1224 (polynomialRingsDef_702 δ) 1 c N' MatrixLinearNs2128 α β').coeff 0 = C n0 := by
      rw [WittSubspaceNs610.coeff_nat_deg_eq_of_poly_lem_4, hC, h_step_hyp_26602, map_mul]
    have val_fld_5822 : 1 + polynomialRingsDef_702 δ ≤ Core.abelianHeightsDef_240 K := h_le_hyp_5812.trans (h_ne_zero_hyp_806 29 (by norm_num))
    have hI := h_eq_hyp_5768 F S h_eq_hyp_4026 (q 0 - y 0) (polyPolyDef_4 sum_eq_lem_1224 (polynomialRingsDef_702 δ) 1 c N' MatrixLinearNs2128 α β') n0 core_arithmetic_le_lem_1142 h_step_hyp_40776
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨h_step_hyp_17196 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl val_fld_5822 w' hw'
        rwa [pow_one] at h)
    have h_le_hyp_12412 : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := h_step_hyp_2134
      rw [hC, ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98] at h
      exact h
    have h_le_hyp_9768 : (1 + polynomialRingsDef_702 δ).factorial ≤ 2 ^ ((1 + polynomialRingsDef_702 δ) * (1 + polynomialRingsDef_702 δ)) := by
      calc (1 + polynomialRingsDef_702 δ).factorial ≤ (1 + polynomialRingsDef_702 δ) ^ (1 + polynomialRingsDef_702 δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + polynomialRingsDef_702 δ)) ^ (1 + polynomialRingsDef_702 δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + polynomialRingsDef_702 δ) * (1 + polynomialRingsDef_702 δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + polynomialRingsDef_702 δ) * (1 + polynomialRingsDef_702 δ) * MatrixLinearNs2128.natDegree + δ ^ 1530 ≤ Core.abelianHeightsDef_240 K := by
      have h1 : (1 + polynomialRingsDef_702 δ) * (1 + polynomialRingsDef_702 δ) * MatrixLinearNs2128.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul h_le_hyp_5812 h_le_hyp_5812) h_nat_deg_le_hyp_32
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := h_step_hyp_53500 1530
      exact le_trans (by omega) (h_ne_zero_hyp_806 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + polynomialRingsDef_702 δ) * (1 + polynomialRingsDef_702 δ) * MatrixLinearNs2128.natDegree + δ ^ 1530) := by
      rw [h_step_hyp_26602, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h_le_hyp_9768 _) h_le_hyp_12412
    rw [← Finset.sum_div] at hI ⊢
    exact WittSubspaceNs610.abelian_heights_le_of_log_abs_lem _ _ _ _ n0 _ (Core.abelianHeightsDef_240 K) hI hn hE core_arithmetic_le_lem_1142 h_ne_zero_hyp_280 h_lt_hyp_842 h_ideal_norm_ideal_lt_hyp_12
  have h_lt_hyp_278 : 0 < (α * N'.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).totalDegree := Nat.pos_of_ne_zero h_step_hyp_6416
  obtain ⟨T', CoreArithmeticNs646, hD0, hT', h_step_hyp_23340, SchemesCurvesNs450, h_step_hyp_15332, h_step_hyp_17122, h_step_hyp_38064, h_eq_hyp_6460, h_step_hyp_59082⟩ :=
    h_step_hyp_11922 F y q z δ K h_eq_hyp_4026 sum_eq_lem_1224 abs_le_lem_452 m1 hK h_le_hyp_11792 hS1 w hw c1 hc1 c N' MatrixLinearNs2128 α β' hc h_step_hyp_58478 h_nat_deg_le_hyp_86
      (fun i => ⟨h_step_hyp_3684 i, h_step_hyp_42300 i, h_step_hyp_25462 i⟩) h_step_hyp_25710 hPdeg h_step_hyp_11224 h_step_hyp_8196 h_eq_hyp_9166 h_step_hyp_8860 h_step_hyp_24480 h_le_hyp_7408 h_le_hyp_8284
      h_eq_hyp_3232 h_lt_hyp_278 h_step_hyp_48460 h_eq_zero_hyp_10
  right; right
  intro S hSt
  have h_tot_deg_le_hyp_86 : (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450).totalDegree ≤ CoreArithmeticNs646 := by
    rw [(val_fld_2826 SchemesCurvesNs450).2.1]
    exact h_step_hyp_38064
  have h_step_hyp_48728 : bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450 ≠ 0 := by
    intro h
    apply h_step_hyp_15332
    rw [← WittSubspaceNs610.abelian_heights_eq_lem_672 h_step_hyp_5708 w c1 SchemesCurvesNs450, h, map_zero]
  have h_subset_hyp_170 : (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450).vars ⊆ IsPolynomialRingsLtPred94 z :=
    WittSubspaceNs610.abelian_heights_subset_lem_10 _ z w hwz (WittSubspaceNs610.abelian_heights_subset_lem w c1) _ h_step_hyp_17122
  have zmodDef_48 : aeval ξ (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450) = aeval h_eq_hyp_4026 SchemesCurvesNs450 := WittSubspaceNs610.abelian_heights_eq_lem_1962 ξ w c1 SchemesCurvesNs450
  have coeff_ne_zero_of_val_lem : aeval ξ (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450) ≠ 0 := h_step_hyp_20206 _ h_step_hyp_48728 h_subset_hyp_170 h_eq_hyp_6460
  have h_le_hyp_14072 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_hyp_10942 : T' + polynomialRingsDef_702 δ ≤ Core.abelianHeightsDef_240 K := by
    have h1 : polynomialRingsDef_702 δ ≤ δ ^ 673 := by
      unfold polynomialRingsDef_702
      exact deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := h_step_hyp_53500 673
    exact le_trans (by omega) (h_ne_zero_hyp_806 674 (by norm_num))
  have h_mem_hyp_232 : ∀ w' ∈ S, Core.primeSpectrumPrimeSpectrumDef_4 w' (aeval ξ (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450)) ≤
      Core.primeSpectrumPrimeSpectrumDef_4 w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [zmodDef_48]
    exact h_step_hyp_59082 w' (h_step_hyp_17196 w' hy' hq') (hR S hSt T' h_le_hyp_14072 h_step_hyp_10942 w' hw')
  have h5 := finrank_lt_lem_76 F y q ξ δ lam mu hS.2.1 hS.2.2.1 K CoreArithmeticNs646 T' _ S hK1 h_le_hyp_11792 hD0 hT' h_tot_deg_le_hyp_86 h_eq_hyp_6460
    coeff_ne_zero_of_val_lem h_mem_hyp_232
  have h_le_hyp_2356 : 2 * ConvexMeasureNs86 δ ≤ Core.abelianHeightsDef_240 K := by
    unfold ConvexMeasureNs86
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := h_step_hyp_53500 20000
    exact h.trans (h_ne_zero_hyp_806 20001 (by norm_num))
  have h_step_hyp_39672 : 2 * (ConvexMeasureNs86 δ : ℝ) ≤ (Core.abelianHeightsDef_240 K : ℝ) := by exact_mod_cast h_le_hyp_2356
  linarith


theorem abelian_heights_eq_lem_470 (h_step_hyp_43756 : AbelianHeightsNs446.M.MatrixLinearNs228) (hX2 : PolynomialRingsNs1210) (h_step_hyp_11922 : PolyCoeffNatDegStruct6) : SchemesCurvesNs568 :=
  abelian_heights_prop_lem_402 AbelianHeightsNs446.E.artin_galois_eq_lem_6056 AbelianHeightsNs446.E.artin_galois_eq_lem_8396 AbelianHeightsNs446.E.combinatorics_graph_eq_lem_5068 AbelianHeightsNs446.E.core_arithmetic_eq_lem_21034 AbelianHeightsNs446.E.core_arithmetic_eq_lem_18844
    AbelianHeightsNs446.X.core_arithmetic_eq_lem_13408 AbelianHeightsNs446.X.core_arithmetic_eq_lem_3178 AbelianHeightsNs446.X.core_arithmetic_eq_lem_20602 AbelianHeightsNs446.M.polynomial_rings_eq_lem_3500 AbelianHeightsNs446.M.abelian_heights_eq_lem_1062 h_step_hyp_43756
    AbelianHeightsNs446.X.artin_galois_eq_lem_2254 hX2 AbelianHeightsNs446.X.core_arithmetic_eq_lem_4784 AbelianHeightsNs446.X.abelian_heights_eq_lem_144 AbelianHeightsNs446.X.abelian_heights_eq_lem_2488 h_step_hyp_11922

end AbelianHeightsNs446.X
