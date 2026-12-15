import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic2590

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34 Arithmetic2.E.CoreArithmeticNs3364
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_le_lem_2314)

open CoreArithmeticNs2322 in
def IsPrimeExistsPred244 (T : WittSubspaceNs848) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) (𝒲 : List (ArtinGaloisJoinNs (ArtinGaloisNs1958 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic2.E.CoprimeLogStruct T Q J q y e →
    ∃ L : CoreArithmeticNs940 T s m (fun v l => Arithmetic2.artinGaloisDef (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
          (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) ∧
          MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic2.E.IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.IsAbsExistsPred308 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m Q' : ℕ} {𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T))}

theorem core_arithmetic_prop_lem_2982 (K : CoreArithmeticNs104 d T.n) (hK : K.Std) (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hsum : (𝒲.map absDef_456).sum ≤ 35 * m ^ 3) :
    IsPrimeExistsPred244 T s m Q' K.J 𝒲 := by
  have core_arithmetic_eq_lem_6156 : CoreArithmeticNs1654 := core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_6156 core_arithmetic_prop_lem_3032
  have val_fld_5506 : WittSubspaceNs928 := core_arithmetic_prop_lem_2590.val_fld_5506 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156
  have val_fld_4764 : IsCardLePred58 := core_arithmetic_prop_lem_2590.val_fld_4764 core_arithmetic_prop_lem_3032
  have val_fld_2834 : IsAbsEqZeroPred4 := core_arithmetic_prop_lem_2590.val_fld_2834 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156
  have val_fld_3010 : IsExpCardAbsExistsPred2 := core_arithmetic_prop_lem_2590.val_fld_3010 core_arithmetic_prop_lem_3032
  have val_fld_4668 : IsCoreArithmeticIffPred62 := core_arithmetic_prop_lem_2590.val_fld_4668 core_arithmetic_prop_lem_3032
  have val_fld_1808 : IsCoreArithmeticIffPred46 := core_arithmetic_prop_lem_2590.val_fld_1808 core_arithmetic_prop_lem_3032 val_fld_4668
  have val_fld_2424 : IsPrimeLePred4 := core_arithmetic_prop_lem_2590.val_fld_2424 core_arithmetic_prop_lem_3032
  have val_fld_5904 : CoreArithmeticNs2080 := core_arithmetic_prop_lem_2590.val_fld_5904 core_arithmetic_prop_lem_3032 val_fld_5506 val_fld_4764 val_fld_2834
  have upperBound : IsLogPrimeEqZeroPred := core_arithmetic_prop_lem_2590.upperBound core_arithmetic_prop_lem_3032
  have lin_indep_eq_lem_20 : IsLogPrimeEqZeroPred2 := core_arithmetic_prop_lem_2590.lin_indep_eq_lem_20 core_arithmetic_prop_lem_3032
  have val_fld_5784 : IsCoreArithmeticEqPred2832 := core_arithmetic_prop_lem_2590.val_fld_5784 core_arithmetic_prop_lem_3032
  have val_fld_3430 : CoreArithmeticNs600 := core_arithmetic_prop_lem_2590.val_fld_3430 core_arithmetic_prop_lem_3032 val_fld_5784
  have val_fld_3550 : IsCoreArithmeticEqPred3006 := core_arithmetic_prop_lem_2590.val_fld_3550 core_arithmetic_prop_lem_3032 val_fld_5784
  have val_fld_2290 : IsCoreArithmeticExistsPred104 := core_arithmetic_prop_lem_2590.val_fld_2290 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550
  have val_fld_6220 : IsCoreArithmeticEqPred2534 := core_arithmetic_prop_lem_2590.val_fld_6220 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506
  have matrix_linear_eq_lem_9562 : CombinatoricsGraphNs148 := core_arithmetic_prop_lem_2590.matrix_linear_eq_lem_9562 core_arithmetic_prop_lem_3032 val_fld_5784 core_arithmetic_eq_lem_6156 val_fld_5904
  have val_fld_3934 : CoreArithmeticNs376 := core_arithmetic_prop_lem_2590.val_fld_3934 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_2424
  have val_fld_4674 : CoreArithmeticNs3910 := core_arithmetic_prop_lem_2590.val_fld_4674 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834 val_fld_2424 val_fld_3934
  have val_fld_1302 : ConvexMeasureNs1380 := core_arithmetic_prop_lem_2590.val_fld_1302 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_4764
  have val_fld_4844 : CoreArithmeticNs3960 := core_arithmetic_prop_lem_2590.val_fld_4844 core_arithmetic_prop_lem_3032 val_fld_4674
  have val_fld_4268 : CoreArithmeticNs2804 := core_arithmetic_prop_lem_2590.val_fld_4268 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_4674 val_fld_1302 val_fld_4844
  have val_fld_6326 : IsPrimeEqPred66 := core_arithmetic_prop_lem_2590.val_fld_6326 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_2290 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_2708 : IsPrimeEqPred110 := core_arithmetic_prop_lem_2590.val_fld_2708 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_3010 val_fld_4674
  have val_fld_1636 : IsPrimeEqZeroPred4 := core_arithmetic_prop_lem_2590.val_fld_1636 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_3966 : IsLogPrimeEqZeroPred6 := core_arithmetic_prop_lem_2590.val_fld_3966 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_4764 val_fld_2834 val_fld_4668
  have val_fld_2994 : IsLogPrimeExistsPred4 := core_arithmetic_prop_lem_2590.val_fld_2994 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_3010
  have val_fld_3298 : IsCoreArithmeticEqPred1248 := core_arithmetic_prop_lem_2590.val_fld_3298 core_arithmetic_prop_lem_3032
  have val_fld_4408 : WittSubspaceNs246 := core_arithmetic_prop_lem_2590.val_fld_4408 core_arithmetic_prop_lem_3032
  have val_fld_1210 : IsCoreArithmeticEqPred2492 := core_arithmetic_prop_lem_2590.val_fld_1210 core_arithmetic_prop_lem_3032 val_fld_4408
  have val_fld_2398 : IsCoreArithmeticLePred252 := core_arithmetic_prop_lem_2590.val_fld_2398 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_1332 : IsCoreArithmeticExistsPred324 := core_arithmetic_prop_lem_2590.val_fld_1332 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_5506
  have val_fld_408 : IsCoreArithmeticEqPred652 := core_arithmetic_prop_lem_2590.val_fld_408 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834 core_arithmetic_eq_lem_6156 val_fld_1332
  have val_fld_4656 : IsAbsLePred196 := core_arithmetic_prop_lem_2590.val_fld_4656 core_arithmetic_prop_lem_3032 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_4408
  have val_fld_1890 : IsCoreArithmeticLePred462 := core_arithmetic_prop_lem_2590.val_fld_1890 core_arithmetic_prop_lem_3032
  have val_fld_5810 : CoreArithmeticNs3946 := core_arithmetic_prop_lem_2590.val_fld_5810 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_4764 val_fld_1890
  have val_fld_5406 : IsCoreArithmeticLePred316 := core_arithmetic_prop_lem_2590.val_fld_5406 core_arithmetic_prop_lem_3032 val_fld_5506 val_fld_1808 val_fld_4656 val_fld_1890
  have val_fld_6156 : CoreArithmeticNs2574 := core_arithmetic_prop_lem_2590.val_fld_6156 core_arithmetic_prop_lem_3032 val_fld_1210 val_fld_5810 val_fld_5406
  have val_fld_402 : IsCoreArithmeticEqZeroPred16 := core_arithmetic_prop_lem_2590.val_fld_402 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_6156 upperBound
  have corner : IsCoreArithmeticExistsPred8 := core_arithmetic_prop_lem_2590.corner core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_2090 : CoreArithmeticNs964 := core_arithmetic_prop_lem_2590.val_fld_2090 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_3298 val_fld_6156
  have val_fld_5162 : IsCoreArithmeticEqPred2654 := core_arithmetic_prop_lem_2590.val_fld_5162 core_arithmetic_prop_lem_3032 val_fld_5810 val_fld_5406
  have congruence : CoreArithmeticNs122 := core_arithmetic_prop_lem_2590.congruence core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_1808 val_fld_2398 val_fld_4656 val_fld_5810 val_fld_5406
  have liouville : Liouville := core_arithmetic_prop_lem_2590.liouville core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_1808 val_fld_4764 val_fld_2834 lin_indep_eq_lem_20 val_fld_6156 val_fld_402 corner
  have reduction : MatrixLinearNs112 := core_arithmetic_prop_lem_2590.reduction core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_4764 val_fld_5810 val_fld_5406
  have val_fld_6580 : CoreArithmeticNs2742 := core_arithmetic_prop_lem_2590.val_fld_6580 core_arithmetic_prop_lem_3032
  have val_fld_4702 : CoreArithmeticNs648 := core_arithmetic_prop_lem_2590.val_fld_4702 core_arithmetic_prop_lem_3032
  have val_fld_3388 : CoreArithmeticLawsNs6 := core_arithmetic_prop_lem_2590.val_fld_3388 core_arithmetic_prop_lem_3032 val_fld_6580 val_fld_4702
  have h_step_hyp_37960 : IsExpAbsExistsPred8 := core_arithmetic_prop_lem_1478 val_fld_5784 val_fld_6220 matrix_linear_eq_lem_9562 val_fld_4674 val_fld_4268 val_fld_6326
    val_fld_2708 val_fld_1636 val_fld_3966 val_fld_2994
  have hN : K.CoreArithmeticNs1444 := hK.num
  obtain ⟨h_coeff_eq_hyp_48, hlen, -⟩ := val_fld_6580 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.core_arithmetic_mem_lem_184
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_le_hyp_11174 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM combinatorics_graph_ne_zero_lem_98
  have h_exp_hyp_50 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (exp_abs_le_lem_8 combinatorics_graph_ne_zero_lem_98).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_11174) hN.core_arithmetic_le_lem_4924.le))
  obtain ⟨a, haM, h_step_hyp_2592⟩ := h_step_hyp_37960 K T.dep T.τ hK h_coeff_eq_hyp_48 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_exp_hyp_50
  refine ⟨a.q, a.q.2, haM, (hN.coreArithmeticDef_804 a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := val_fld_4702 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := val_fld_408 a hK h_coeff_eq_hyp_48
  have polynomial_rings_eq_lem_5442 : ∀ r ∈ T.rules, a.IsLogExistsPred52 r.ω := fun r hr =>
    h_step_hyp_2592 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := val_fld_3388 T a V s m Q' y e hN hT hQ hQ' hy polynomial_rings_eq_lem_5442 (val_fld_2090 a hN h_coeff_eq_hyp_48 V)
    (val_fld_5162 a hN h_coeff_eq_hyp_48 V) (congruence a hK h_coeff_eq_hyp_48 V) (liouville a hN h_coeff_eq_hyp_48 V)
  refine ⟨L, ?_⟩
  let g : CoreArithmeticNs2322.ArtinGaloisNs1958 T → G.CoreArithmeticModNs T.dep (T.ι → ℤ) :=
    G.CoreArithmeticModNs.map fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T => coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v.1
  have h_step_hyp_7150 : ∀ x ∈ 𝒲.map (fun x => x.map g), x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q := fun i => a.ConvexMeasureSitesNs2 (g i)) (fun i hi => (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_finrank_log_le_lem_8 : ((𝒲.map fun x => x.map g).map absDef_456).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (absDef_456 ∘ fun x : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T) => x.map g) = absDef_456 := funext fun x => abs_le_lem_2314 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400, E', h_exp_le_hyp_114, h_step_hyp_26672⟩ :=
    reduction a hN h_coeff_eq_hyp_48 V (𝒲.map fun x => x.map g) M h_step_hyp_7150 log_height_finrank_log_le_lem_8 hM h_exp_hyp_50
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_eq_hyp_1520 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.core_arithmetic_le_lem_5902
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 0 E',
    ?_, ?_, (val_fld_4408 ((P : ℕ) ^ T.n) a.q a.CombinatoricsGraphNs978 0 E' hunit).1 h_exp_le_hyp_114, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_eq_hyp_1520 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact h_eq_hyp_5400 h
  · rw [hN.core_arithmetic_le_lem_6066]
    exact K.S.exact P h_step_hyp_48220
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_le_hyp_11174
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.witt_subspace_le_of_submodule_lem_4 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.convex_measure_le_lem_2478
    linarith [hσ.1, hN.core_arithmetic_le_lem_6550]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.combinatorics_graph_le_lem_2554.le (by linarith [hσ.2, hN.tendsto_eventually_lem_46]) 3
      _ ≤ _ := (hN.coreArithmeticDef_804 P h_step_hyp_48220).1
  · intro y' hy'
    have hfr : ∀ v, G.matrix_linear_exists_lem T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 0 E') =
        absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v) E' := fun v =>
      (val_fld_4408 ((P : ℕ) ^ T.n) a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v) E' hunit).2 _ fun l =>
        zmod_eq_lem_18 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_eq_hyp_6570 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_le_hyp_12986 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.core_arithmetic_le_lem_4584 4) (by positivity), h_eq_hyp_6570]
      have matrix_linear_eq_lem_662 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [matrix_linear_eq_lem_662]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_12986 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_step_hyp_26672 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [abs_le_lem_2314] at h1
    have h2 : (x.map g).eval (fun i => a.abs_sum_eq_lem_10 i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.CoreArithmeticModNs.map fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.primeZmodDef_38 (K.S.ζ' P) (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 0 E') K.sig) := by
      rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12]
      congr 1
      funext i
      show (K.S.ζ' P (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.matrix_linear_exists_lem T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem core_arithmetic_prop_lem_1488 {S : ConvexMeasureNs412 d T.n} {b C : ℕ} {J t : ℝ} (pre : CoreArithmeticNs228 S b C J t (100 * m ^ 3))
    (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    (hsum : (𝒲.map absDef_456).sum ≤ 35 * m ^ 3) : IsPrimeExistsPred244 T s m Q' J 𝒲 :=
  have polynomial_rings_prop_of_finrank_lem : IsExpLePred20 := core_arithmetic_prop_lem_2590.val_fld_5556 core_arithmetic_prop_lem_3032
  have core_arithmetic_le_lem_6802 : IsCoreArithmeticEqPred1612 := core_arithmetic_prop_lem_2590.val_fld_5218 core_arithmetic_prop_lem_3032 polynomial_rings_prop_of_finrank_lem
  core_arithmetic_prop_lem_2982 (coreArithmeticDef_2936 S b J t (100 * m ^ 3)) ⟨core_arithmetic_le_lem_6802 _ _ _ _ _ _ pre, core_arithmetic_prop_lem_2590.val_fld_4362 core_arithmetic_prop_lem_3032 polynomial_rings_prop_of_finrank_lem core_arithmetic_le_lem_6802 _ _ _ _ _ _ pre,
    core_arithmetic_prop_lem_2590.val_fld_4578 core_arithmetic_prop_lem_3032 polynomial_rings_prop_of_finrank_lem core_arithmetic_le_lem_6802 _ _ _ _ _ _ pre, core_arithmetic_prop_lem_2590.val_fld_4350 core_arithmetic_prop_lem_3032 polynomial_rings_prop_of_finrank_lem core_arithmetic_le_lem_6802 _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end Arithmetic2.EffectiveAbcEngine
