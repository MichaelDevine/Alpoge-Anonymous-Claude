module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart70

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998.ArtinGaloisNs1588

open AnalyticZeroFree

theorem artin_galois_not_lem_68 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.val_fld_6058.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.val_fld_5168.le
  linarith

theorem artin_galois_eq_lem_6194 (g : CoreArithmeticNs2422) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 j) (i : ℕ) :
    (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact artin_galois_not_lem_68 g h' hi hμ
    · exact artin_galois_not_lem_68 g h' hμ hi

theorem artin_galois_eq_zero_lem_738 (g : CoreArithmeticNs2422) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 j) :
    g.sumDef_520 i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold CoreArithmeticNs2422.sumDef_520
  by_cases hm : m = 0
  · simp [hm, artin_galois_eq_lem_6194 g hμ]
  · simp [hm]

theorem artin_galois_mem_lem_116 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.CoreArithmeticNs2604 (g.sumDef_520 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [artin_galois_eq_zero_lem_738 g i₀ i₁ m hμ, artin_galois_eq_zero_lem_738 g i₀ i₁ m hμ']
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem artin_galois_le_lem_3606 (g : CoreArithmeticNs2422) (n : ℕ) :
    ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) ∧ g.CoreArithmeticNs2604 (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998.ArtinGaloisNs1588

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem artin_galois_prop_lem_1590 (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y),
      IsArtinGaloisPropPred126 x y I.hxy X (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) σ lo MatrixLinearNs2022 ∧ MatrixLinearNs2022.ConvexMeasureNs1968 lo' hi' := by
  classical
  have hx : ∀ m μ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) m μ = IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ := by
    intro m μ
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
    rw [if_pos trivial, ← I.val_fld_2528, I.matrix_linear_eq_lem_8496.extend_apply]
  have hy : ∀ τ m μ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.val_fld_2062 ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ = 0 := by
    intro m μ hm
    simp [IsLogExpNeZeroPred, CoreArithmeticNs2422.sumDef_520, show m ≠ 0 by omega]
  have val_fld_5822 : 1 ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have h_le_hyp_14072 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ val_fld_5822
  have h_mem_hyp_1064 : sc.T ^ c ≤ g.β := K.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ h_le_hyp_14072).trans h_mem_hyp_1064
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * val_fld_3224 := le_mul_of_one_le_right (by linarith) val_fld_5822
    have h2 : 1 ≤ g.β * val_fld_3224 := h_le_hyp_2972.trans h1
    have h3 : g.β * val_fld_3224 ≤ (g.β * val_fld_3224) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.val_fld_6442]
  have hQ : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have h_eq_hyp_5570 : lo ≤ g.β * sc.T ^ 2 := by
    have h_le_hyp_14986 : val_fld_3224 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ val_fld_5822 (by norm_num)
    have h2 : val_fld_3224 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_14986 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * val_fld_3224 ^ 2 := I.sum_le_lem_802
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.ConvexMeasureNs1540 (fun α => AlgebraicNumbers (pos α)) := K.artin_galois_prop_lem_2710 fun α => K.artin_galois_eq_lem_3100 (I.prop_fld_2228 α)
  have h_step_hyp_22042 : ∀ α, ConvexMeasureNs1910 sc.n (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) ∧ g.CoreArithmeticNs2604 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) ∧
      ∀ m μ, IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p) m μ ≤ 1 := by
    intro α
    have J := K.U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, ArtinGaloisNs1588.artin_galois_mem_lem_116 g (K.prop_fld_1274 α), J.le_one⟩
    have hs := J.convex_measure_eq_lem_2594
    rw [K.val_fld_6466.2.1] at hs
    exact hs
  have zmodDef_48 : ∀ γ τ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (γ, τ) = 0 ∨
      ∃ α, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (γ, τ) = IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
        rw [if_pos hτ, I.matrix_linear_eq_lem_8496.extend_apply]
      · refine Or.inl ?_
        simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have h_eq_hyp_3968 : K.IsArtinGaloisPropPred120 AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases zmodDef_48 γ τ with h | ⟨α, h⟩
    · rw [h]
      exact ArtinGaloisNs1588.artin_galois_le_lem_3606 g sc.n
    · rw [h]
      exact h_step_hyp_22042 α
  have hint : ∀ m μ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, σ) m μ ≤ CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) m μ ∧
      CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) (m + 1) μ ≤ CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have val_fld_2332 : ∀ m μ, (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) m μ : ℝ) - CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) m μ : ℝ) -
        CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, σ) m μ) ∧
      lo * ((CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, σ) m μ : ℝ) - CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases ArtinGaloisNs2930.artin_galois_eq_zero_lem_440 g (K.iA α₀) (artinGaloisDef_1616 p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.prop_fld_2060 m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ h_le_hyp_14072)
      linarith [I.convex_measure_le_lem_1784]
  have heq : ∀ τ', τ' ≠ σ → CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (x, τ') = CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨MatrixLinearNs2022, h_step_hyp_56438⟩ := ArtinGaloisNs1150.artin_galois_prop_of_card_lem_92 K hc hc₂ h_eq_hyp_3968 hν I.deriv_norm_eventually_lem I.hxy hQ σ I.convex_measure_le_lem_1784 h_eq_hyp_5570 hint val_fld_2332 heq
  refine ⟨MatrixLinearNs2022, h_step_hyp_56438, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_hyp_56438
  rw [ha, ha] at h
  have e1 : IsCoreArithmeticExistsPred320 x y I.hxy none = x := rfl
  have e2 : IsCoreArithmeticExistsPred320 x y I.hxy (some (.inr MatrixLinearNs2022.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.prop_fld_2060 m μ h

theorem artin_galois_le_lem_2022 (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : artinGaloisDef_1386 p ≠ 1 := fun h => I.hσ ((artin_galois_iff_lem_66 p K.frob).1 h)
  have hf2 : 2 ≤ artinGaloisDef_1386 p := by
    have := ArtinGaloisNs230.prime_le_lem_48 p
    omega
  have hP2 : (2 : ℝ) ≤ artinGaloisDef_310 p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (artinGaloisDef_310 p : ℝ) ≤ artinGaloisDef_1616 p := by
    unfold artinGaloisDef_1616
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := log_exp_ne_zero_lem_4 g (K.iA α₀) (show 1 ≤ artinGaloisDef_1616 p by linarith)
  have hpos : 0 < IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p)) := by
    have hl : Real.log 2 ≤ Real.log (artinGaloisDef_1616 p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.prop_fld_1322
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have h_step_hyp_49946 : IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p)) = 0 := by simp [IsPrimeSumIntegralNeZeroPred, h0]
    linarith
  exact (I.prop_fld_2060 0 μ hμ).1.trans (I.prop_fld_2060 0 μ hμ).2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998
