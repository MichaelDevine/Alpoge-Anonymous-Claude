module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGalois2970
public import Proofs.ArtinGalois.ArtinGaloisNs2288ArtinGaloisLe
public import Proofs.ArtinGalois.CoreArithmeticNs202ExpLe646

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs2288
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem card_le_lem_346 {G ι : Type} [Fintype G] [Fintype ι] (convexMeasureDef_462 : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → convexMeasureDef_462 i = convexMeasureDef_462 j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have matrix_linear_le_lem_796 : ∀ g : G, (((Finset.univ.filter fun i => convexMeasureDef_462 i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have mvpoly_poly_coeff_eq_lem_106 : ∀ i ∈ Finset.univ.filter (fun i => convexMeasureDef_462 i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => convexMeasureDef_462 i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra coeff_ne_zero_of_val_lem
      have hi' : convexMeasureDef_462 i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : convexMeasureDef_462 j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j coeff_ne_zero_of_val_lem (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => mvpoly_poly_coeff_eq_lem_106 i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => convexMeasureDef_462 i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => convexMeasureDef_462 i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (convexMeasureDef_462 i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => convexMeasureDef_462 i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => matrix_linear_le_lem_796 g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem artin_galois_prop_of_log_lem_2 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q : ℕ) [NeZero q] (D : ArtinGaloisNs2992 F)
    {h_step_hyp_10282 K₀ c : ℕ} {B x h η β ε δ a' galoisPrimeDef_2 A CoreArithmeticNs966 CoreArithmeticNs2082 M : ℝ} (hx : 1 < x) (hg : g.β = h) (h_mem_hyp_2110 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (h_compact_hyp_6 : 0 ≤ CoreArithmeticNs966) (val_fld_4704 : 0 ≤ CoreArithmeticNs2082)
    (h_step_hyp_19374 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisStruct6 w c B x sc h')
    (h_le_hyp_3750 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, ConvexMeasureNs1910 sc.n (a τ)) → (∀ τ, g.CoreArithmeticNs2604 (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.PolynomialRingsNs1196 sc q a))
    (h_step_hyp_4562 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, GaloisStruct6 w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.MatrixLinearNs650 n) ⊕ Fin (D.MatrixLinearNs2072 n), w.PolynomialRingsNs1196 sc ((fun _ => q) ν)
          fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ')) h' η,
        ArtinGaloisNs408 w J (x ^ a')
          (h' * (∑ ν : Fin (D.MatrixLinearNs650 n) ⊕ Fin (D.MatrixLinearNs2072 n), ∑ τ' : L ≃ₐ[ℚ] L,
              AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ')) η n 0 h_step_hyp_10282) * Real.log q +
            D.MatrixLinearNs650 n * h' * n ^ 2 * (CoreArithmeticNs966 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (h_eq_hyp_7138 : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (core_arithmetic_eq_lem_17920 : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ galoisPrimeDef_2 → (Fintype.card β' : ℝ) ≤ x ^ galoisPrimeDef_2 →
      (∀ b, ((Finset.univ.filter fun n => core_arithmetic_eq_lem_17920 n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → core_arithmetic_eq_lem_17920 n = core_arithmetic_eq_lem_17920 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.PolynomialRingsNs1196 sc ((fun _ => q) n) fun τ' =>
          AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n) (ψ n τ'))) h η,
        ArtinGaloisNs408 w J (x ^ galoisPrimeDef_2) D' (x ^ (-A)) →
        ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) +
            ∑ b, (sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) *
                mass_2 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b)) +
            CoreArithmeticNs2082 * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.MatrixLinearNs650 n ∧ 2 * D.MatrixLinearNs650 n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.MatrixLinearNs650 n)
    (hBc : ∀ n : ℕ, (D.MatrixLinearNs2072 n : ℝ) ≤ CoreArithmeticNs966 * D.MatrixLinearNs650 n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (h_step_hyp_46810 : (h_step_hyp_10282 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (h_step_hyp_480 : M ≤ x)
    (val_fld_1900 : M ≤ Fintype.card F)
    (h_card_hyp_132 : M * (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ galoisPrimeDef_2)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T) (h_log_le_hyp_260 : w.artinGaloisDef_1328 ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (h_sum_hyp_8 : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (h_step_hyp_3934 : ∀ n : ℕ, x ^ ε ≤ n → (1 + CoreArithmeticNs966) * (CoreArithmeticNs2082 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (h_step_hyp_54268 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * CoreArithmeticNs966 * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (h_log_le_hyp_656 : Real.log x ^ 2 ≤ x ^ ε)
    (h_log_hyp_326 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * CoreArithmeticNs966) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → convexMeasureDef_462 i = convexMeasureDef_462 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log x)
          (supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start) ≤
        sumIntegralDef_10 (Real.log x)
            (supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start) *
          mass_2 (Real.log x)
            (supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((CoreArithmeticNs966 + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + sumIntegralDef_10 (Real.log x)
          (supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start)) := by
  intro ι _ convexMeasureDef_462 num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have h_step_hyp_15620 : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := h_step_hyp_7150.val_fld_6058
  have val_fld_2938 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le val_fld_2938 (by linarith [div_pos h_step_hyp_15620 hβ])) hM
  have prop_fld_1538 : 0 ≤ M := by linarith
  have val_fld_1424 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have val_fld_2760 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ val_fld_1424
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have h_step_hyp_61424 : 0 ≤ x ^ a' := by linarith
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by positivity) prop_fld_2202
  have h_card_le_hyp_66 : (Fintype.card ι : ℝ) ≤ M :=
    (card_le_lem_346 convexMeasureDef_462 start hη hβ h_step_hyp_15620.le hstart hdisj).trans hM
  have h_step_hyp_39624 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast h_card_le_hyp_66.trans val_fld_1900
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h_step_hyp_39624
  have h_le_hyp_5756 : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have h_step_hyp_37590 : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have h_step_hyp_44592 : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans h_step_hyp_37590
  have hs : ∀ k, start k + h_step_hyp_10282 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + h_step_hyp_10282 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + h_step_hyp_10282 + 1) * η = (start k : ℝ) * η + ((h_step_hyp_10282 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, h_step_hyp_46810]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + h_step_hyp_10282 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + h_step_hyp_10282 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have h_ne_zero_hyp_738 : ∀ k, D.Q (num k) * D.MatrixLinearNs650 (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have h_finrank_hyp_16 : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right h_card_le_hyp_66 hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.MatrixLinearNs650 (num k) : ℝ) +
        (D.MatrixLinearNs2072 (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.MatrixLinearNs2072 (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * CoreArithmeticNs966 ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.MatrixLinearNs650 (num k) ≤ Fintype.card F := by exact_mod_cast h_ne_zero_hyp_738 k
    have hK1 : (1 : ℝ) ≤ D.MatrixLinearNs650 (num k) := by exact_mod_cast (hKc (num k)).1
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 h_ne_zero_hyp_604)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 h_compact_hyp_6)
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 h_ne_zero_hyp_604)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_card_hyp_128 : (Fintype.card (ArtinGaloisStruct242 D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966)) := by
    rw [card_sum_eq_lem_54]; push_cast
    exact h_finrank_hyp_16 _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have h_step_hyp_24332 : (Fintype.card (AbsStruct66 D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * CoreArithmeticNs966) := by
    rw [card_sum_eq_lem_20]; push_cast
    have := h_finrank_hyp_16 _ _ (mul_nonneg (sq_nonneg _) h_compact_hyp_6) fun k => (hper k).2.1
    linarith
  have h_step_hyp_35856 : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact h_finrank_hyp_16 _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) :=
    mul_nonneg (mul_nonneg prop_fld_1538 (sq_nonneg _)) (by linarith)
  have h_eq_hyp_6070 : M * (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + CoreArithmeticNs966) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg h_step_hyp_15620.le h_step_hyp_61424])
  have h_card_le_hyp_178 : (Fintype.card (ArtinGaloisStruct242 D num) : ℝ) ≤ x ^ galoisPrimeDef_2 := by linarith
  have h_le_hyp_14536 : (Fintype.card (AbsStruct66 D num) : ℝ) ≤ x ^ galoisPrimeDef_2 := by
    have core_arithmetic_eq_lem_2660 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have artin_galois_ne_zero_lem_828 := mul_nonneg (mul_nonneg prop_fld_1538 (sq_nonneg (Fintype.card F : ℝ))) h_compact_hyp_6
    linarith
  have hN : (Fintype.card (ArtinGaloisStruct242 D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right h_step_hyp_35856 h_step_hyp_61424
    have core_arithmetic_eq_lem_18972 := mul_nonneg (mul_nonneg (mul_nonneg prop_fld_1538 (sq_nonneg (Fintype.card F : ℝ))) h_step_hyp_61424) h_compact_hyp_6
    linarith
  have h_step_hyp_24042 : ∀ k, h ≤ IsExpNeZeroPred4 h η g.K (start k) h_step_hyp_10282 ∧
      IsExpNeZeroPred4 h η g.K (start k) h_step_hyp_10282 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - h_step_hyp_10282 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - h_step_hyp_10282 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg h_step_hyp_10282 : (0 : ℝ) ≤ h_step_hyp_10282)]
    unfold IsExpNeZeroPred4
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - h_step_hyp_10282 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (h_step_hyp_19374 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have h_step_hyp_10934 : ∀ (n : ArtinGaloisStruct242 D num) (τ' : L ≃ₐ[ℚ] L),
      ConvexMeasureNs1910 sc.n (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η) ∧
      g.CoreArithmeticNs2604 (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η) ∧
      ∀ j μ, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ') i ≤ num n.1 := by
      intro i
      unfold IsArtinGaloisLePred98
      split_ifs
      · exact artin_galois_le_lem_1486 L D h_step_hyp_7150 num convexMeasureDef_462 n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold IsArtinGaloisLePred98 at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, norm_le_lem_26⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := artin_galois_le_lem_2848 g _ hbound hsupp
    rw [hg, h_mem_hyp_2110] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => polynomial_rings_le_lem_1128 m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (h_step_hyp_44592 n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : ArtinGaloisStruct242 D num, w.PolynomialRingsNs1196 sc ((fun _ => q) n) fun τ' =>
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η) :=
    ⟨fun n => Classical.choice (h_le_hyp_3750
      (fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 g.K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η)
      (fun τ' => (h_step_hyp_10934 n τ').1) (fun τ' => (h_step_hyp_10934 n τ').2.1) (fun τ' => (h_step_hyp_10934 n τ').2.2))⟩
  have h_eq_hyp_8388 := artin_galois_prop_lem_2494 L D (⇑e) num start convexMeasureDef_462 hh hη h_step_hyp_7150.g_supp h_step_hyp_7150.prop_fld_130 hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => IsExpNeZeroPred4 h η g.K (start k) h_step_hyp_10282 *
        (∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ'))
            η (num k) 0 h_step_hyp_10282) * Real.log q +
      D.MatrixLinearNs650 (num k) * IsExpNeZeroPred4 h η g.K (start k) h_step_hyp_10282 * (num k : ℝ) ^ 2 *
        (CoreArithmeticNs966 * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => h_step_hyp_4562 (num k) (hnum k).1 (hnum k).2 _ (h_step_hyp_19374 _ (h_step_hyp_24042 k).1 (h_step_hyp_24042 k).2) (convexMeasureDef_462 k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN prop_fld_2202 hΛ J
  have h_step_hyp_35234 : 2 * w.artinGaloisDef_1328 * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ galoisPrimeDef_2 := by
    have e1 : 2 * w.artinGaloisDef_1328 * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_61424)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_35856 h_step_hyp_61424)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_step_hyp_15620.le)
    have matrix_linear_eq_lem_9940 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h_step_hyp_15620.le prop_fld_1538)
      (sq_nonneg (Fintype.card F : ℝ))) h_step_hyp_61424) h_compact_hyp_6
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have matrix_linear_eq_lem_8308 := mul_nonneg (mul_nonneg prop_fld_1538 (sq_nonneg (Fintype.card F : ℝ))) h_compact_hyp_6
    linarith
  have h_le_hyp_10118 : 4 * w.artinGaloisDef_1328 * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one val_fld_2864)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans h_sum_hyp_8
  have h_eq_hyp_8562 := artin_galois_prop_lem_2490 L h_eq_hyp_8388 h_step_hyp_35234 le_rfl h_le_hyp_10118
  have h_mem_hyp_3676 : ∀ (n : ArtinGaloisStruct242 D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j = 0 := by
    intro n τ j hj
    apply artin_galois_eq_zero_lem_752 L D h_step_hyp_7150 num convexMeasureDef_462
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ h_step_hyp_10282 := hlt
    have h2 : ((j : ℝ) + 1) ≤ h_step_hyp_10282 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [h_step_hyp_7150.contNormDef]
  have h_step_hyp_12836 := h_eq_hyp_7138 (ArtinGaloisStruct242 D num) (AbsStruct66 D num) (absAbsDef_2 D (⇑e) num) h_card_le_hyp_178 h_le_hyp_14536
    (fun b => le_trans (Nat.cast_le.2 (card_le_lem_1034 D (⇑e) num b)) (h_card_le_hyp_66.trans h_step_hyp_480))
    (fun n => start n.1) (fun n => num n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282)
    (fun n τ j => artin_galois_le_lem_1486 L D h_step_hyp_7150 num convexMeasureDef_462 n τ j) (fun n => h_step_hyp_44592 n.1) h_mem_hyp_3676
    (fun n => hstart n.1)
    (fun n n' coeff_ne_zero_of_val_lem hb τ h1 h2 => by
      obtain ⟨hk, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := artin_galois_ne_lem_120 L D (⇑e) num convexMeasureDef_462 h_step_hyp_10282 n n' coeff_ne_zero_of_val_lem hb τ h1 h2
      exact hdisj n.1 n'.1 hk (val_fld_1682.trans polynomial_rings_mem_of_mvpoly_poly_lem_170.symm))
    _ J h_eq_hyp_8562
  have h_norm_lt_hyp_26 := artin_galois_prop_of_log_inj_lem L D (⇑e) e.injective convexMeasureDef_462 num start (K := g.K) (h := h) (lq := Real.log q)
    (CoreArithmeticNs2082 := CoreArithmeticNs966) (CC := CoreArithmeticNs2082) (CoreArithmeticNs2008 := CoreArithmeticNs966) (δ := δ / 2) (artinGaloisDef_1328 := w.artinGaloisDef_1328 * sc.T ^ 3)
    h_step_hyp_7150 hx hK hs hh h_compact_hyp_6 val_fld_4704 h_compact_hyp_6 (by linarith) h_le_hyp_5756 h_ne_zero_hyp_738 (fun k => hBc (num k)) h_step_hyp_12836
  have hE : 0 ≤ sumIntegralDef_10 (Real.log x) (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) := by
    unfold sumIntegralDef_10
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg h_step_hyp_15620.le fun u _ =>
      mul_nonneg (artin_galois_le_lem_1024 L D h_step_hyp_10282 η convexMeasureDef_462 num start τ u) (Real.exp_pos _).le
  have h_abs_hyp_36 : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (CoreArithmeticNs966 * Real.log (num k) + δ / 2 * Real.log x +
          (1 + CoreArithmeticNs966) * (CoreArithmeticNs2082 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * CoreArithmeticNs966 * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((CoreArithmeticNs966 + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := h_step_hyp_3934 (num k) (hnum k).1
    have h2 := h_step_hyp_54268 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg core_arithmetic_le_lem_1142 hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h_abs_hyp_36 k
  have h_eq_hyp_10 := mul_le_mul_of_nonneg_right h_log_le_hyp_656 hE
  have hlast : (w.artinGaloisDef_1328 * sc.T ^ 3 / (h * x) + Fintype.card (AbsStruct66 D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have val_fld_2760 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ val_fld_1424
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have val_fld_5644 : 0 ≤ sc.T ^ 3 := pow_nonneg val_fld_2864 3
    have a1 : w.artinGaloisDef_1328 * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_log_le_hyp_260 val_fld_5644) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg h_step_hyp_15620.le val_fld_5644) hhx.le
    have mvpoly_poly_eq_lem_1986 : w.artinGaloisDef_1328 * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 val_fld_2760)
    have polynomial_rings_eq_lem_4406 : (Fintype.card (AbsStruct66 D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * CoreArithmeticNs966) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right h_step_hyp_24332 hsx.le]
    rw [add_div]
    linarith
  have h_le_hyp_2172 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have h_mem_hyp_3164 : supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start =
      artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start := rfl
  rw [h_le_hyp_2172, h_mem_hyp_3164]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs202
