module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Mono
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1478
open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2424 {g : CoreArithmeticNs2422} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h5 i
  refine ⟨e1, e2, matrix_linear_eq_lem_9940, fun coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨l1, sqrtNormIntegralDef⟩ := matrix_linear_eq_lem_662 coeff_ne_zero_of_val_lem
  have hlt : expDef_36 g i < expDef_36 g (i + 1) := by
    unfold expDef_36
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (sqrtNormIntegralDef.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem artin_galois_prop_lem_1400 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    artinGaloisDef_1122 (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [artinGaloisDef_1122]

theorem artin_galois_prop_lem_1404 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : artinGaloisDef_1122 (n := n) p j α = artinGaloisDef_1122 p j' α') :
    j = j' ∧ α = α' := by
  unfold artinGaloisDef_1122 at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1478

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_778 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)
          ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p (fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)
          ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p (fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_36 g (iA α) / (artinGaloisDef_310 p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨h_step_hyp_63272, -, h_step_hyp_8128⟩ := ideal_prime_eq_zero_lem hH
  refine ⟨max 10 h_step_hyp_63272, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h_le_hyp_2502 : h_step_hyp_63272 ≤ c₂ := (le_max_right _ _).trans hc₂
  have h_le_hyp_10190 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := artin_galois_le_lem_2542 (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := artin_galois_le_lem_2582 (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := artin_galois_le_lem_2462 (L := L) c₂ cF
  obtain ⟨h_step_hyp_20200, h₅⟩ := artin_galois_le_lem_2208 (L := L) c₂ cF h_le_hyp_10190
  obtain ⟨c₆, h₆⟩ := artin_galois_le_lem_90 (L := L) c₂ cF h_le_hyp_10190
  refine ⟨max (max c₁ c₃) (max c₄ (max h_step_hyp_20200 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.prop_fld_1292
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_hyp_29520 : h_step_hyp_20200 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have h_ne_zero_hyp_1800 : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c h_step_hyp_29520 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  have h_step_hyp_16176 := h₆ c h_ne_zero_hyp_1800 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  have h_eq_hyp_3968 := U.prop_fld_76 p hp
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).prop_fld_1224
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_5216 : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).exp_eventually_lem_18.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h3
  have h_lt_hyp_2036 : 0 < g.β := lt_of_lt_of_le (by positivity) h_le_hyp_5216
  have h_lt_hyp_260 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr h_lt_hyp_1728) (U.ctx p hp).eta
  let polynomial_rings_eq_lem_3520 : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → ArtinGaloisStruct538 κ Ps sc.n) → ℝ := fun pos =>
    (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) (artinGaloisDef_612 w p U.lv.prop_fld_274 pos st)
  let sumDef_256 : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_36 g (iA α) / (artinGaloisDef_310 p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have core_arithmetic_exists_lem_630 : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → ArtinGaloisStruct538 κ Ps sc.n), Function.Injective pos →
      pos α₀ = artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀ → artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀)) + sumDef_256 α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have h_step_hyp_23492 : 4 ≤ artinGaloisDef_310 p := by
      have h_norm_lt_hyp_22 := (hyp.IsDisjointAbsPrimeEventuallyPred p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((artinGaloisDef_970 α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) h_lt_hyp_260.le)
      have h4 : (4 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by simp only [artinGaloisDef_310]; linarith
      exact_mod_cast h4
    have h_mem_hyp_912 := (h₄ c hc₄ w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have h_le_hyp_11608 : 0 ≤ 5 * expDef_36 g (iA α₀) / (artinGaloisDef_310 p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_lt_hyp_2036.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, h_eq_hyp_9650, hhi⟩ : ∃ hi : ℝ, IsArtinGaloisEqPred1026 (g := coreArithmeticDef_1476 g sc.T) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)
        (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀) (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * expDef_36 g (iA α₀) / (artinGaloisDef_310 p : ℝ) := by
      rcases Nat.eq_zero_or_pos (logDef_60 g (iA α₀) (artinGaloisDef_310 p)) with h0 | h0
      · refine ⟨0, ArtinGaloisNs1478.artin_galois_prop_lem_2424 h_mem_hyp_912 h_lt_hyp_2036 h_lt_hyp_260 ?_ 0, h_le_hyp_11608⟩
        rw [h0]
        simp [expDef_36]
      · exact ⟨_, h_mem_hyp_912, (artin_galois_le_lem_2700 g (iA α₀) (artinGaloisDef_310 p) h_step_hyp_23492).2 h0⟩
    have h_step_hyp_59220 : (U.ctx p hp).SchemesCurvesNs40 (absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀)) := by
      rw [ArtinGaloisNs1478.artin_galois_prop_lem_1400]
      exact h₁ c hc₁ w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have diff_on_diff_exists_lem_8 := (h_eq_hyp_3968.2 (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀)).2.2
    have hxy : artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀ ≠ artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀ := fun h =>
      absurd (ArtinGaloisNs1478.artin_galois_prop_lem_1404 (n := sc.n) polynomial_rings_eq_lem_3520 (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (coreArithmeticDef_1476 g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg h_lt_hyp_2036.le h_lt_hyp_1728.le)
    have hd := h_step_hyp_8128 c₂ h_le_hyp_2502 cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ (U.ctx p hp) (ArtinGaloisStruct538 κ Ps sc.n)
      (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl h_eq_hyp_3968
      hcard U.lv.prop_fld_274 (MatrixLinearNs1134.computable_eq_lem_10 (E := fun o γ => U.lv.prop_fld_274 γ o) (E' := fun o α => V α o) U.lv.val_fld_5478) h_step_hyp_16176
      (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α₀) (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α₀) g.β hi (5 * expDef_36 g (iA α₀) / (artinGaloisDef_310 p : ℝ)) hxy hσ h_le_hyp_5216
      h_eq_hyp_9650 le_rfl hhi h_le_hyp_11608 h_step_hyp_59220 hsucc diff_on_diff_exists_lem_8 pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have h_step_hyp_13420 : (coreArithmeticDef_1476 g sc.T).β = g.β := rfl
    rw [h_step_hyp_13420, hz] at hd
    simp only [F, sumDef_256]
    linarith
  let h_step_hyp_23342 : ℕ → Finset κ → κ → ArtinGaloisStruct538 κ Ps sc.n := fun j M α =>
    if α ∈ M then artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) α else artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j α
  have h_inj_lt_hyp : ∀ j M, j < sc.n → Function.Injective (h_step_hyp_23342 j M) := by
    intro j M hj α α' h
    simp only [h_step_hyp_23342] at h
    split_ifs at h <;> exact (ArtinGaloisNs1478.artin_galois_prop_lem_1404 (n := sc.n) polynomial_rings_eq_lem_3520 (by omega) (by omega) h).2
  have h_step_hyp_33556 : ∀ j < sc.n, ∀ M : Finset κ, F (h_step_hyp_23342 j ∅) ≤ F (h_step_hyp_23342 j M) + ∑ α ∈ M, sumDef_256 α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have h_det_eq_hyp_6 : Function.update (h_step_hyp_23342 j M) a (artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) a) = h_step_hyp_23342 j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [h_step_hyp_23342]
      · simp [h_step_hyp_23342, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : h_step_hyp_23342 j M a = artinGaloisDef_1122 polynomial_rings_eq_lem_3520 j a := by simp [h_step_hyp_23342, ha]
    have hy : artinGaloisDef_1122 polynomial_rings_eq_lem_3520 (j + 1) a ∉ Set.range (h_step_hyp_23342 j M) := by
      rintro ⟨α, hα⟩
      simp only [h_step_hyp_23342] at hα
      split_ifs at hα with h_dvd_hyp_226
      · obtain ⟨-, rfl⟩ := ArtinGaloisNs1478.artin_galois_prop_lem_1404 (n := sc.n) polynomial_rings_eq_lem_3520 (by omega) (by omega) hα
        exact ha h_dvd_hyp_226
      · exact absurd (ArtinGaloisNs1478.artin_galois_prop_lem_1404 (n := sc.n) polynomial_rings_eq_lem_3520 (by omega) (by omega) hα).1 (by omega)
    have h1 := core_arithmetic_exists_lem_630 j hj a (h_step_hyp_23342 j M) (h_inj_lt_hyp j M hj) hpa hy
    rw [h_det_eq_hyp_6] at h1
    rw [Finset.sum_insert ha]
    linarith
  have h_le_hyp_10112 : ∀ j ≤ sc.n, F (h_step_hyp_23342 0 ∅) ≤ F (h_step_hyp_23342 j ∅) + (j : ℝ) * ∑ α, sumDef_256 α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h_step_hyp_33556 j (by omega) Finset.univ
      have h3 : h_step_hyp_23342 j Finset.univ = h_step_hyp_23342 (j + 1) ∅ := by
        funext α
        simp [h_step_hyp_23342]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, sumDef_256 α = (j : ℝ) * ∑ α, sumDef_256 α + ∑ α, sumDef_256 α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := h_le_hyp_10112 sc.n le_rfl
  have h0 : h_step_hyp_23342 0 ∅ = fun α => artinGaloisDef_1122 polynomial_rings_eq_lem_3520 0 α := by
    funext α
    simp [h_step_hyp_23342]
  have hn : h_step_hyp_23342 sc.n ∅ = fun α => artinGaloisDef_1122 polynomial_rings_eq_lem_3520 sc.n α := by
    funext α
    simp [h_step_hyp_23342]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
