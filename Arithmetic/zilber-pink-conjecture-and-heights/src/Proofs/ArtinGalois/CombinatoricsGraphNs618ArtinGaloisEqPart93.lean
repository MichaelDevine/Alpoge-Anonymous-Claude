module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart54
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart62
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe48
public import Proofs.ConvexMeasure.CoreArithmeticNs488ProdConvexMeasure624

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2188
open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_7316 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (artinGaloisDef_1122 p j α : ArtinGaloisStruct538 κ Ps n) = artinGaloisDef_1122 p j' α') : α = α' := by
  unfold artinGaloisDef_1122 at h
  split_ifs at h <;> simp_all

theorem artin_galois_eq_lem_6340 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (artinGaloisDef_1122 p j α : ArtinGaloisStruct538 κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem artin_galois_ne_lem_54 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (artinGaloisDef_1122 p j α : ArtinGaloisStruct538 κ Ps n) ≠ artinGaloisDef_1122 p (j + 1) α := by
  intro h
  rw [artin_galois_eq_lem_6340 p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [artinGaloisDef_1122] at h
  · rw [artin_galois_eq_lem_6340 p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem card_le_lem_1222 {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem artin_galois_le_lem_2968 (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem exp_le_lem_208 (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (h_norm_lt_hyp_22 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem artin_galois_le_lem_950 (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem exp_le_lem_98 (g : CoreArithmeticNs2422) {i i' : ℕ} (h : i ≤ i') : expDef_36 g i ≤ expDef_36 g i' := by
  unfold expDef_36
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.val_fld_6058.le)) g.val_fld_5168.le

theorem artin_galois_le_lem_2158 (g : CoreArithmeticNs2422) (i : ℕ) : g.β ≤ expDef_36 g i := by
  have := exp_le_lem_98 g (Nat.zero_le i)
  simpa [expDef_36] using this

theorem galois_exp_exists_lem (g : CoreArithmeticNs2422) (i : ℕ) : Real.exp (-g.η) * expDef_36 g (i + 1) = expDef_36 g i := by
  unfold expDef_36
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2188

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_1242 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274))
               (w.primeDef_126 p ((U.ctx p hp).U.artinGaloisDef_1594 _ ((U.ctx p hp).artin_galois_prop_lem_2710 fun α => (U.prop_fld_76 p hp).2 _)
                 fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α))) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274))
          (w.primeDef_126 p ((U.ctx p hp).U.artinGaloisDef_1594 _ ((U.ctx p hp).artin_galois_prop_lem_2710 fun α => (U.prop_fld_76 p hp).2 _)
            fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨coreArithmeticDef_2748, h_step_hyp_61688, hA⟩ := artin_galois_le_lem_3522 hH
  obtain ⟨artinGaloisDef_92, h_eq_hyp_5226, hB⟩ := artin_galois_le_lem_2580 hH
  refine ⟨max coreArithmeticDef_2748 artinGaloisDef_92, le_trans (by norm_num) (le_trans h_step_hyp_61688 (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := artin_galois_le_lem_2542 (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := artin_galois_le_lem_2582 (L := L) c₂ cF
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := artin_galois_le_lem_2462 (L := L) c₂ cF
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := ArtinGaloisNs2680.artin_galois_le_lem_1184 hH c₂ cF
  refine ⟨max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.prop_fld_1292
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have norm_le_lem_26 : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : matrix_linear_eq_lem_12938 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_eq_hyp_1426 : combinatoricsGraphDef_634 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have core_arithmetic_mem_lem_832 := h4 c h_eq_hyp_1426 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  have h_eq_hyp_3968 := U.prop_fld_76 p hp
  have h_step_hyp_3272 : (U.ctx p hp).iA = iA := U.prop_fld_1434 p hp
  have h_step_hyp_19804 := h3 c hc3 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.core_arithmetic_le_lem_838
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_7728 : Real.exp (g.K * g.η) ≤ sc.T := hyp.exp_eventually_lem_18.1.2.2.1
  have hf := ArtinGaloisNs230.prime_le_lem_48 p
  have h_lt_hyp_200 : (0 : ℝ) < artinGaloisDef_310 p := by exact_mod_cast p.1.P.2.pos
  have h_step_hyp_9322 : (1 : ℝ) ≤ artinGaloisDef_1616 p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : MatrixLinearNs1134 (fun o γ => U.lv.prop_fld_274 γ o) := (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_prop_lem_866 U.lv.val_fld_5478).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_step_hyp_59220 : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).SchemesCurvesNs40 (absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [ArtinGaloisNs2188.artin_galois_eq_lem_6340 _ hk]
    exact h1 c hc1 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α _
  have h_le_hyp_9836 : ∀ i, i ≤ g.K → expDef_36 g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold expDef_36
    refine mul_le_mul_of_nonneg_left ?_ g.val_fld_5168.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.val_fld_6058.le)
      _ ≤ sc.T := h_le_hyp_7728
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_norm_lt_hyp_22 : ∀ α : κ, (16 : ℝ) ≤ artinGaloisDef_310 p := by
    intro α
    have h := (hyp.IsDisjointAbsPrimeEventuallyPred p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((artinGaloisDef_970 α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.val_fld_6058.le)
    linarith
  let F : (κ → ArtinGaloisStruct538 κ Ps sc.n) → ℝ := fun pos =>
    tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274))
      (w.primeDef_126 p ((U.ctx p hp).U.artinGaloisDef_1594 (fun α => absDef_88 (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 (pos α)) fun α => U.lv.prop_fld_274 (pos α)))
  have h_step_hyp_24042 : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => artinGaloisDef_1122 ⟨p, hp⟩ j α) ≤
        F (fun α => artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply ArtinGaloisNs2188.card_le_lem_1222
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := ArtinGaloisNs2188.artin_galois_ne_lem_54 (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α
        else (artinGaloisDef_1122 ⟨p, hp⟩ j α : ArtinGaloisStruct538 κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact ArtinGaloisNs2188.artin_galois_eq_lem_7316 _ h
    have hy : (artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α₀ : ArtinGaloisStruct538 κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α else (artinGaloisDef_1122 ⟨p, hp⟩ j α : ArtinGaloisStruct538 κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact ArtinGaloisNs2188.artin_galois_eq_lem_7316 _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α
        else (artinGaloisDef_1122 ⟨p, hp⟩ j α : ArtinGaloisStruct538 κ Ps sc.n)) α₀ = artinGaloisDef_1122 ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have h_lt_hyp_2038 : ∀ α, (U.ctx p hp).SchemesCurvesNs40 (absDef_88 (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α else (artinGaloisDef_1122 ⟨p, hp⟩ j α : ArtinGaloisStruct538 κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact h_step_hyp_59220 (j + 1) (by omega) (by omega) α
      · exact h_step_hyp_59220 j hj0 (by omega) α
    have hΓ : (absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c norm_le_lem_26 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have h_step_hyp_22042 : ∀ m μ, (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) ((U.ctx p hp).iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 →
        expDef_36 g (iA α₀ + 1) ≤ μ ∧ μ ≤ expDef_36 g (iA α₀) * artinGaloisDef_1616 p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (log_exp_ne_zero_lem_4 (coreArithmeticDef_1476 g sc.T) ((U.ctx p hp).iA α₀) h_step_hyp_9322).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [h_step_hyp_3272] at hP
      exact ⟨hP.1.le, hP.2⟩
    have h_le_hyp_15048 : 0 ≤ expDef_36 g (iA α₀) := le_trans g.val_fld_5168.le (ArtinGaloisNs2188.artin_galois_le_lem_2158 g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ (U.ctx p hp)
        (ArtinGaloisStruct538 κ Ps sc.n) (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) _ U.lv.Λ le_rfl
        h_eq_hyp_3968 core_arithmetic_mem_lem_832.1 U.lv.prop_fld_274 hunif core_arithmetic_mem_lem_832.2
        (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α₀) (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 1) α₀) (expDef_36 g (iA α₀)) (expDef_36 g (artinGaloisDef_970 α₀))
        hxy hσ (ArtinGaloisNs2188.artin_galois_le_lem_2158 g _) (ArtinGaloisNs2188.exp_le_lem_98 g (hyp.tiles α₀).1)
        (h_le_hyp_9836 _ (hyp.tiles α₀).2)
        (h_step_hyp_59220 _ hj0 (by omega) α₀) (h_step_hyp_59220 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_lt_hyp_2038 α₀ hpos hy _ _ h_step_hyp_22042 (h_step_hyp_19804 α₀).2.1
        (ArtinGaloisNs2188.exp_le_lem_98 g (Nat.le_succ _))
        (by
          have := ArtinGaloisNs2188.exp_le_lem_208 g.β g.η (iA α₀) (artinGaloisDef_970 α₀) (artinGaloisDef_310 p) (artinGaloisDef_1386 p) g.val_fld_5168 hf h_lt_hyp_200
            ((hyp.IsDisjointAbsPrimeEventuallyPred p hp).2.2.2 α₀)
          unfold expDef_36 artinGaloisDef_1616
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (h_step_hyp_19804 α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have h_step_hyp_23492 : 4 ≤ artinGaloisDef_310 p := by
        have := h_norm_lt_hyp_22 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ artinGaloisDef_310 p)
      have h_le_hyp_14560 := artin_galois_le_lem_2700 g (iA α₀) (artinGaloisDef_310 p) h_step_hyp_23492
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ (U.ctx p hp)
        (ArtinGaloisStruct538 κ Ps sc.n) (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) _ U.lv.Λ le_rfl
        h_eq_hyp_3968 core_arithmetic_mem_lem_832.1 U.lv.prop_fld_274 hunif core_arithmetic_mem_lem_832.2
        (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 1 + r) α₀) (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (expDef_36 g (logDef_60 g (iA α₀) (artinGaloisDef_310 p))) (expDef_36 g (iA α₀))
        hxy hσ (ArtinGaloisNs2188.artin_galois_le_lem_2158 g _) (ArtinGaloisNs2188.exp_le_lem_98 g (Nat.sub_le _ _))
        (h_le_hyp_9836 _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (h_step_hyp_59220 _ hj0 (by omega) α₀) (h_step_hyp_59220 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_lt_hyp_2038 α₀ hpos hy _ _ h_step_hyp_22042 hO
        (le_of_eq (ArtinGaloisNs2188.galois_exp_exists_lem g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg h_le_hyp_15048 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.val_fld_6058, (coreArithmeticDef_1476 g sc.T).val_fld_6058])))
        (by
          have := ArtinGaloisNs2188.artin_galois_le_lem_950 (expDef_36 g (iA α₀)) (expDef_36 g (logDef_60 g (iA α₀) (artinGaloisDef_310 p))) (artinGaloisDef_310 p) (artinGaloisDef_1386 p)
            h_le_hyp_15048 hf h_lt_hyp_200 h_le_hyp_14560.1
          unfold artinGaloisDef_1616
          rw [mul_comm (expDef_36 g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := ArtinGaloisNs2188.artin_galois_le_lem_2968 (fun j => F (fun α => artinGaloisDef_1122 ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ h_step_hyp_24042
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
