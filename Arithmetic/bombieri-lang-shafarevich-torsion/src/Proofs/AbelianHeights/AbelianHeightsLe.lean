module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module SharpForm CoreArithmeticNs3828

private def IsAbelianHeightsLePred60 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma abelian_heights_le_lem_644 (F : ℕ → ℕ) (M : ℕ) : M ≤ IsAbelianHeightsLePred60 F M := le_max_left _ _

private lemma abelian_heights_le_lem_402 (F : ℕ → ℕ) (M : ℕ) : F M ≤ IsAbelianHeightsLePred60 F M := le_max_right _ _

private def abelianHeightsDef_360 (h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 : ℕ → ℕ) (h_step_hyp_54190 h_step_hyp_60998 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := IsAbelianHeightsLePred60 F₁ (IsAbelianHeightsLePred60 h_mvpoly_poly_hyp_96 N)
  let M₃ := IsAbelianHeightsLePred60 F₃ (IsAbelianHeightsLePred60 F₂ M₁)
  let M₄ := IsAbelianHeightsLePred60 F₄ M₃
  let M₅ := max M₄ (h_step_hyp_54190 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_step_hyp_54190 M₄ (c₀ M₃) + h_step_hyp_10224 M₅ + (2 * h_step_hyp_9224 M₅ * (a + a' + 1) + 1) +
    h_step_hyp_60998 M₅ (c₀ M₃) * (a + a' + 1)

private lemma computable_eq_lem_1232 {h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 : ℕ → ℕ}
    {h_step_hyp_54190 h_step_hyp_60998 : ℕ → ℕ → ℕ} (h_computable_hyp_32 : Computable h_mvpoly_poly_hyp_96) (h_computable_hyp_30 : Computable F₁) (h_computable_hyp_74 : Computable F₂)
    (h_computable_hyp_58 : Computable F₃) (h_computable_hyp_24 : Computable c₀) (h_computable_hyp_16 : Computable F₄) (h_computable_hyp_46 : Computable h_step_hyp_10224)
    (h_computable_hyp_84 : Computable h_step_hyp_9224) (h_computable_hyp_10 : Computable₂ h_step_hyp_54190) (h_computable_hyp_44 : Computable₂ h_step_hyp_60998) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 x.1 x.2.2.1 x.2.2.2) := by
  have mvpoly_poly_deriv_exists_lem_52 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have matrix_det_eq_zero_lem_2 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have h_step_hyp_16710 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => IsAbelianHeightsLePred60 F (f x) := fun hF hf => h_step_hyp_16710 hf (hF.comp hf)
  have computable_eq_lem_58 : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_eq_lem_58 1)
  have hM₁ := cS h_computable_hyp_30 (cS h_computable_hyp_32 hN)
  have h_eq_hyp_1848 := cS h_computable_hyp_58 (cS h_computable_hyp_74 hM₁)
  have hc := h_computable_hyp_24.comp h_eq_hyp_1848
  have h_eq_hyp_1144 := cS h_computable_hyp_16 h_eq_hyp_1848
  have h₅ := h_computable_hyp_10.comp h_eq_hyp_1144 hc
  have h_eq_hyp_7506 := h_step_hyp_16710 h_eq_hyp_1144 h₅
  exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (h_computable_hyp_74.comp hM₁)) h₅) (h_computable_hyp_46.comp h_eq_hyp_7506))
    (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (h_computable_hyp_84.comp h_eq_hyp_7506)) hA) (computable_eq_lem_58 1))) (matrix_det_eq_zero_lem_2 (h_computable_hyp_44.comp h_eq_hyp_7506 hc) hA)

private lemma linear_recurrence_prop_lem_166 {𝒞 : Cone} {N M : ℕ} (h : 𝒞.AbelianHeightsNs38 N) (hNM : N ≤ M) :
    𝒞.AbelianHeightsNs38 M := by
  obtain ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have IsConvexMeasureExistsPred82 : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans IsConvexMeasureExistsPred82⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans IsConvexMeasureExistsPred82⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans IsConvexMeasureExistsPred82⟩⟩

private lemma abelian_heights_le_lem_188 {𝒞 : Cone} {N : ℕ} (h : 𝒞.AbelianHeightsNs38 N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

private lemma witt_subspace_prop_lem_186 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : CoreArithmeticNs3828 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.IsExpNormExistsPred14 C t y) :
    D.IsExpNormExistsPred14 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_le_hyp_11920, b₆, h_le_hyp_15390⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_le_hyp_15390 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := h_le_hyp_11920 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (core_arithmetic_eq_lem_7230 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (core_arithmetic_eq_lem_7230 f).trans h₁⟩

private lemma abelian_heights_le_lem_662 {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma log_le_lem_400 {n : ℤ} (hn : 0 < n) : Arithmetic2.artinGaloisDef n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Arithmetic2.artinGaloisDef
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_le_of_exp_abs_lem_2 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : Arithmetic2.artinGaloisDef x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma witt_subspace_lt_of_prime_lem_2 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < padicValProdDef S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma abelian_heights_eq_lem_2012 {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : SharpForm 𝒞 d₀ d' → ℤ} (h : IsCoprimeLePred2 d₀ d' X S ζ) : ζ (norm_iff_lem 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def absDef_118 {𝒞 : Cone} {d₀ d' : ℕ} (h_step_hyp_52278 h_step_hyp_46276 h_step_hyp_56776 : SharpForm 𝒞 d₀ d' → ℤ)
    (h_step_hyp_56660 : Fin 6 → ℤ) : SharpForm 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => h_step_hyp_52278 (Sum.inl (true, l))
  | Sum.inl (false, l) => h_step_hyp_46276 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => h_step_hyp_56776 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_step_hyp_56660 i

theorem abelian_heights_eq_lem_2728 : IsWittSubspaceEqPred730 := by
  rintro ⟨h_mvpoly_poly_hyp_96, h_computable_hyp_32, h_le_hyp_1434⟩ ⟨F₁, h_computable_hyp_30, h_step_hyp_50488⟩ ⟨F₂, h_computable_hyp_74, h_le_hyp_1160⟩ ⟨F₃, h_computable_hyp_58, h_step_hyp_36616⟩ ⟨h_step_hyp_38790, F₄, h_computable_hyp_24, h_computable_hyp_16, h_step_hyp_12364⟩
    ⟨h_step_hyp_54190, h_computable_hyp_10, h_step_hyp_50318⟩ ⟨h_step_hyp_10224, h_computable_hyp_46, h_step_hyp_23234⟩ h_card_le_hyp_284 ⟨h_step_hyp_9224, h_computable_hyp_84, h_step_hyp_62780⟩ ⟨h_step_hyp_60998, h_computable_hyp_44, val_fld_656⟩ h_step_hyp_34446
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    computable_eq_lem_1232 h_computable_hyp_32 h_computable_hyp_30 h_computable_hyp_74 h_computable_hyp_58 h_computable_hyp_24 h_computable_hyp_16 h_computable_hyp_46 h_computable_hyp_84 h_computable_hyp_10 h_computable_hyp_44, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg h_le_hyp_7400 heN h_le_hyp_7720 a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht h_step_hyp_43232
  subst hL hL'
  obtain ⟨M₀, h_step_hyp_8892⟩ : ∃ M, M = IsAbelianHeightsLePred60 h_mvpoly_poly_hyp_96 N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = IsAbelianHeightsLePred60 F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = IsAbelianHeightsLePred60 F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, h_eq_hyp_1848⟩ : ∃ M, M = IsAbelianHeightsLePred60 F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = h_step_hyp_38790 M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, h_eq_hyp_1144⟩ : ∃ M, M = IsAbelianHeightsLePred60 F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, h_eq_hyp_7506⟩ : ∃ M, M = max M₄ (h_step_hyp_54190 M₄ c₀) := ⟨_, rfl⟩
  have h_step_hyp_33144 : abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' =
      2 * F₂ M₁ + h_step_hyp_54190 M₄ c₀ + h_step_hyp_10224 M₅ + (2 * h_step_hyp_9224 M₅ * (a + a' + 1) + 1) +
        h_step_hyp_60998 M₅ c₀ * (a + a' + 1) := by
    subst h_step_hyp_8892 hM₁ hM₂ h_eq_hyp_1848 hc₀ h_eq_hyp_1144 h_eq_hyp_7506; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, h_lt_hyp_1176⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, h_le_hyp_8496⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, h_le_hyp_6276⟩ : ∃ C, C = h_step_hyp_54190 M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, h_le_hyp_10510⟩ : ∃ C, C = h_step_hyp_10224 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, h_le_hyp_13794⟩ : ∃ C, C = h_step_hyp_9224 M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, h_step_hyp_9992⟩ : ∃ C, C = h_step_hyp_60998 M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := h_step_hyp_8892 ▸ abelian_heights_le_lem_644 _ _
  have h₀ : h_mvpoly_poly_hyp_96 N ≤ M₀ := h_step_hyp_8892 ▸ abelian_heights_le_lem_402 _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ abelian_heights_le_lem_644 _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ abelian_heights_le_lem_402 _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ abelian_heights_le_lem_644 _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ abelian_heights_le_lem_402 _ _
  have n₃ : M₂ ≤ M₃ := h_eq_hyp_1848 ▸ abelian_heights_le_lem_644 _ _
  have k₃ : C₃ ≤ M₃ := h_lt_hyp_1176 ▸ h_eq_hyp_1848 ▸ abelian_heights_le_lem_402 _ _
  have n₄ : M₃ ≤ M₄ := h_eq_hyp_1144 ▸ abelian_heights_le_lem_644 _ _
  have k₄ : C₄ ≤ M₄ := h_le_hyp_8496 ▸ h_eq_hyp_1144 ▸ abelian_heights_le_lem_402 _ _
  have h_le_hyp_5288 : M₄ ≤ M₅ := h_eq_hyp_7506 ▸ le_max_left _ _
  have h_le_hyp_6352 : C₅ ≤ M₅ := h_le_hyp_6276 ▸ h_eq_hyp_7506 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (h_mvpoly_poly_hyp_96 N) with hK
  have h_le_hyp_9030 : K ≤ M₀ := max_le ((abelian_heights_le_lem_188 h𝒞).trans n₀) h₀
  have hN : logHeightFinrankDef_4 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_step_hyp_43232
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ logHeightFinrankDef_4 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' : ℕ) :=
    Nat.cast_nonneg _
  have h_le_hyp_12090 : 0 ≤ ((e : ℝ) + ε) * logHeightFinrankDef_4 t := mul_nonneg (by positivity) matrix_eq_zero_lem_168
  have h_le_hyp_2484 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_step_hyp_43232
    linarith
  have h_log_abs_hyp_18 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (logHeightFinrankDef_4 t + 1) := by
    have h_step_hyp_44912 := h_le_hyp_1434 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_step_hyp_44912
    have h₁ := mul_le_mul_of_nonneg_left h_step_hyp_44912 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * logHeightFinrankDef_4 t + h_mvpoly_poly_hyp_96 N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (h_mvpoly_poly_hyp_96 N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk matrix_eq_zero_lem_168]
  have h_step_hyp_58940 : 𝒞.IsAbelianHeightsPropPred26 d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_log_abs_hyp_18⟩
  have s₀ := linear_recurrence_prop_lem_166 h𝒞 n₀
  have s₁ := linear_recurrence_prop_lem_166 h𝒞 (n₀.trans n₁)
  have s₂ := linear_recurrence_prop_lem_166 h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := linear_recurrence_prop_lem_166 h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := linear_recurrence_prop_lem_166 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := linear_recurrence_prop_lem_166 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans h_le_hyp_5288)))))
  obtain ⟨D, h_step_hyp_43102, h_step_hyp_52604, h_le_hyp_11480, h_le_hyp_440, h_le_hyp_740, h_step_hyp_13614, h_step_hyp_6422⟩ :=
    h_step_hyp_50488 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) h_le_hyp_9030 L L' t y h_step_hyp_58940
  rw [← hC₁] at h_step_hyp_52604 h_le_hyp_11480 h_le_hyp_440 h_le_hyp_740 h_step_hyp_13614 h_step_hyp_6422
  obtain ⟨h_step_hyp_52278, h_norm_lt_hyp_52, h_step_hyp_40092, h_step_hyp_3540⟩ := h_le_hyp_1160 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D h_step_hyp_58940 h_step_hyp_43102 h_step_hyp_52604 h_le_hyp_11480 h_le_hyp_440 h_le_hyp_740 h_step_hyp_13614 h_step_hyp_6422
  rw [← hC₂] at h_step_hyp_40092 h_step_hyp_3540
  have hn : 0 < h_step_hyp_52278 (den true) := h_norm_lt_hyp_52.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, h_mem_hyp_4102, h_mem_hyp_4196⟩ := h_step_hyp_36616 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (h_step_hyp_52278 (den true)) h_step_hyp_58940 h_step_hyp_43102 (witt_subspace_prop_lem_186 b₁₂ h_step_hyp_52604)
    (abelian_heights_le_lem_662 hJ₁ (k₁.trans n₂) h_le_hyp_11480) (abelian_heights_le_lem_662 hJ₁ (k₁.trans n₂) h_le_hyp_440)
    (fun v => abelian_heights_le_lem_662 hJ₁ (k₁.trans n₂) (h_le_hyp_740 v)) (abelian_heights_le_lem_662 hJ₁ (k₁.trans n₂) h_step_hyp_13614)
    hn (abelian_heights_le_lem_662 hJ₁ k₂ h_step_hyp_40092)
  rw [← h_lt_hyp_1176] at h_mem_hyp_4196
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, h_step_hyp_62190⟩ := h_step_hyp_12364 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨IsMvpolyPolyExistsPred176, h_eq_hyp_9568, h_step_hyp_24134, hS₁, hS₂, h_mvpoly_poly_eq_hyp_42, h_prime_abs_exists_hyp, h_step_hyp_28038, h_step_hyp_45568⟩ := h_step_hyp_62190 L L' t y D (h_step_hyp_52278 (den true)) S
    h_step_hyp_58940 h_step_hyp_43102 (witt_subspace_prop_lem_186 b₁₃ h_step_hyp_52604)
    (fun v => abelian_heights_le_lem_662 hJ₁ (k₁.trans (n₂.trans n₃)) (h_le_hyp_740 v)) hSp h_mem_hyp_4102
    (abelian_heights_le_lem_662 hJ₁ k₃ h_mem_hyp_4196)
  rw [← hc₀] at h_step_hyp_24134
  rw [← h_le_hyp_8496] at hS₁ hS₂ h_mvpoly_poly_eq_hyp_42 h_prime_abs_exists_hyp h_step_hyp_28038 h_step_hyp_45568
  obtain ⟨h_step_hyp_46276, h_step_hyp_45898, h_step_hyp_15560, h_step_hyp_47038, h_step_hyp_36346⟩ := h_step_hyp_50318 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y IsMvpolyPolyExistsPred176 S hSp h_step_hyp_58940 h_eq_hyp_9568 h_step_hyp_24134 (abelian_heights_le_lem_662 hJ₁ k₄ hS₁)
    (abelian_heights_le_lem_662 hJ₁ k₄ hS₂) (fun v => abelian_heights_le_lem_662 hJ₁ k₄ (h_prime_abs_exists_hyp v))
    (abelian_heights_le_lem_662 hJ₁ k₄ h_step_hyp_28038) (fun f => abelian_heights_le_lem_662 hJ₁ k₄ (h_step_hyp_45568 f))
  rw [← h_le_hyp_6276] at h_step_hyp_47038 h_step_hyp_36346
  have hnS : 0 < h_step_hyp_46276 (den false) := h_step_hyp_45898.1
  have h_le_hyp_9352 : C₁ ≤ M₅ := by omega
  have h_le_hyp_9026 : C₂ ≤ M₅ := by omega
  have h_le_hyp_10022 : C₄ ≤ M₅ := by omega
  obtain ⟨h_step_hyp_56776, h_step_hyp_9010, h_step_hyp_3620⟩ := h_step_hyp_23234 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D IsMvpolyPolyExistsPred176 h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568 (abelian_heights_le_lem_662 hJ₁ h_le_hyp_9352 h_le_hyp_11480) (abelian_heights_le_lem_662 hJ₁ h_le_hyp_10022 hS₁)
    (abelian_heights_le_lem_662 hJ₁ h_le_hyp_9352 h_le_hyp_440) (abelian_heights_le_lem_662 hJ₁ h_le_hyp_10022 h_mvpoly_poly_eq_hyp_42)
  rw [← h_le_hyp_10510] at h_step_hyp_3620
  obtain ⟨h_step_hyp_40824, h_step_hyp_25070⟩ := h_step_hyp_62780 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568
    (abelian_heights_le_lem_662 hJ₁ h_le_hyp_9352 h_le_hyp_440) (abelian_heights_le_lem_662 hJ₁ h_le_hyp_10022 hS₂)
    (abelian_heights_le_lem_662 hJ₁ h_le_hyp_9352 h_step_hyp_13614) (abelian_heights_le_lem_662 hJ₁ h_le_hyp_10022 h_step_hyp_28038)
    (abelian_heights_le_lem_662 hJ₁ h_le_hyp_10022 h_mvpoly_poly_eq_hyp_42) hn hnS (abelian_heights_le_lem_662 hJ₁ h_le_hyp_9026 h_step_hyp_40092)
    (abelian_heights_le_lem_662 hJ₁ h_le_hyp_6352 h_step_hyp_47038)
  rw [← h_le_hyp_13794] at h_step_hyp_25070
  obtain ⟨h_step_hyp_56660, h_step_hyp_40630⟩ := h_card_le_hyp_284 𝒞 (finrank ℚ L) (finrank ℚ L')
    (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) g e a a') S h_step_hyp_40824 hSp
  let ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := absDef_118 h_step_hyp_52278 h_step_hyp_46276 h_step_hyp_56776 h_step_hyp_56660
  obtain ⟨h_step_hyp_56208, h_step_hyp_40486⟩ := h_step_hyp_40630 ζ fun _ => rfl
  have h_step_hyp_47382 : D.ArtinGaloisNs138 _ _ true t y ζ := h_norm_lt_hyp_52
  have h_step_hyp_31228 : IsMvpolyPolyExistsPred176.ArtinGaloisNs138 _ _ false t y ζ := h_step_hyp_45898
  have h_step_hyp_38106 : IsAbelianHeightsLtPred6 _ _ D IsMvpolyPolyExistsPred176 ζ := h_step_hyp_9010
  have h_step_hyp_35658 : IsCoprimeLePred2 _ _ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_step_hyp_56208
  obtain ⟨h_step_hyp_20072, hunit⟩ := h_step_hyp_34446 𝒞 g e d a a' K a₀ α L L' t y D IsMvpolyPolyExistsPred176 S ζ h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568 h_step_hyp_47382 h_step_hyp_31228 h_step_hyp_38106
    h_step_hyp_35658
  have hu : ζ (norm_iff_lem 2) = (padicValProdDef S (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false))
      g e a a').num : ℤ) := by
    rw [h_step_hyp_56208.2.2.2.1, abelian_heights_eq_lem_2012 h_step_hyp_56208]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [h_step_hyp_16728, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have h_eq_hyp_1620 := val_fld_656 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) S h_step_hyp_58940 h_step_hyp_43102
    (witt_subspace_prop_lem_186 (by exact_mod_cast h_le_hyp_9352) h_step_hyp_52604) hSp h_mem_hyp_4102 hn h_eq_hyp_9568 h_step_hyp_24134 hnS h_step_hyp_15560
  rw [← h_step_hyp_9992] at h_eq_hyp_1620
  have h_step_hyp_5078 : Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) = Real.log (h_step_hyp_52278 (den true)) := log_le_lem_400 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have h_step_hyp_35444 : ((abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [h_step_hyp_33144, ← hC₂, ← h_le_hyp_6276, ← h_le_hyp_10510, ← h_le_hyp_13794, ← h_step_hyp_9992]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have h_step_hyp_20200 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have h_le_hyp_1694 : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have h_computable_hyp_50 : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have h_le_hyp_12254 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg h_le_hyp_1694 hsum
  have h_le_hyp_10388 : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg h_computable_hyp_50 hsum
  refine ⟨ζ, h_step_hyp_20072, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast witt_subspace_lt_of_prime_lem_2 hSp _
  · intro l
    change Arithmetic2.artinGaloisDef (ζ l) ≤ ((abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' : ℕ) : ℝ) *
      (logHeightFinrankDef_4 t + 1)
    rw [h_step_hyp_35444]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : Arithmetic2.artinGaloisDef (h_step_hyp_46276 (Sum.inl (false, l))) ≤ C₅ * (logHeightFinrankDef_4 t + 1) :=
          h_step_hyp_36346 (Sum.inl (false, l)) rfl
        change Arithmetic2.artinGaloisDef (h_step_hyp_46276 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := log_le_of_exp_abs_lem_2 hn (Nat.cast_nonneg _) (h_step_hyp_3540 (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (logHeightFinrankDef_4 t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : Arithmetic2.artinGaloisDef (h_step_hyp_52278 (Sum.inl (true, l))) ≤ (2 * C₂) * (logHeightFinrankDef_4 t + 1) := by
          linarith
        change Arithmetic2.artinGaloisDef (h_step_hyp_52278 _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_step_hyp_3620 l
      change Arithmetic2.artinGaloisDef (h_step_hyp_56776 _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_step_hyp_40486 i
      have h₂ : Arithmetic2.artinGaloisDef (h_step_hyp_56660 i) ≤ (2 * C₇ * s + 1) * (logHeightFinrankDef_4 t + 1) := by
        calc Arithmetic2.artinGaloisDef (h_step_hyp_56660 i) ≤ 2 * (C₇ * s * (logHeightFinrankDef_4 t + 1)) + 1 * (logHeightFinrankDef_4 t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (logHeightFinrankDef_4 t + 1) := by ring
      change Arithmetic2.artinGaloisDef (h_step_hyp_56660 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change Arithmetic2.artinGaloisDef (ζ l) ≤ Arithmetic2.artinGaloisDef (ζ (den true)) +
      ((abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' : ℕ) : ℝ)
    rw [h_step_hyp_35444]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [absDef_4])
      · have h₁ := log_le_of_exp_abs_lem_2 hn (Nat.cast_nonneg _) (h_step_hyp_3540 (Sum.inl (true, l)) rfl)
        change Arithmetic2.artinGaloisDef (h_step_hyp_52278 _) ≤ Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) + _
        rw [h_step_hyp_5078]
        linarith
    · exact absurd hl (by simp [absDef_4])
  · change (a' : ℝ) * Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (norm_iff_lem 2) : ℤ) : ℝ)
    rw [hu, h_step_hyp_5078, ← hN, Int.cast_natCast]
    have h_eq_hyp_6022 : (a : ℝ) * logHeightFinrankDef_4 t / (2 * ((n : ℝ) + 1)) = ε * a * logHeightFinrankDef_4 t / 2 := by
      rw [h_step_hyp_16728]
      field_simp
    rw [h_eq_hyp_6022]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') -
      e * logHeightFinrankDef_4 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * logHeightFinrankDef_4 t + ((abelianHeightsDef_360 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ h_step_hyp_38790 F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [h_step_hyp_35444] at hQ₁
    have matrix_det_le_of_cont_lem : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ matrix_eq_zero_lem_168
    have h_le_hyp_2696 : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, h_step_hyp_20200, c₆, h_le_hyp_12254, h_le_hyp_10388]
    have h₄ := mul_le_mul_of_nonneg_right matrix_det_le_of_cont_lem h_le_hyp_2696
    linarith only [h_eq_hyp_1620, h₁, h₃, h₄, c₂, h_step_hyp_20200, c₆, h_le_hyp_12254, h_le_hyp_10388]

end Arithmetic2.AbelianHeights
