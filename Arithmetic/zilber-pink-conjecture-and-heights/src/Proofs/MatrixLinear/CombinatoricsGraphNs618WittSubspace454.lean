module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodLe38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe440
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogInjAbs
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic112
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixDet34
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart5
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogLe914
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs3166

theorem wittSubspaceDef_454 (h : IsExpGaloisExistsPred) : IsPrimeCardExistsPred6 := by
  obtain ⟨c', h_step_hyp_16896, hL⟩ := card_le_lem_440 h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_card_lt_hyp q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle MatrixLinearNs298 lo hi h_le_hyp_1876 h_le_hyp_2400 h_le_hyp_10894 hlh h_le_hyp_12334 h_eq_hyp_4880 hint val_fld_2332
    N _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ X T₀ T₁ h_mem_hyp_3464 h_exp_card_le_hyp_4 h_le_hyp_470 AlgebraicNumbers _ U hU hU₀ hU₁ hQb hE h_le_hyp_4876 hN u u' h_step_hyp_24928 hu hu' V₀ V₀' h_step_hyp_53970 h_step_hyp_17568
    h_step_hyp_2350 h_step_hyp_59372 x x' hx hx'
  have h_eq_hyp_5988 : ConvexMeasureNs326 c' sc g := ConvexMeasureNs326.mono (by omega) h_card_lt_hyp
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_card_lt_hyp.2.2.2.1
  obtain ⟨k, h_step_hyp_5224⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_890 : sc.T ^ 60 ≤ k := h_step_hyp_5224 ▸ Nat.le_ceil _
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos val_fld_2864 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [h_step_hyp_5224]; linarith only [h1, h2, h3]
  have prop_fld_1940 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_le_hyp_890, hT]
    exact_mod_cast this
  have h_eq_hyp_8212 := CoreArithmeticNs600.log_le_lem_914 hT (Nat.cast_nonneg k) h_le_hyp_1204 (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, h_inj_hyp_346, hcb, h_step_hyp_11568, h_finrank_le_hyp, h_log_hyp_402, h_step_hyp_52846⟩ :=
    log_inj_abs_exists_lem sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) h_eq_hyp_8212
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := ConvexMeasureNs10.prime_sum_le_lem_28 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.computable_exists_lem_38 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have h_step_hyp_63252 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have h_le_hyp_13630 : (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) h_le_hyp_4876
  have val_fld_5684 := fun v : Fin k => hL w sc g h_eq_hyp_5988 σ₀ σ₁ j hcard a hst hti hle MatrixLinearNs298 h_le_hyp_1876 h_le_hyp_2400 N h_step_hyp_47426 h_step_hyp_44734 X T₀ T₁ h_le_hyp_470 AlgebraicNumbers U
    hU hU₀ hU₁ h_step_hyp_63252 hE h_le_hyp_13630 hN k h_le_hyp_1204 (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z h_step_hyp_51068 hzint h_step_hyp_12788 h_step_hyp_59780 using val_fld_5684
  let D : ConvexMeasureNs2026.Data2 w.A.M k :=
    { g := fun v => convexMeasureDef_306 (cN v)
      det := fun v => by simp [convexMeasureDef_306, Matrix.det_fin_two]
      IsMatrixLePred24 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_inj_hyp_346
        simp [convexMeasureDef_306] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ := fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β) with h_step_hyp_56340
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => MatrixLinearNs298.toNNReal * a α m μ with h_step_hyp_54758
  set MatrixLinearNs540 : ℝ := g.β * sc.T ^ 2 with h_step_hyp_22386
  set R₀ : ℕ := ⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4 with h_step_hyp_13840
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs298 := g.val_fld_5168.le.trans h_le_hyp_1876
  obtain ⟨h_le_hyp_5542, h_step_hyp_12108, h_le_hyp_11180, he₁, h_step_hyp_43504, h_le_hyp_8592, core_arithmetic_eq_lem_1694, h_le_hyp_14990, h_step_hyp_20700⟩ := core_arithmetic_le_lem_5766 (c := 2000 * (c' + 100)) (by omega) hT
    h_card_lt_hyp.2.2.2.1 h_le_hyp_13260 h_le_hyp_2400 sc.polynomial_rings_lt_lem_40 h_card_lt_hyp.1.1 h_le_hyp_12334 h_le_hyp_890
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp
    exact (one_le_pow₀ (by linarith)).trans h_step_hyp_55652
  have h_exp_hyp_90 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, h_le_hyp_7728, -, h_step_hyp_41102, -⟩ := h_card_lt_hyp
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_le_hyp_2972 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_7728 g.val_fld_5168.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := h_step_hyp_41102
  have mvpoly_poly_supp_mem_lem_114 := core_arithmetic_ne_zero_of_exp_lem hst hti hle (h_le_hyp_13120 := sc.lo) h_le_hyp_13260 h_le_hyp_2972 h_exp_hyp_90
  have hb : ∀ α, ConvexMeasureNs1910 sc.n (b α) := by
    exact mvpoly_poly_supp_mem_lem_114.1
  have h_step_hyp_18756 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540 := by
    exact fun α m μ => (mvpoly_poly_supp_mem_lem_114.2.1 α m μ).trans h_le_hyp_2400
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact mvpoly_poly_supp_mem_lem_114.2.2
  have prop_fld_2134 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.computable_exists_lem_38 P hP).1
  have h_le_hyp_8126 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.computable_exists_lem_38 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_le_fld_60
  have hsg := core_arithmetic_le_lem_4982 (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (MatrixLinearNs540 := MatrixLinearNs540) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.val_fld_5168 h_le_hyp_1876) h_le_hyp_12334 (by omega) core_arithmetic_eq_lem_1694 hint val_fld_2332
  have h_step_hyp_42820 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have h_step_hyp_12858 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have h_step_hyp_39316 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have h_step_hyp_29060 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact h_le_hyp_470.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have prop_fld_166 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 (sc.τ / 4) E V := by
    exact convex_measure_eq_of_abs_zmod_lem (by omega) h_card_lt_hyp j h_le_hyp_470 hU₀ hU₁ hQb hE h_le_hyp_4876
  have h_step_hyp_23530 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_card_lt_hyp.2.2.2.1
  have h_eq_hyp_5424 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) h_card_lt_hyp.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    h_card_lt_hyp.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have h_step_hyp_1286 : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
  have h_le_hyp_8320 : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_step_hyp_26934 : ∀ (u₁ : ℤ) (V₁ : towerBound → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.ConvexMeasureNs2124 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → card_abs_prod_le_lem (fun ω => V₁ ω ≠ core_arithmetic_iff_lem_206 X ω + u₁ * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.ArtinGaloisNs2986 sc a (fun α => α.elim V₁ fun β => core_arithmetic_iff_lem_206 (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u₁ : ℚ), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs298.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + MatrixLinearNs298 * sc.e) + 2 * MatrixLinearNs540 * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ h_ne_hyp_132 prop_fld_2334 hV₁ h_step_hyp_46200 hy
    exact core_arithmetic_prop_of_zmod_lem_32 w sc g j hst hT h_step_hyp_23530 h_eq_hyp_5424 h_le_hyp_1876 h_le_hyp_2400 h_le_hyp_12334 hcard h_le_hyp_1204 prop_fld_1940 (by funext α m μ; rfl) hb h_step_hyp_18756 hsupp
      prop_fld_2134 h_le_hyp_8126 h_step_hyp_42820 h_step_hyp_12858 rfl (fun β => rfl) h_step_hyp_29060 prop_fld_166 h_inj_hyp_346 h_finrank_le_hyp D h_step_hyp_13840 (fun v => rfl) (fun v => rfl) h_step_hyp_51068
      h_step_hyp_12788 h_step_hyp_59780 u₁ V₁ y hu₁ h_ne_hyp_132 prop_fld_2334 hV₁ h_step_hyp_46200 hy
  have h_step_hyp_11514 : sc.ω.ConvexMeasureNs2124 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_52846 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have h_step_hyp_60244 : sc.ω.ConvexMeasureNs2124 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_52846 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have core_arithmetic_eq_lem_3242 := h_step_hyp_26934 u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) h_step_hyp_11514 h_step_hyp_53970 h_step_hyp_2350 hx
  have has_deriv_eq_lem_62 := h_step_hyp_26934 u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) h_step_hyp_60244 h_step_hyp_17568 h_step_hyp_59372 hx'
  obtain ⟨core_arithmetic_eq_lem_23704, h_step_hyp_6440⟩ : ∃ core_arithmetic_eq_lem_23704 : ℕ, core_arithmetic_eq_lem_23704 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_1168 : g.β / sc.T ^ 10 ≤ core_arithmetic_eq_lem_23704 := h_step_hyp_6440 ▸ Nat.le_ceil _
  have h_le_hyp_14566 : (core_arithmetic_eq_lem_23704 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_step_hyp_6440 ▸ (Nat.ceil_lt_add_one (by linarith only [h_le_hyp_14990])).le
  have h_step_hyp_9328 : 1 ≤ core_arithmetic_eq_lem_23704 := by
    have : (1 : ℝ) ≤ core_arithmetic_eq_lem_23704 := by linarith only [h_le_hyp_1168, h_le_hyp_14990]
    exact_mod_cast this
  have h_le_hyp_15318 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.val_fld_550.le
  have h_log_lt_hyp_24 : sc.ω.ConvexMeasureNs2124 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_52846 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))) fun P _ hP => hP.1
  have h_step_hyp_29172 : ∀ v, sc.ω.ConvexMeasureNs2124 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
        CombinatoricsGraphNs150 (sc.τ / 4) E (fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β)) →
        dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (MatrixLinearNs298.toNNReal • a)
          (zmodZmodDef_24 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (h_step_hyp_59780 v) (le_add_of_nonneg_right h_le_hyp_15318) fun P _ hP => hP
  have h_eq_hyp_2228 : CoreArithmeticNs28 q₀ D.matrixLinearDef_38 (u : ZMod (q₀ : ℕ)) core_arithmetic_eq_lem_23704 ≤ g.β ^ 2 * sc.T ^ 40 :=
    core_arithmetic_prop_of_prime_card_lem w sc g h_step_hyp_16896 h_card_lt_hyp q₀ hq₀ j hcard a hst hti hle h_le_hyp_1876 h_le_hyp_2400 h_le_hyp_10894 hlh h_le_hyp_12334 h_eq_hyp_4880 hint val_fld_2332 X T₀ T₁
      h_mem_hyp_3464 h_exp_card_le_hyp_4 h_le_hyp_470 U hU hU₀ hU₁ hQb hE h_le_hyp_4876 hN h_step_hyp_5224 cN h_inj_hyp_346 (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul h_step_hyp_11568 h_finrank_le_hyp
      h_log_hyp_402 rfl h_log_lt_hyp_24 D (fun v => rfl) (fun v => rfl) h_step_hyp_51068 h_step_hyp_12788 h_step_hyp_29172 h_step_hyp_6440 _
  have zmodZmodDef_144 : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.MatrixLinearNs2764 ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v core_arithmetic_eq_lem_15176 => hu₁ v ?_⟩
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D, convexMeasureDef_306] at core_arithmetic_eq_lem_15176
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have matrix_eq_lem_1888 := zmod_le_lem_38 q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) h_step_hyp_9328 (h_step_hyp_24928.symm.dvd)
    (zmodZmodDef_144 u fun v => (hcb v).2.2.1) (zmodZmodDef_144 u' fun v => (hcb v).2.2.2)
  have hnum := core_arithmetic_prop_lem_112 (β := g.β) (T := sc.T) (MatrixLinearNs298 := MatrixLinearNs298) (MatrixLinearNs540 := MatrixLinearNs540) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := CoreArithmeticNs28 q₀ D.matrixLinearDef_38 (u : ZMod (q₀ : ℕ)) core_arithmetic_eq_lem_23704) (k := k) (q := core_arithmetic_eq_lem_23704) hT h_step_hyp_20700 le_rfl h_le_hyp_5542 h_step_hyp_12108 h_le_hyp_11180
    he₁ h_step_hyp_43504 h_le_hyp_890 h_le_hyp_1168 h_le_hyp_14566 (Nat.cast_nonneg _) h_le_hyp_8592 (mono_zmod_le_lem _ _ _ _) h_eq_hyp_2228
  have hmid : dist ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
      ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254)) ≤
      √(4 * (8 * core_arithmetic_eq_lem_23704 * R₀ + 4 * (R₀ + 1) * CoreArithmeticNs28 q₀ D.matrixLinearDef_38 (u : ZMod (q₀ : ℕ)) core_arithmetic_eq_lem_23704 / (core_arithmetic_eq_lem_23704 * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast matrix_eq_lem_1888))
  calc dist ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x)) ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x)) ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254)) +
        dist ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
          ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254)) +
        dist ((w.A.pl q₀).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254)) ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (PlacedTensorLiouville.Place.core_arithmetic_le_lem_6818 (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans core_arithmetic_eq_lem_3242)
        have e2 := (PlacedTensorLiouville.Place.core_arithmetic_le_lem_6818 (w.A.pl q₀) _ _).trans has_deriv_eq_lem_62
        linarith

end AnalyticZeroFree
