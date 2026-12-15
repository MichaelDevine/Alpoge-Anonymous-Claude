module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrime
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MvpolyPoly60
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe1184

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem matrix_linear_le_lem_1990 {k MatrixLinearNs540 T φ abelianHeightsDef_396 CoreArithmeticNs1070 nu IsArtinGaloisExistsPred490 lo : ℝ} (hk : 3 ≤ k) (val_fld_3706 : 0 ≤ MatrixLinearNs540) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (h_discr_eq_hyp_4 : abelianHeightsDef_396 ≤ 4 * MatrixLinearNs540 * T * φ) (h_ideal_norm_ideal_ne_zero_hyp : 0 ≤ CoreArithmeticNs1070) (h_le_hyp_4398 : CoreArithmeticNs1070 ≤ MatrixLinearNs540 * T) (h_le_hyp_14736 : 0 ≤ nu)
    (h_eq_hyp_2426 : nu ≤ 2 * MatrixLinearNs540 * T) (h_le_hyp_15048 : 0 ≤ lo) (hlo : lo ≤ MatrixLinearNs540) (h_ne_zero_hyp_280 : 0 ≤ IsArtinGaloisExistsPred490) (hH : IsArtinGaloisExistsPred490 ≤ T ^ 2) :
    (k * abelianHeightsDef_396) * (k * (2 * CoreArithmeticNs1070)) + ((k + 1) * abelianHeightsDef_396) * ((k + 1) * (2 * (CoreArithmeticNs1070 + nu))) + lo ^ 2 * IsArtinGaloisExistsPred490 + 20 * MatrixLinearNs540 ^ 2 * T ≤
      10 ^ 4 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  have val_fld_6406 : T ≤ T ^ 2 := by nlinarith
  have h_le_hyp_11254 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * abelianHeightsDef_396) * (k * (2 * CoreArithmeticNs1070)) ≤ (k * (4 * MatrixLinearNs540 * T * φ)) * (k * (2 * (MatrixLinearNs540 * T))) := by gcongr
  have e2 : ((k + 1) * abelianHeightsDef_396) * ((k + 1) * (2 * (CoreArithmeticNs1070 + nu))) ≤
      ((k + 1) * (4 * MatrixLinearNs540 * T * φ)) * ((k + 1) * (2 * (MatrixLinearNs540 * T + 2 * MatrixLinearNs540 * T))) := by gcongr
  have matrix_linear_eq_lem_9940 : lo ^ 2 * IsArtinGaloisExistsPred490 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by gcongr
  have schemes_curves_mem_lem_272 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 * φ := by positivity
  have matrix_linear_eq_lem_662 : ((k + 1) * (4 * MatrixLinearNs540 * T * φ)) * ((k + 1) * (2 * (MatrixLinearNs540 * T + 2 * MatrixLinearNs540 * T))) =
      24 * (k + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) := by ring
  have matrix_linear_eq_lem_8308 : (k * (4 * MatrixLinearNs540 * T * φ)) * (k * (2 * (MatrixLinearNs540 * T))) = 8 * k ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) := by ring
  have core_arithmetic_eq_lem_18972 : 24 * (k + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) := by nlinarith
  have h_eq_hyp_5750 : MatrixLinearNs540 ^ 2 * T ^ 2 * φ ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * φ := by
    have : MatrixLinearNs540 ^ 2 * φ * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left h_le_hyp_11254 (by positivity)
    linarith
  have witt_subspace_eq_lem_2668 : MatrixLinearNs540 ^ 2 * T ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (val_fld_6406.trans h_le_hyp_11254) (by positivity)
  have core_arithmetic_eq_lem_2660 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left h_le_hyp_11254 (by positivity)
  have core_arithmetic_eq_lem_1694 : 0 ≤ k ^ 2 := by positivity
  have artin_galois_ne_zero_lem_828 : k ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left h_eq_hyp_5750 core_arithmetic_eq_lem_1694
  nlinarith

private theorem log_card_le_lem_154 {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_log_hyp_370 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact val_fld_2864
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_log_le_hyp_124 := h_log_hyp_370 M prop_fld_1538.le hM
  have hlq := h_log_hyp_370 _ (Nat.cast_nonneg _) hq
  have h_log_le_hyp_966 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_hyp_63368 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_966
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn h_step_hyp_63368 val_fld_2864
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos prop_fld_1538 (mul_pos (pow_pos (pow_pos hp0 _) _) polynomial_rings_eq_lem_1442)).ne',
      Real.log_mul prop_fld_1538.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) polynomial_rings_eq_lem_1442).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' polynomial_rings_eq_lem_1442.ne']
    simp only [Real.log_pow]
    linarith only [hc, h_log_le_hyp_124, hlq, hn, val_fld_6406, hT]

open Classical in
theorem matrix_linear_prop_of_log_card_lem_12 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod M) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (hV : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, Loc (V (some (.inl a))) ∧ IsConvexMeasureEqPred184 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : CombinatoricsGraphNs150 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := zmodDef_344 S n b E none (some (.inr j))
    ∀ r, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2 + 2 * N.card * lo * (Cone.mass_2 p n (b none) +
        sumPrimeDef_6 p n (fun a : σ₀ => b (some (.inl a)))) - coreArithmeticDef_1238 MatrixLinearNs540 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (IsPrimeExistsPred20 x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_step_hyp_18228, h_integrable_hyp_56, h_step_hyp_17916, val_fld_6034, matrix_linear_mem_of_ideal_lem_42, -, -, hf1, hf2⟩ :=
    combinatorics_graph_prop_of_zmod_lem_4 j X T₀ T₁ h_le_hyp_470 V hV h_step_hyp_53970 hV₁ E hE v' h_eq_hyp_636
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with h_step_hyp_52626
  set L : towerBound → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have coeff_ne_zero_of_val_lem : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have h_card_hyp_180 : v ∉ N := hv'
  have hF : AnalyticZeroFree.Cone.ConvexMeasureNs2250 (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, L]
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (absZmodDef_14 (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [zmod_eq_lem_938, zmod_eq_lem_938, Units.val_one, one_mul]
        simp [L, absZmodDef_14, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have h_step_hyp_47286 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_hyp_47426) × ((σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × h_step_hyp_47426) × (σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_6034 e
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (convex_measure_iff_lem_102.1 h2).2.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (h_step_hyp_30322 : towerBound → Δ), Indep (E'' α) h_step_hyp_30322 ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 L Z') (mvpoly_poly_eq_lem_28 (E'' α) h_step_hyp_30322) ∧
        IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E'' α) h_step_hyp_30322) (mvpoly_poly_eq_lem_28 L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_hyp_47426) × ((σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × h_step_hyp_47426 × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_6034 e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (convex_measure_iff_lem_102.1 h2).2.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have h_step_hyp_21172 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) h_step_hyp_21172))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have h_step_hyp_4904 : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have h_step_hyp_21172 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun h_step_hyp_4904 a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext h_step_hyp_21172 (funext fun a' => congrFun h_step_hyp_4904 a'.1))))
  have h_step_hyp_56470 := core_arithmetic_prop_of_card_zmod_lem S none (some (.inr j)) b N hW coeff_ne_zero_of_val_lem hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (val_fld_2332 m μ hd).2) h_step_hyp_51838 hk E'' h_step_hyp_17916 h_card_hyp_180 hF h_step_hyp_47286
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := zmodDef_344 S n b E'' none (some (.inr j)) with hx''
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := le_trans (NNReal.coe_nonneg _) (val_fld_3706 none 0 0)
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_log_le_hyp_966 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_hyp_63368 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_966
  have h_eq_hyp_2956 : ((MatrixLinearNs540.toNNReal : ℝ≥0) : ℝ) = MatrixLinearNs540 := Real.coe_toNNReal _ h_le_hyp_5542
  have h_lt_hyp_82 : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b α 0 μ ≤ MatrixLinearNs540.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, h_eq_hyp_2956]; exact val_fld_3706 α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set abelianHeightsDef_396 : ℝ := 4 * (MatrixLinearNs540.toNNReal : ℝ) * (√(c : ℝ) * coreArithmeticDef_620 (8 * c * τ) (n * Real.log p)) with h_discr_eq_hyp_4
  set CoreArithmeticNs1070 : ℝ := (MatrixLinearNs540.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with h_le_hyp_4398
  have h_le_hyp_1530 : 0 ≤ abelianHeightsDef_396 := by rw [h_discr_eq_hyp_4, coreArithmeticDef_620]; positivity
  have h_ideal_norm_ideal_ne_zero_hyp : 0 ≤ CoreArithmeticNs1070 := by rw [h_le_hyp_4398]; positivity
  have hdist : ∀ w, dist (IsPrimeExistsPred20 x w) (IsPrimeExistsPred20 x'' w) ≤ abelianHeightsDef_396 := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ abelianHeightsDef_396
      simpa using h_le_hyp_1530
    · exact convex_measure_le_of_zmod_lem_22 S b hb h_lt_hyp_82 coeff_ne_zero_of_val_lem hE.1 h_step_hyp_17916 hε0 h_eq_hyp_2388 matrix_linear_mem_of_ideal_lem_42 (s.val : ℤ)
  have h_step_hyp_16176 : ∀ {F : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)}, (MatrixLinearNs1134 fun ω α => F α ω) →
      ∀ w, norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 (zmodDef_344 S n b F none (some (.inr j))) w) ≤ CoreArithmeticNs1070 := by
    intro F hF w
    rcases w with _ | s
    · show norm_integral_eq_of_measurable_lem (0 : W.M.F) ≤ CoreArithmeticNs1070
      simpa [norm_integral_eq_of_measurable_lem] using h_ideal_norm_ideal_ne_zero_hyp
    · exact AnalyticZeroFree.Cone.log_card_le_lem_150 S hb h_lt_hyp_82 (core_arithmetic_eq_of_prime_zmod_lem_6 coeff_ne_zero_of_val_lem hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x'') r) ^ 2 + ((N.card : ℝ) * abelianHeightsDef_396) * ((N.card : ℝ) * (2 * CoreArithmeticNs1070)) := by
    have e := sum_le_of_zmod_lem_26 N (IsPrimeExistsPred20 x) (IsPrimeExistsPred20 x'') r
    have s1 := hsum N _ abelianHeightsDef_396 hdist
    have s2 := hsum N (fun w => norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x w) + norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x'' w)) (2 * CoreArithmeticNs1070) fun w => by
      have := h_step_hyp_16176 hE.1 w; have := h_step_hyp_16176 h_step_hyp_17916 w; linarith
    have witt_subspace_eq_lem_2272 : (∑ w ∈ N, dist (IsPrimeExistsPred20 x w) (IsPrimeExistsPred20 x'' w)) * ∑ w ∈ N, (norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x w) + norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x'' w))
        ≤ ((N.card : ℝ) * abelianHeightsDef_396) * ((N.card : ℝ) * (2 * CoreArithmeticNs1070)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z') with hu
  have h2 : norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 x'') v u) r) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * abelianHeightsDef_396) * (((N.card : ℝ) + 1) * (2 * (CoreArithmeticNs1070 + norm_integral_eq_of_measurable_lem u))) := by
    have e := sum_le_of_zmod_lem_26 (insert v N) (Function.update (IsPrimeExistsPred20 x'') v u)
      (Function.update (IsPrimeExistsPred20 x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem h_card_hyp_180]; push_cast; ring
    have hu0 : 0 ≤ norm_integral_eq_of_measurable_lem u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (IsPrimeExistsPred20 x'') v u w)
      (Function.update (IsPrimeExistsPred20 x) v u w)) abelianHeightsDef_396 fun w => by
        by_cases hw : w = v
        · subst hw; simp [h_le_hyp_1530]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => norm_integral_eq_of_measurable_lem (Function.update (IsPrimeExistsPred20 x'') v u w) +
      norm_integral_eq_of_measurable_lem (Function.update (IsPrimeExistsPred20 x) v u w)) (2 * (CoreArithmeticNs1070 + norm_integral_eq_of_measurable_lem u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := h_step_hyp_16176 hE.1 w; have := h_step_hyp_16176 h_step_hyp_17916 w; linarith
    rw [hcard] at s1 s2
    have witt_subspace_eq_lem_2272 := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have h_poly_hyp_12 : Loc X := by
    have := h_le_hyp_470.1.comp fun q : ZMod M × h_step_hyp_47426 × h_step_hyp_44734 => q.1
    exact this
  have h_step_hyp_2498 : Loc T₀ := h_le_hyp_470.1.comp fun q : ZMod M × h_step_hyp_47426 × h_step_hyp_44734 => q.2.1
  have h_step_hyp_29650 : Loc (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.mvpoly_poly_eq_lem_28 (Loc.mvpoly_poly_eq_lem_28 h_poly_hyp_12 (hV₁ j).1) h_step_hyp_2498).comp
      fun q : (ZMod M × ℤ) × h_step_hyp_47426 => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, Function.comp]
  set MvpolyPolyStruct30 := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_le_hyp_776
  have h_step_hyp_38272 : MatrixLinearNs1134 (fun ω => (R₂ ω, R₀ ω)) := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18228 (Equiv.prodAssoc _ _ _).symm
    exact (convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have h_le_hyp_14212 : Indep MvpolyPolyStruct30 (fun ω => (R₂ ω, R₀ ω)) := h_integrable_hyp_56.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have h_step_hyp_30520 : IsConvexMeasureEqPred184 (fun ω α => E α ω) MvpolyPolyStruct30 := fun ω ω' h => congrArg Prod.fst h
  have h_le_hyp_10418 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X fun ω => v' * V (some (.inr j)) ω) T₀) MvpolyPolyStruct30 := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have h_ideal_eq_hyp : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, hX, h0, h_ideal_eq_hyp]
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z') = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have polynomial_rings_le_lem_1128 := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 polynomial_rings_le_lem_1128))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have polynomial_rings_le_lem_1128 := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 polynomial_rings_le_lem_1128)
  have hcomp : norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 x) v u) r) ^ 2 =
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 x) v
        (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, h_step_hyp_45158]
    exact ConvexMeasureNs1320.core_arithmetic_prop_of_zmod_lem_10 S j b N h_card_hyp_180 hb hE.1 h_step_hyp_29650 h_step_hyp_38272 h_le_hyp_14212 h_step_hyp_30520 h_le_hyp_10418 lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have h_cont_hyp_52 := ConvexMeasureNs1320.card_le_of_log_lem_4 (N := N) (hb none) (hb (some (.inr j))) hT hn (val_fld_3706 none) hint hk
    val_fld_2332 hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.mass_2 p n (b α) =
      sumPrimeDef_6 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at h_step_hyp_56470
  have h_log_hyp_370 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact val_fld_2864
    · exact (Real.log_le_iff_le_exp h0).2 h
  have h_eq_hyp_352 : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have h_step_hyp_41162 : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have h_mem_hyp_4030 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [MatrixLinearNs1134.H h_step_hyp_38272, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (h_eq_hyp_352.trans hcard) hn h_step_hyp_63368 val_fld_2864
    rw [e, _root_.sq]
    exact this
  have h_le_hyp_3624 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [MatrixLinearNs1134.H h_step_hyp_38272]; exact Real.log_natCast_nonneg _
  have h_step_hyp_44818 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_hyp_47426) × ((σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × h_step_hyp_47426) × ((σ₁ → ZMod (p ^ n)) × h_step_hyp_44734)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_6034 e
    exact (convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have h_step_hyp_23480 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [convex_measure_eq_lem_5852 h_step_hyp_44818.1, MatrixLinearNs1134.H h_step_hyp_44818, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_card_le_lem_154 hT hn h_step_hyp_41162 hM h_mem_hyp_3464
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u ≤ 2 * MatrixLinearNs540 * T := by
    have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) := dist_nonneg
    have val_fld_1424 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h_step_hyp_23480
    rw [hu, CoreArithmeticNs3666.convex_measure_eq_lem_6884, ht]
    have := mul_le_mul (hlh.trans hhi) val_fld_1424 hF0 h_le_hyp_5542
    linarith only [this]
  have h_ne_zero_hyp_34 : 0 ≤ coreArithmeticDef_620 (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have mvpoly_poly_supp_mem_lem_114 : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq val_fld_2864
  have h_step_hyp_30140 : coreArithmeticDef_620 (8 * c * τ) (n * Real.log p) ≤ coreArithmeticDef_620 (8 * c * τ) (3 * T ^ 2) := by
    unfold coreArithmeticDef_620
    have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have h_le_hyp_8126 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, val_fld_6406, hT]
    have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h_le_hyp_8126 hε0
    exact Real.sqrt_le_sqrt (by linarith only [h_dvd_hyp_98])
  have h_le_hyp_4770 : abelianHeightsDef_396 ≤ 4 * MatrixLinearNs540 * T * coreArithmeticDef_620 (8 * c * τ) (3 * T ^ 2) := by
    rw [h_discr_eq_hyp_4, h_eq_hyp_2956]
    have : √(c : ℝ) * coreArithmeticDef_620 (8 * c * τ) (n * Real.log p) ≤ T * coreArithmeticDef_620 (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul mvpoly_poly_supp_mem_lem_114 h_step_hyp_30140 (Real.sqrt_nonneg _) val_fld_2864
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * MatrixLinearNs540)
    linarith only [h4]
  have h_le_hyp_11066 : CoreArithmeticNs1070 ≤ MatrixLinearNs540 * T := by
    rw [h_le_hyp_4398, h_eq_hyp_2956]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn h_step_hyp_63368 val_fld_2864
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq val_fld_2864
    exact mul_le_mul_of_nonneg_left hs h_le_hyp_5542
  have h_card_hyp_132 := matrix_linear_le_lem_1990 (k := (N.card : ℝ)) (nu := norm_integral_eq_of_measurable_lem u) (by exact_mod_cast hk) h_le_hyp_5542 hT h_ne_zero_hyp_34 h_le_hyp_4770 h_ideal_norm_ideal_ne_zero_hyp h_le_hyp_11066 dist_nonneg h_eq_hyp_2426
    hlo.le (hlh.trans hhi) h_le_hyp_3624 h_mem_hyp_4030
  rw [ht] at h_step_hyp_56470 h_cont_hyp_52 hcomp
  unfold coreArithmeticDef_1238
  clear * - h_step_hyp_56470 h_cont_hyp_52 h1 h2 hcomp h_card_hyp_132
  linarith only [h_step_hyp_56470, h_cont_hyp_52, h1, h2, hcomp, h_card_hyp_132]

end AnalyticZeroFree
