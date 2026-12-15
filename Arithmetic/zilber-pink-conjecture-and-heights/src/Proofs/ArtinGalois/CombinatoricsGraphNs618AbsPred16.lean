module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs706
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def IsAbsPropPred16 {w : CombinatoricsGraphNs232 L} {AlgebraicNumbers : ν → ℕ} (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (x y : ν) :
    ∀ i : CoreArithmeticNs706 x y ⊕ Unit, towerBound → convexMeasureDef_696 w.D (coreArithmeticDef_1582 AlgebraicNumbers x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def wittSubspaceDef_102 (w : CombinatoricsGraphNs232 L) (AlgebraicNumbers : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) ≃ convexMeasureDef_696 w.D (AlgebraicNumbers x) × ArtinGaloisStruct256 w AlgebraicNumbers x y × convexMeasureDef_696 w.D (AlgebraicNumbers y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, tensorLiouvilleDef_56⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def zmodDef_314 (w : CombinatoricsGraphNs232 L) (AlgebraicNumbers : ν → ℕ) (x y : ν) :
    ArtinGaloisStruct256 w AlgebraicNumbers x y × convexMeasureDef_696 w.D (AlgebraicNumbers y) ≃ ∀ i : CoreArithmeticNs706 x y ⊕ Unit, convexMeasureDef_696 w.D (coreArithmeticDef_1582 AlgebraicNumbers x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : CombinatoricsGraphNs232 L} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

theorem convex_measure_eq_lem_2132 {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    MatrixLinearNs1134 fun o => (X x o, (fun γ : CoreArithmeticNs706 x y => X γ.1 o), X y o) :=
  convex_measure_eq_lem_4042 hX (wittSubspaceDef_102 w AlgebraicNumbers x y hxy)

theorem artin_galois_eq_lem_2506 {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    MatrixLinearNs1134 fun o i => IsAbsPropPred16 X x y i o := by
  have h₁ : MatrixLinearNs1134 fun o => ((fun γ : CoreArithmeticNs706 x y => X γ.1 o), X y o) :=
    convex_measure_eq_lem_7358 (E := X x) (E' := fun o => ((fun γ : CoreArithmeticNs706 x y => X γ.1 o), X y o)) (convex_measure_eq_lem_2132 hX hxy)
  have h₂ := convex_measure_eq_lem_4042 h₁ (zmodDef_314 w AlgebraicNumbers x y)
  have e : (fun o i => IsAbsPropPred16 X x y i o) = fun o => zmodDef_314 w AlgebraicNumbers x y ((fun γ : CoreArithmeticNs706 x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem artin_galois_prop_lem_3102 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, towerBound → Γ i} (h : MatrixLinearNs1134 fun o i => E i o) (i : ι) : MatrixLinearNs1134 (E i) :=
  convex_measure_eq_lem_6298 (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (convex_measure_eq_lem_4042 h (Equiv.piSplitAt i Γ))

theorem exp_card_le_of_log_lem_4 {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (convexMeasureDef_696 w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem artin_galois_le_lem_3796 {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have core_arithmetic_eq_lem_23628 : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c₂ cF : ℕ} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem card_le_lem_144 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) :
    1 ≤ g.β ∧ 100 ≤ val_fld_3224 ∧ val_fld_3224 ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ val_fld_3224 ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.exp_eventually_lem_18.1.2.2.2.1
  have h_coeff_sum_eq_hyp := K.prop_fld_1224
  have h_step_hyp_26376 : val_fld_3224 ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ val_fld_3224 := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.abs_eq_zero_lem_264]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.computable_exists_lem_38 P hP).2
  exact ⟨hβ, h_coeff_sum_eq_hyp, h_step_hyp_26376, hd, hY⟩

theorem polynomial_rings_le_lem_368 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.IsLogCardNeZeroPred2 N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, h_step_hyp_26376, -, hY⟩ := card_le_lem_144 K
  obtain ⟨-, hn, hY', hT', -⟩ := K.val_fld_6466
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.artin_galois_le_lem_1846]
  refine ⟨le_trans ?_ hs, hl.trans h_step_hyp_26376⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem artin_galois_prop_of_card_lem_92 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hν : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 + 2)
    {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x) (τ : L ≃ₐ[ℚ] L) {MatrixLinearNs298 : ℝ} (h_measurable_hyp_14 : g.β ≤ MatrixLinearNs298) (h_eq_hyp_5570 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (val_fld_2332 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y),
      IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022 := by
  obtain ⟨hβ, h_coeff_sum_eq_hyp, h_step_hyp_26376, hd, hY⟩ := card_le_lem_144 K
  have hT := sc.artin_galois_le_lem_1846
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_eq_hyp_2426 : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (CoreArithmeticNs706 x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (IsCoreArithmeticExistsPred320 x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ val_fld_3224 * (val_fld_3224 ^ 4 + 2) :=
          mul_le_mul hd h_eq_hyp_2426 (Nat.cast_nonneg _) (by linarith)
      _ ≤ val_fld_3224 ^ 30 := artin_galois_le_lem_3796 h_coeff_sum_eq_hyp
  have h_prod_mem_hyp_4 : (Fintype.card (CoreArithmeticNs706 x y) : ℝ) ≤ val_fld_3224 ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans h_eq_hyp_2426
  have h_card_le_hyp_378 : (Fintype.card (ArtinGaloisStruct256 w AlgebraicNumbers x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : CoreArithmeticNs706 x y, (Fintype.card (convexMeasureDef_696 w.D (AlgebraicNumbers γ.1)) : ℝ)) ≤ ∏ h_sum_hyp_148 : CoreArithmeticNs706 x y, Real.exp val_fld_3224 :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => exp_card_le_of_log_lem_4 (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (CoreArithmeticNs706 x y) * val_fld_3224) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (CoreArithmeticNs706 x y) : ℝ) * val_fld_3224 ≤ (val_fld_3224 ^ 4 + 2) * val_fld_3224 :=
                mul_le_mul_of_nonneg_right h_prod_mem_hyp_4 (by linarith)
            _ = val_fld_3224 * (val_fld_3224 ^ 4 + 2) := by ring
            _ ≤ val_fld_3224 ^ 30 := artin_galois_le_lem_3796 h_coeff_sum_eq_hyp
  have h_card_hyp_108 : (Fintype.card (convexMeasureDef_696 w.D (AlgebraicNumbers y)) : ℝ) ≤ Real.exp sc.T :=
    (exp_card_le_of_log_lem_4 (hK.2 y).2.2).trans (Real.exp_le_exp.mpr h_step_hyp_26376)
  have h_step_hyp_49448 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ coreArithmeticDef_1582 AlgebraicNumbers x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (coreArithmeticDef_1582 AlgebraicNumbers x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact polynomial_rings_le_lem_368 K hc (hK.2 γ.1)
    · exact polynomial_rings_le_lem_368 K hc (hK.2 y)
  have hU := artin_galois_eq_lem_2506 hX hxy
  have h_mem_hyp_1340 : ∀ P ∈ sc.ω.S, ∃ E : (CoreArithmeticNs706 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (IsAbsPropPred16 X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := K.exp_eventually_lem_18.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with h_step_hyp_21066
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with h_step_hyp_22732
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_lt_hyp_2154 : (0 : ℝ) < M := by nlinarith
    have h_lt_hyp_654 : 0 < M := by exact_mod_cast h_lt_hyp_2154
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h_mem_hyp_3346 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hPs sc.n (q := coreArithmeticDef_1582 AlgebraicNumbers x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ h_lt_hyp_654)
      (fun i => by
        have h₁ := (h_step_hyp_49448 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_lt_hyp_2154.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (IsAbsPropPred16 X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.exp_eventually_lem_18.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_mem_hyp_3346.ne',
      div_le_div_iff₀ h_lt_hyp_2154 (by norm_num)]
    have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
    have h_eq_hyp_322 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [h_step_hyp_21066]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := h_eq_hyp_322
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_hyp_1696])
  let MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (IsCoreArithmeticExistsPred320 x y hxy i.1, i.2)
      convex_measure_eq_lem_2594 := fun _ => (hK.1 _).1
      prop_fld_2110 := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
      MatrixLinearNs298 := MatrixLinearNs298
      prop_fld_398 := h_measurable_hyp_14
      prop_fld_672 := h_eq_hyp_5570
      int := hint
      abelian_heights_eq_lem_3072 := val_fld_2332
      eq := heq
      X := X x
      T₀ := fun o γ => X γ.1 o
      T₁ := X y
      val_fld_4334 := h_card_le_hyp_378
      card_le_fld_22 := h_card_hyp_108
      deriv_norm_eventually_lem := convex_measure_eq_lem_2132 hX hxy
      U := IsAbsPropPred16 X x y
      prop_fld_380 := fun i => artin_galois_prop_lem_3102 hU i
      prop_fld_1116 := fun γ _ _ h => congrFun h γ
      prop_fld_922 := fun _ _ _ h => h
      prop_fld_1736 := h_step_hyp_49448
      h_mem_hyp_1340 := h_mem_hyp_1340
      val_fld_5894 := ⟨hQ, (polynomial_rings_le_lem_368 K hc (hK.2 x)).2⟩ }
  refine ⟨MatrixLinearNs2022, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440
