module

public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.CoreArithmeticNs364CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs364ConvexMeasureLog
public import Proofs.CoreArithmetic.CoreArithmeticNs364CoreArithmeticEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162

namespace CoreArithmeticNs1904

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def absSumDef {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, ZmodLogZmodStruct w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ coreArithmeticDef_154 σ₁ σ₀ → ZmodLogZmodStruct w sc (IsCoreArithmeticEqPred1000 q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [coreArithmeticDef_154])
  | Sum.inr i, _ => ζ' i

theorem sum_mem_lem_1186 (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ coreArithmeticDef_154 σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [coreArithmeticDef_154, Finset.sum_filter, Fintype.sum_sum_type]

theorem core_arithmetic_prop_of_sum_lem_50 (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ coreArithmeticDef_154 σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ coreArithmeticDef_154 σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [coreArithmeticDef_154, Finset.mul_sum]

theorem log_prop_of_card_lem_6 (N : ℕ) (q CoreArithmeticNs3504 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]
    (hle : ∀ i, (CoreArithmeticNs3504 (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (ZmodStruct32 N (coreArithmeticDef_154 σ₁ σ₀) q CoreArithmeticNs3504)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_hyp_53574 : ∀ α, (0 : ℝ) < CoreArithmeticNs3504 α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (CoreArithmeticNs3504 α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (h_step_hyp_53574 _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ coreArithmeticDef_154 σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (CoreArithmeticNs3504 k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ coreArithmeticDef_154 σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [coreArithmeticDef_154] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (h_step_hyp_53574 _).ne']
          have := Real.log_le_log (h_step_hyp_53574 _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [core_arithmetic_prop_of_sum_lem_50 N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem zmod_eq_lem_170 (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inl i, l)))).val = x.val := by
  have hB : IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [IsCompactAbsLePred, coreArithmeticDef_154]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem zmod_eq_of_bij_lem_6 {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => IsCoreArithmeticIffPred66 t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [IsCoreArithmeticIffPred66] using this
  · funext k
    simp [IsCoreArithmeticIffPred66]

theorem core_arithmetic_eq_of_zmod_lem_30 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    zmodAbsZmodDef N q q' (IsCoreArithmeticIffPred66 t p.1 d, p.2) = IsCoreArithmeticIffPred66 (polynomialRingsDef_384 t) (zmodAbsZmodDef N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [IsCompactAbsLePred, coreArithmeticDef_154]
    simp only [zmodAbsZmodDef, IsCoreArithmeticIffPred66, polynomialRingsDef_384, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [zmodAbsZmodDef, IsCoreArithmeticIffPred66, polynomialRingsDef_384]

end CoreArithmeticNs1904

theorem log_le_lem_1382 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, ZmodLogZmodStruct w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : towerBound → ZMod (q' i)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' i).Y X) ^ 2 - sumIntegralDef sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : ConvexMeasureNs1988 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : towerBound → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (MatrixLinearNs1250 S₁ h_step_hyp_30626 : ℝ), ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, sumIntegralDef_12 sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ MatrixLinearNs1250 / 10 ^ 9 →
    ∃ (CoreArithmeticNs3504 : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (CoreArithmeticNs3504 α)) (y' : ConvexMeasureNs1988 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = IsZmodZmodPropPred18 N q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal ∧
      MatrixLinearExpansionNs y' (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toConvexMeasureNs1988)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      WittSubspaceNs42 y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + h_step_hyp_30626)
        (D - N * ∑ i : σ₀, sumIntegralDef_12 sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log MatrixLinearNs1250)
        (o + 2 / sc.T + 2 * h_step_hyp_30626) ∧
      (∀ CoreArithmeticNs3798 Λ em : ℝ, TensorLiouvilleNs16 y CoreArithmeticNs3798 Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ CoreArithmeticNs3798 →
        TensorLiouvilleNs16 y' CoreArithmeticNs3798 (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : ConvexMeasureNs1988 w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le IsZmodZmodPropPred14 ξ y δ → Le IsZmodZmodEqPred20 ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : ConvexMeasureNs1988 w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (IsCoreArithmeticIffPred66 (polynomialRingsDef_384 t)) y ζ δ → Le (IsCoreArithmeticIffPred66 t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := log_le_lem_834 hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_step_hyp_10188 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M h_dvd_hyp_212 h_le_hyp_3986 h_step_hyp_23306 q' _ h_step_hyp_36210 h_step_hyp_25678 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_step_hyp_27566 h_le_hyp_1724 h_eq_hyp_5558 hε0 prop_fld_734 MatrixLinearNs1250 S₁ h_step_hyp_30626 hr hS₁ h_mem_hyp_3552 h_step_hyp_39036
  obtain ⟨CoreArithmeticNs3504, h_le_hyp_12796, -, h_le_hyp_14392, -, prod_prop_lem⟩ := hc w hw sc g S z h_step_hyp_10188 (σ₁ ⊕ σ₀) N a q Ω hF J M h_dvd_hyp_212 h_le_hyp_3986 h_step_hyp_23306
    (coreArithmeticDef_154 σ₁ σ₀) (IsCoreArithmeticEqPred1000 q q')
    (by
      rintro (i | i) hi
      · simp [coreArithmeticDef_154] at hi
      · simpa [IsCoreArithmeticEqPred1000] using h_step_hyp_36210 i)
    (by
      rintro (i | i) hi
      · simp [coreArithmeticDef_154] at hi
      · simpa [IsCoreArithmeticEqPred1000] using h_step_hyp_25678 i)
    (CoreArithmeticNs1904.absSumDef ζ')
    (by
      rintro (i | i) hi X hX
      · simp [coreArithmeticDef_154] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 h_step_hyp_27566 h_le_hyp_1724 h_eq_hyp_5558 hε0 prop_fld_734
  have hS0 : 0 ≤ S := by linarith [h_step_hyp_10188.prop_fld_696, h_step_hyp_10188.core_arithmetic_le_lem_4808]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have h_sum_hyp_326 : ∑ α ∈ coreArithmeticDef_154 σ₁ σ₀, sumIntegralDef_12 sc.n (a α) *
        (Real.log (q α) - Real.log (IsCoreArithmeticEqPred1000 q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, sumIntegralDef_12 sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    CoreArithmeticNs1904.sum_mem_lem_1186 _
  refine ⟨CoreArithmeticNs3504, h_le_hyp_12796, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have val_fld_4070 : MatrixLinearExpansionNs (IsZmodZmodPropPred46 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y (S ^ 10).toNNReal) _ _ :=
      fun Z IsConvexMeasureExistsPred82 => (prod_prop_lem Z IsConvexMeasureExistsPred82).1
    have h1 := MatrixLinearExpansionNs.push (MatrixLinearExpansionNs.tensorLiouvilleDef_10 (zmod_eq_lem_136 N q q') val_fld_4070) X hX
    have h2 := CoreArithmeticNs364.core_arithmetic_eq_of_zmod_lem_164 N q q'
      (fun k => (CoreArithmeticNs1904.absSumDef ζ' k.1.1 k.2).toConvexMeasureNs1988) (fun α => (J α).toConvexMeasureNs1988) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have h_step_hyp_14068 : WittSubspaceNs42 (IsZmodZmodPropPred46 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y (S ^ 10).toNNReal) _ _ _ :=
      fun Z IsConvexMeasureExistsPred82 => (prod_prop_lem Z IsConvexMeasureExistsPred82).2
    rw [h_sum_hyp_326] at h_step_hyp_14068
    exact log_prop_lem_2 hr hS₁ h_step_hyp_39036 (convex_measure_prop_lem_496 (zmod_eq_lem_136 N q q') h_step_hyp_14068)
  · intro CoreArithmeticNs3798 Λ em hm h_step_hyp_57186
    have hle : ∀ i, (CoreArithmeticNs3504 (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := h_le_hyp_14392 (Sum.inr i) (by simp [coreArithmeticDef_154])
      have h1 : (1 : ℝ) ≤ ((IsCoreArithmeticEqPred1000 q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ h_mem_hyp_3552
      have h0 : (0 : ℝ) ≤ CoreArithmeticNs3504 (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (CoreArithmeticNs1904.log_prop_of_card_lem_6 N q CoreArithmeticNs3504 hle).trans h_step_hyp_57186
    have h := convex_measure_eq_lem_7058 (convex_measure_prop_lem_1650 (zmod_eq_lem_136 N q q')
      (CoreArithmeticNs364.convex_measure_prop_of_log_card_lem_56 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := convex_measure_eq_lem_6596
      (CoreArithmeticNs364.core_arithmetic_prop_of_zmod_lem_74 N q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal ξ δ h) (zmod_eq_lem_136 N q q')
    refine convex_measure_prop_lem_1648 (h_step_hyp_41042 := IsZmodZmodEqPred20) (fun B p => ?_) h1
    funext k
    simp only [IsZmodZmodPropPred14, IsZmodZmodEqPred20, zmodAbsZmodDef]
    rw [CoreArithmeticNs1904.zmod_eq_lem_170]
  · intro Δ _ ζ t δ h
    have h1 := convex_measure_prop_of_zmod_lem_224 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y (S ^ 10).toNNReal ζ (polynomialRingsDef_384 t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [coreArithmeticDef_154] at hk
        · rfl) δ h
    have hb := CoreArithmeticNs1904.zmod_eq_of_bij_lem_6 (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := ConvexMeasureNs194.convex_measure_prop_of_bij_lem_8 h1 (zmod_eq_lem_136 N q q')
      (act' := fun p d => (IsCoreArithmeticIffPred66 t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (CoreArithmeticNs1904.core_arithmetic_eq_of_zmod_lem_30 t)
    exact convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := IsCoreArithmeticIffPred66 t) hb (fun p d => rfl) h2

end ArtinDedekindLSeries.CutOutInWeight
