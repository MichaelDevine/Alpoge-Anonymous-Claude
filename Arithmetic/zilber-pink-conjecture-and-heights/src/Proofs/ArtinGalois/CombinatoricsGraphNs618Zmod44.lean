module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart35

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CombinatoricsGraphNs232

theorem zmod_prop_lem_44 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, ConvexMeasureNs1910 sc.n (a i)) {V : ν → towerBound → 𝓞 L} {x : w.W.M.F}
    (hx : w.ArtinGaloisNs2986 sc a V x) {MatrixLinearNs298 : ℝ} (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298) :
    (MatrixLinearNs298.toNNReal • x).integrable_integral_eq_of_tendsto_lem = 0 ∧ w.ConvexMeasureNs14 (MatrixLinearNs298.toNNReal • x) (MatrixLinearNs298 * sc.G) (MatrixLinearNs298 * sc.G) (MatrixLinearNs298 * sc.e) ∧
      sc.ω.ConvexMeasureNs2124 (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), w.IsPrimeZmodPropPred2 P sc.n sc.τ E V →
          dist (w.zmodZmodDef P (MatrixLinearNs298.toNNReal • x))
            (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n ((MatrixLinearNs298.toNNReal • a) i) (E i)) ≤ MatrixLinearNs298 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_eq_hyp_8354, ⟨y, hy, hdy⟩, h_step_hyp_56812⟩ := hx
  have hc : ((MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14
  refine ⟨?_, ⟨MatrixLinearNs298.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [FilteredRingGrading.integral_le_lem_12, h_eq_hyp_8354, mul_zero]
  · have h := hy.smul MatrixLinearNs298.toNNReal
    rwa [hc] at h
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hc]
    exact mul_le_mul_of_nonneg_left hdy h_measurable_hyp_14
  · unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h_step_hyp_56812 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_step_hyp_56812
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP.1
    have hU : MatrixLinearNs1134 fun o i => E i o := by convert hE.1
    have hm := AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_190 w.combinatoricsGraphDef_32 P h7 ha MatrixLinearNs298.toNNReal hU
    have key : dist (w.zmodZmodDef P (MatrixLinearNs298.toNNReal • x)) (AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem w.combinatoricsGraphDef_32 P sc.n (MatrixLinearNs298.toNNReal • a) E) ≤ MatrixLinearNs298 * sc.e := by
      rw [hm, CombinatoricsGraphNs232.matrix_linear_eq_lem_886]
      refine (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) h_measurable_hyp_14
    exact key

theorem zmod_prop_lem_14 {w : CombinatoricsGraphNs232 L} {c : ℕ} (hc : 2 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (hω : w.ArtinGaloisNs846 sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
    {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E MatrixLinearNs2022.V := by
  classical
  rcases MatrixLinearNs2022 with ⟨j, τS, hcard, a, hst, hon, hle, MatrixLinearNs298, h_step_hyp_18100, h_eq_hyp_6572, hint, val_fld_2332, h_step_hyp_32900, X, T₀, T₁, hc₀, hc₁,
    h_le_hyp_470, U, h_eq_hyp_734, hU₀, hU₁, hQb, h_mem_hyp_1340, hN⟩
  have h_eq_hyp_3440 := hN.1
  intro P hP
  have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := h_mem_hyp_1340 P hP
  have h_step_hyp_19532 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 T₀ T₁)) := h_le_hyp_470
  have IsConvexMeasureExistsPred82 : Loc (mvpoly_poly_eq_lem_28 T₀ T₁) := (MatrixLinearNs1134.snd h_step_hyp_19532).1
  have hX : MatrixLinearNs1134 X := MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_19532
  have hXZ : Indep X (mvpoly_poly_eq_lem_28 T₀ T₁) := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_19532
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      IsConvexMeasureEqPred184 (fun o => w.matrix_linear_exists_lem_470 P sc.n (i.2 • w.artinGaloisDef_1058 1 (U i.1) o)) (mvpoly_poly_eq_lem_28 T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (U (.inl a) o)) = w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (U (.inr b) o)) = w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have h_eq_hyp_7030 := h_card_lt_hyp.1
  obtain ⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, -⟩ := h_eq_hyp_7030
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_4194 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_12984 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_hyp_3552 (by omega)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have h_eq_hyp_1940 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, h_log_le_hyp_894⟩ := hQb (.inr j)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ (AlgebraicNumbers (.inr j) : ℝ) := by positivity
  have h_le_hyp_4876 : (AlgebraicNumbers (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_604 h_mem_hyp_1064) h_eq_hyp_3440
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgebraicNumbers (.inr j) := hQ
  have h_le_hyp_10276 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_mem_hyp_3552
        _ ≤ AlgebraicNumbers (.inr j) := hPQ
        _ ≤ N := h_le_hyp_4876
    exact_mod_cast this
  obtain ⟨E', h_step_hyp_49948, h_step_hyp_11658, h_step_hyp_26978⟩ := zmod_eq_of_bij_lem_10 IsConvexMeasureExistsPred82 hm (w.matrix_linear_eq_of_mvpoly_poly_lem 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.prime_zmod_mem_fld P h_step_hyp_36616 sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.bij_eq_of_prime_lem h_step_hyp_36616 sc.n) hX hXZ hV (by convert h_step_hyp_57612)
  have hQe : Real.exp 1 ≤ (AlgebraicNumbers (.inr j) : ℝ) := by
    have h_eq_hyp_1590 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := h_eq_hyp_1590
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
      _ ≤ (g.β * sc.T) ^ c := h_le_hyp_12984
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left h_le_hyp_10276 h_eq_hyp_1940
      _ ≤ AlgebraicNumbers (.inr j) := hPQ
  have h_log_hyp_282 : (1 : ℝ) ≤ Real.log (AlgebraicNumbers (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbers (.inr j)) := mul_le_mul_of_nonneg_left h_log_hyp_282 core_arithmetic_exists_lem_828
      _ ≤ sc.T := h_log_le_hyp_894
  have h_le_hyp_1950 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have h_lt_hyp_2036 : (0 : ℝ) < g.β := g.val_fld_5168
  have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul h_le_hyp_12984 (by linarith) (by norm_num) h_le_hyp_10276
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := h_eq_hyp_3440
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ h_le_hyp_1950]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg core_arithmetic_exists_lem_828 h_ne_zero_hyp_1918))
          (by linarith [sc.core_arithmetic_lt_lem_244])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.matrix_linear_exists_lem_470 P sc.n z = w.prime_zmod_mem_fld P h_step_hyp_36616 sc.n z := by
    intro z
    unfold CombinatoricsGraphNs232.matrix_linear_exists_lem_470
    rw [dif_pos h_step_hyp_36616]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_49948
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ⟨τ', ?_⟩) (h_step_hyp_26978.trans h_sum_hyp_8)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (h_step_hyp_11658 (γ, τ')).trans (h_le_hyp_11748 γ τ')

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
