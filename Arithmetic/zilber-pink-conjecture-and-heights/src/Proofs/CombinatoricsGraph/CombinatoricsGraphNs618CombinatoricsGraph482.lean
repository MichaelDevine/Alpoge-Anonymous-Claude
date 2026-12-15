module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart17
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe786
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphZmod
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs3182
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem combinatorics_graph_prop_lem_482 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z Z') {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) :
    ConvexMeasureConeNs2 Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem convex_measure_eq_lem_1398 {Γ Δ Θ : Type} {A : towerBound → Γ} {B : towerBound → Δ} {C : towerBound → Θ} (h : IsConvexMeasureEqPred184 A B)
    (h' : IsConvexMeasureEqPred184 B C) : IsConvexMeasureEqPred184 A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def combinatoricsGraphDef_236 {G Θ : Type} [Zero G] (e : towerBound → σ₁ → G) (Z₁ : towerBound → Θ) (c : σ₁) : towerBound → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem combinatorics_graph_eq_lem_860 {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : towerBound → σ₁ → G} {Z₁ : towerBound → Θ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (combinatoricsGraphDef_236 e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.ofBijective f hf)
  have hi := (convex_measure_iff_lem_102.1 hu).2.2
  refine Indep.mono hi (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [combinatoricsGraphDef_236, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem combinatorics_graph_eq_lem_3280 {G Θ : Type} [Zero G] (e : towerBound → σ₁ → G) (Z₁ : towerBound → Θ) (c : σ₁) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => e ω c) (combinatoricsGraphDef_236 e Z₁ c)) (mvpoly_poly_eq_lem_28 e Z₁) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 e Z₁) (mvpoly_poly_eq_lem_28 (fun ω => e ω c) (combinatoricsGraphDef_236 e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, combinatoricsGraphDef_236 e Z₁ c ω) = (e ω' c, combinatoricsGraphDef_236 e Z₁ c ω')
    simp only [combinatoricsGraphDef_236, hω.1, hω.2]
  · intro ω ω' hω
    simp only [combinatoricsGraphDef_236, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem combinatorics_graph_prop_of_log_card_lem_16 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod M) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (hV : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, Loc (V (some (.inl a))) ∧ IsConvexMeasureEqPred184 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : CombinatoricsGraphNs150 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (Δ : Type) (Z : towerBound → Δ), (MatrixLinearNs1134 fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : towerBound → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E' (some (.inr b'))) Z') (mvpoly_poly_eq_lem_28 (E' (some (.inr j))) Z) ∧
        IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E' (some (.inr j))) Z) (mvpoly_poly_eq_lem_28 (E' (some (.inr b'))) Z')) ∧
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j))))) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N (IsPrimeExistsPred20 (zmodDef_344 S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert OnePoint.infty N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert OnePoint.infty N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W T₁))) ^ 2 := by
  classical
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith
  set φ := coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with h_step_hyp_7710
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      core_arithmetic_iff_lem_206 X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold mvpolyPolyDef_12 core_arithmetic_iff_lem_206
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_step_hyp_18228, h_step_hyp_15776, h_step_hyp_398, h_le_hyp_8378, h_coeff_eq_hyp_48, hf1, h_le_hyp_1408, -, -⟩ :=
    combinatorics_graph_prop_of_zmod_lem_4 j X T₀ T₁ h_le_hyp_470 V hV h_step_hyp_53970 hV₁ E hE 0 h_eq_hyp_636
  set e : towerBound → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e Z₁) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_le_hyp_8378)
  set IsArtinGaloisMemPred14 : towerBound → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × h_step_hyp_47426 × h_step_hyp_44734 :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_eq_hyp_2662
  have h_step_hyp_9382 : MatrixLinearNs1134 R₁ := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_18228)
  have h_step_hyp_32222 : IsConvexMeasureEqPred184 R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have h_step_hyp_7722 : IsConvexMeasureEqPred184 T₁ IsArtinGaloisMemPred14 := by
    intro ω ω' h; simp only [h_eq_hyp_2662, Prod.mk.injEq] at h; exact h.2.2.2
  have h_step_hyp_27358 : Indep IsArtinGaloisMemPred14 R₁ := Indep.mono h_step_hyp_15776 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_32222
  have hTR : Indep T₁ R₁ := Indep.mono h_step_hyp_15776 h_step_hyp_7722 h_step_hyp_32222
  have h_step_hyp_48232 : Loc T₁ := Loc.convex_measure_eq_lem_7476 h_step_hyp_27358.1 h_step_hyp_7722
  have hfix : ∀ v ∈ N, ConvexMeasureConeNs2 IsArtinGaloisMemPred14 (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j))) v) := by
    intro v core_arithmetic_eq_lem_15176
    induction v using OnePoint.rec with
    | infty => exact absurd core_arithmetic_eq_lem_15176 h_step_hyp_51838
    | coe v0 =>
      show ConvexMeasureConeNs2 IsArtinGaloisMemPred14 (zmodDef_344 S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := core_arithmetic_eq_of_prime_zmod_lem_6 (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine combinatorics_graph_prop_lem_482 ?_ (Cone.convex_measure_eq_lem_2588 S hb hu)
      intro ω ω' h
      simp only [h_eq_hyp_2662, Prod.mk.injEq] at h
      funext α
      simp only [zmodZmodDef_24, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (E'' (some (.inr j))) (combinatoricsGraphDef_236 e Z₁ j)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T₁ R₁) :=
    convex_measure_eq_lem_5488 (convex_measure_eq_lem_1398 (combinatorics_graph_eq_lem_3280 e Z₁ j).1 hf1) (convex_measure_eq_lem_1398 h_le_hyp_1408 (combinatorics_graph_eq_lem_3280 e Z₁ j).2)
  have core_arithmetic_le_lem_1142 : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have h_card_hyp_108 : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have h_log_le_hyp_990 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul h_card_hyp_108 hn core_arithmetic_le_lem_1142 (by linarith)
    nlinarith
  have h_mem_hyp_4030 : H R₁ ≤ T ^ 2 := (log_card_sum_le_lem_20 h_step_hyp_9382.1).trans h_log_le_hyp_990
  have h_step_hyp_57818 : H (mvpoly_poly_eq_lem_28 T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := log_card_sum_le_lem_20 (Loc.mvpoly_poly_eq_lem_28 h_step_hyp_48232 h_step_hyp_9382.1)
    have : Nonempty h_step_hyp_44734 := ⟨T₁ (Classical.arbitrary towerBound)⟩
    have hpos : (0 : ℝ) < Fintype.card h_step_hyp_44734 := by exact_mod_cast Fintype.card_pos
    have h_lt_hyp_1972 : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_lt_hyp_1972.ne'] at h1
    have h2 : Real.log (Fintype.card h_step_hyp_44734) ≤ T := by
      calc Real.log (Fintype.card h_step_hyp_44734) ≤ Real.log (Real.exp T) := Real.log_le_log hpos h_exp_card_le_hyp_4
        _ = T := Real.log_exp T
    nlinarith
  have hu : norm_integral_eq_of_measurable_lem (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T₁ R₁)) ≤ 2 * MatrixLinearNs540 * T := by
    rw [convex_measure_eq_lem_6884]
    have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T₁ R₁)) ≤ 2 * T := by
      have h1 := convex_measure_eq_lem_5852 (W := W) (Loc.mvpoly_poly_eq_lem_28 h_step_hyp_48232 h_step_hyp_9382.1)
      have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T₁ R₁)) := dist_nonneg
    nlinarith
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have val_fld_6406 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have h_eq_hyp_8180 : ∀ (s : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E'' none (some (.inr j)) s α ω ≠
      zmodZmodDef_24 E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using h_coeff_eq_hyp_48 s α
  refine ⟨E'', _, combinatoricsGraphDef_236 e Z₁ j, h_step_hyp_398, combinatorics_graph_eq_lem_860 hC j,
    fun b' _ => ⟨_, combinatoricsGraphDef_236 e Z₁ b', combinatorics_graph_eq_lem_860 hC b',
      convex_measure_eq_lem_1398 (combinatorics_graph_eq_lem_3280 e Z₁ b').1 (combinatorics_graph_eq_lem_3280 e Z₁ j).2,
      convex_measure_eq_lem_1398 (combinatorics_graph_eq_lem_3280 e Z₁ j).1 (combinatorics_graph_eq_lem_3280 e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := core_arithmetic_prop_of_log_card_lem_20 S j b hT hn hcard hb val_fld_3706 h_le_hyp_5542 hτ h_eq_hyp_2388 E E'' hE.1 h_step_hyp_398 h_coeff_eq_hyp_48 N 0
      (by rw [show norm_integral_eq_of_measurable_lem (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n),
        Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          IsPrimeExistsPred20 (zmodDef_344 S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← h_step_hyp_7710] at h1
    have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
    have s1 : MatrixLinearNs540 ^ 2 * T ^ 2 * φ ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left val_fld_6406 hB) hφ
    have witt_subspace_eq_lem_2272 : (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) := by
      ring
    have matrix_linear_eq_lem_9940 : 10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (MatrixLinearNs540 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [matrix_linear_eq_lem_9940]
    linarith
  ·
    rw [h_step_hyp_45158]
    have h2 := core_arithmetic_prop_of_log_card_lem_20 S j b hT hn hcard hb val_fld_3706 h_le_hyp_5542 hτ h_eq_hyp_2388 E'' E h_step_hyp_398 hE.1 h_eq_hyp_8180 (insert OnePoint.infty N)
      _ hu
    rw [← h_step_hyp_7710, Finset.card_insert_of_notMem h_step_hyp_51838] at h2
    have h3 := core_arithmetic_eq_of_zmod_lem_194 h_step_hyp_51838 (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) h_step_hyp_48232 h_step_hyp_9382 h_step_hyp_27358 hTR
      hfix h_step_hyp_7722 hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_mem_hyp_4030 (sq_nonneg _)
        _ ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ + MatrixLinearNs540 ^ 2 * T ^ 2 ≤
        10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
      have h_le_hyp_916 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 core_arithmetic_exists_lem_758) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have matrix_linear_eq_lem_8308 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left val_fld_6406 hB
      have s1 : MatrixLinearNs540 ^ 2 * T ^ 2 * φ ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_le_hyp_916 hA
      have witt_subspace_eq_lem_2272 : (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * φ + MatrixLinearNs540 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) + MatrixLinearNs540 ^ 2 * T ^ 2 := by ring
      have matrix_linear_eq_lem_9940 : 10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (MatrixLinearNs540 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 4 * φ)) := by ring
      have matrix_linear_eq_lem_662 : 2 * (N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (MatrixLinearNs540 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, matrix_linear_eq_lem_9940]
      rw [matrix_linear_eq_lem_662] at s2
      linarith
    push_cast at h2
    linarith

end AnalyticZeroFree.CoreArithmeticNs3182
