module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticZmodPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_286 (a : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ n)) :
    primeZmodDef_20 S n a E = primeZmodDef_20 S n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) E := by
  have h : ∀ m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold primeZmodDef_20
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem convex_measure_lt_lem_114 (f : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs <;> rfl

private abbrev CoreArithmeticNs706 (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem core_arithmetic_eq_of_zmod_lem_252 (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : towerBound → σ → ZMod (p ^ n)}
    (hG : MatrixLinearNs1134 G) :
    ideal_mem_of_mvpoly_poly_lem S n A G = (primeZmodDef_20 S n (A α) (fun ω => G ω α) ⊞₂ primeZmodDef_20 S n (A γ) (fun ω => G ω γ)) ⊞₂
      ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun β ω => G ω β) hG
  have hu : ∀ β, primeZmodDef_20 S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (abs_mem_lem_258 S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : CoreArithmeticNs706 α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have h_le_hyp_3662 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : CoreArithmeticNs706 α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : CoreArithmeticNs706 α γ ↪ σ)) := by
    simp [hαγ]
  simp only [ideal_mem_of_mvpoly_poly_lem]
  rw [huniv, convex_measure_eq_lem_5106 h_step_hyp_57356 hnα (fun i _ => hu i), convex_measure_eq_lem_5106 h_step_hyp_57356 h_le_hyp_3662 (fun i _ => hu i),
    h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun i _ => hu _), ← h_step_hyp_57356.convex_measure_eq_lem_18 (hu α) (hu γ) (h_step_hyp_57356.core_arithmetic_mem_lem_430 fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem convex_measure_eq_lem_2132 (hF : MatrixLinearNs1134 F) {α γ : σ} (hαγ : α ≠ γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (β : CoreArithmeticNs706 α γ) => F ω β) (mvpoly_poly_eq_lem_28 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (CoreArithmeticNs706 α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (convex_measure_prop_of_surj_lem_8 f hs)

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_582 (hF : MatrixLinearNs1134 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hF e

omit [W.IsDense] in
private theorem artin_galois_prop_of_inj_lem_54 {Δ : Type} {Z : towerBound → Δ} (hF : MatrixLinearNs1134 F) (IsConvexMeasureExistsPred82 : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (mvpoly_poly_eq_lem_28 (fun ω => F ω α) (fun ω => F ω γ)) (mvpoly_poly_eq_lem_28 Z (fun ω (β : CoreArithmeticNs706 α γ) => F ω β)) := by
  have h' := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_2132 hF hαγ)).2.2
  have h : Indep Z (mvpoly_poly_eq_lem_28 (fun ω (β : CoreArithmeticNs706 α γ) => F ω β) (mvpoly_poly_eq_lem_28 (fun ω => F ω α) (fun ω => F ω γ))) :=
    IsConvexMeasureExistsPred82.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [mvpoly_poly_eq_lem_28, e])
  exact (Indep.convex_measure_eq_lem_18 h h').1.symm

private theorem zmod_eq_lem_750 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, ConvexMeasureNs1910 n (B β)) (hF : MatrixLinearNs1134 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    ideal_mem_of_mvpoly_poly_lem S n B (fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      zmodDef_164 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [core_arithmetic_eq_of_zmod_lem_252 S hB hαγ (convex_measure_eq_of_zmod_lem_582 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : CoreArithmeticNs706 α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : CoreArithmeticNs706 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_362 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : towerBound → σ → ZMod (p ^ n)) :
    ideal_mem_of_mvpoly_poly_lem S n (Function.update (Function.update A α a') γ c') G =
      ideal_mem_of_mvpoly_poly_lem S n (Function.update (Function.update A α (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m))) γ
        (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m))) G := by
  unfold ideal_mem_of_mvpoly_poly_lem
  congr 1
  funext β
  rw [convex_measure_eq_of_zmod_lem_286 S, convex_measure_eq_of_zmod_lem_286 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [convex_measure_lt_lem_114]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, convex_measure_lt_lem_114]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem convex_measure_eq_lem_2256 (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : ConvexMeasureNs1910 n fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m)) (hc' : ConvexMeasureNs1910 n fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) (β : σ) :
    ConvexMeasureNs1910 n (Function.update (Function.update A α (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m))) γ
      (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem convex_measure_eq_lem_5236 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Function.update (Function.update A α (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m))) γ
      (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) β i) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [convex_measure_lt_lem_114]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, convex_measure_lt_lem_114]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem zmod_eq_lem_412 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : ℤ) :
    zmodDef_164 S n a c E₁ E₂ (CoreArithmeticNs2200.coreArithmeticDef_22 p v) =
      primeZmodDef_20 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ := by
  rw [zmod_eq_lem_1078 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem zmod_eq_lem_52 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, ConvexMeasureNs1910 n (B β)) (hF : MatrixLinearNs1134 F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    ideal_mem_of_mvpoly_poly_lem S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      ideal_mem_of_mvpoly_poly_lem S n B (fun ω => Function.update (F ω) α
        (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (CoreArithmeticNs2200.coreArithmeticDef_22 p v) ω)) := by
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F ω α) (fun ω => F ω γ)) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (convex_measure_eq_lem_2132 hF hαγ)
  rw [zmod_eq_lem_750 S hB hF hαγ, core_arithmetic_eq_of_zmod_lem_252 S hB hαγ (convex_measure_eq_of_zmod_lem_582 hF hαγ _),
    zmod_eq_lem_412 S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : CoreArithmeticNs706 α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : CoreArithmeticNs706 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem convex_measure_prop_of_card_zmod_lem_18 (hW : IsConvexMeasureIffPred8) (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : MatrixLinearNs1134 F) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : ZMod p) :
    zmodDef_6 p N (fun v => ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • ideal_mem_of_mvpoly_poly_lem S n (Function.update (Function.update A α (A α - IsCardLePred66 N.card (A α) (A γ))) γ (A γ + IsCardLePred66 N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ zmodDef_6 p N y s := by
  have hu := convex_measure_eq_lem_2132 hF hαγ
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F ω α) (fun ω => F ω γ)) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hu
  have h_step_hyp_39358 : MatrixLinearNs1134 fun ω (β : CoreArithmeticNs706 α γ) => F ω β := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu
  have hind := artin_galois_prop_of_inj_lem_54 hF IsConvexMeasureExistsPred82 hαγ
  have h_lin_indep_hyp_70 : Indep (fun ω (β : CoreArithmeticNs706 α γ) => F ω β) Z :=
    IsConvexMeasureExistsPred82.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have h_step_hyp_28524 : ∀ β : CoreArithmeticNs706 α γ, ConvexMeasureNs1910 n (A β) := fun β => hA β
  have h_mem_hyp_1210 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => A β) fun ω β => F ω β) := (convex_measure_eq_lem_2708 S h_step_hyp_28524).coreArithmeticDef_824 _ h_step_hyp_39358
  have h_poly_hyp_88 : ConvexMeasureConeNs2 (fun ω (β : CoreArithmeticNs706 α γ) => F ω β) (ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => A β) fun ω β => F ω β) :=
    convex_measure_eq_lem_2588 S h_step_hyp_28524 h_step_hyp_39358
  have h_eq_hyp_5786 := h_poly_hyp_88.mono (CombinatoricsGraphNs104.inj_eq_lem_156 Z (fun ω (β : CoreArithmeticNs706 α γ) => F ω β))
  have hyf : ∀ v ∈ N, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z fun ω (β : CoreArithmeticNs706 α γ) => F ω β) (y v) :=
    fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)
  obtain ⟨ha', hc', -⟩ := card_mem_lem_24 hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      zmodDef_164 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v core_arithmetic_eq_lem_15176
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ core_arithmetic_eq_lem_15176)
    | coe v =>
      rw [zmod_eq_lem_750 S hA hF hαγ v]
      obtain ⟨h_step_hyp_39138, h_fin_place_prod_eq_hyp_2⟩ := CoreArithmeticNs2430.convex_measure_prop_of_zmod_lem_274 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (convex_measure_eq_lem_3186 hind h_step_hyp_39138 h_fin_place_prod_eq_hyp_2 h_eq_hyp_5786 (hyf _ core_arithmetic_eq_lem_15176)).2.symm
  have hc := convex_measure_prop_of_card_zmod_lem_4 S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (ideal_mem_of_mvpoly_poly_lem S n (fun β : CoreArithmeticNs706 α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs1308.convex_measure_eq_lem_178 h_eq_hyp_5786 (hyf v core_arithmetic_eq_lem_15176)) (s : OnePoint (ZMod p))
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_7684 N _ hL, hc, card_eq_of_zmod_lem_20 N h_lin_indep_hyp_70 h_mem_hyp_1210 h_poly_hyp_88 hy]
  have hX' : zmodDef_164 S n (A α - IsCardLePred66 N.card (A α) (A γ)) (A γ + IsCardLePred66 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      zmodDef_164 S n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α m - IsCardLePred66 N.card (A α) (A γ) m))
        (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A γ m + IsCardLePred66 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold zmodDef_164 convexMeasureDef_462
    rw [convex_measure_eq_of_zmod_lem_286 S (A α - _), convex_measure_eq_of_zmod_lem_286 S (A γ + _)]
    rfl
  obtain ⟨h_le_hyp_14086, h_step_hyp_1846⟩ := CoreArithmeticNs2430.convex_measure_prop_of_zmod_lem_274 S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (convex_measure_eq_lem_3186 hind (h_le_hyp_14086.smul _) (ConvexMeasureNs1308.convex_measure_eq_lem_7566 h_step_hyp_1846 _) (ConvexMeasureNs1308.convex_measure_eq_lem_7566 h_eq_hyp_5786 _)
    (CoreArithmeticNs74.core_arithmetic_prop_of_zmod_lem_40 hyf _)).2, ← convex_measure_eq_lem_5054, convex_measure_eq_of_zmod_lem_362 S hαγ]
  have hB : ∀ β, ConvexMeasureNs1910 n (Function.update (Function.update A α
      (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A α - IsCardLePred66 N.card (A α) (A γ)) m))) γ
      (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A γ + IsCardLePred66 N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [zmod_eq_lem_750 S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem convex_measure_prop_of_card_zmod_lem_24 (hW : IsConvexMeasureIffPred8) (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : MatrixLinearNs1134 F) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : ZMod p) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, matrixMatrixDef_4 p n ((Function.update (Function.update A α (A α - IsCardLePred66 N.card (A α) (A γ))) γ (A γ + IsCardLePred66 N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - IsCardLePred66 N.card (A α) (A γ))) γ (A γ + IsCardLePred66 N.card (A α) (A γ))) β) + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := card_mem_lem_24 hW (hA α) (hA γ) hac hk hd
  have hB := convex_measure_eq_lem_2256 (a' := A α - IsCardLePred66 N.card (A α) (A γ))
    (c' := A γ + IsCardLePred66 N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : MatrixLinearNs1134 fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    convex_measure_eq_of_zmod_lem_582 hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    IsConvexMeasureExistsPred82.mono (fun ω ω' e => by simp only [absZmodDef_14, e]) (fun _ _ e => e)
  rw [convex_measure_prop_of_card_zmod_lem_18 S hW hA hαγ hac hk hd hN hF IsConvexMeasureExistsPred82 hy s, convex_measure_eq_of_zmod_lem_362 S hαγ]
  have h0 := convex_measure_eq_zero_lem_192 hi (((convex_measure_eq_lem_2708 S hB).coreArithmeticDef_824 _ hU).smul (N.card : ℝ≥0)) (ConvexMeasureNs1308.convex_measure_eq_lem_7566 (convex_measure_eq_lem_2588 S hB hU) _)
    (CoreArithmeticNs74.core_arithmetic_prop_of_zmod_lem_40 hy (s : OnePoint (ZMod p)))
  rw [convex_measure_le_lem_3988, h0, convex_measure_eq_lem_6884, mul_pow, ← CoreArithmeticNs2430.zmod_eq_lem_516, sum_eq_lem_664 S hB hB hU]
  simp only [matrixMatrixDef_4, convex_measure_eq_lem_5236 hαγ, NNReal.coe_natCast]
  ring

end AnalyticZeroFree.Cone
