module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixDetNe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.ArtinGaloisNs2490
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem exp_le_lem_472 (g : CoreArithmeticNs2422) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.val_fld_6058.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.val_fld_5168.le

theorem disjoint_prop_lem_24 (g : CoreArithmeticNs2422) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.absDef_114 i) (g.absDef_114 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exp_le_lem_472 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exp_le_lem_472 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem core_arithmetic_eq_lem_10122 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k : ℕ) {i : ℕ}
    (h_step_hyp_53404 : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) (m : ℕ) :
    sumDef_524 g S hi s P MatrixLinearNs298 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal := by
  unfold sumDef_524
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ coeff_ne_zero_of_val_lem
    have hn : μ ∉ g.absDef_114 i' := fun h' => Set.disjoint_left.1 (disjoint_prop_lem_24 g coeff_ne_zero_of_val_lem) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 h_step_hyp_53404) h

theorem core_arithmetic_eq_zero_lem_182 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) (m : ℕ) : sumDef_524 g S hi s P MatrixLinearNs298 k m μ = 0 := by
  unfold sumDef_524
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem core_arithmetic_le_lem_212 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ matrix_det_ne_zero_lem_72 g S hi s P i := by
  unfold matrix_det_ne_zero_lem_72
  split_ifs
  · exact le_min (mul_nonneg g.val_fld_5168.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem core_arithmetic_le_lem_1972 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) {MatrixLinearNs298 : ℝ} (hs : 0 ≤ s)
    (h_measurable_hyp_14 : 0 < MatrixLinearNs298) (m : ℕ) (μ : ℝ) :
    sumDef_524 g S hi s P MatrixLinearNs298 1 m μ ≤ sumDef_524 g S hi s P MatrixLinearNs298 0 m μ ∧
      sumDef_524 g S hi s P MatrixLinearNs298 0 (m + 1) μ ≤ sumDef_524 g S hi s P MatrixLinearNs298 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, h_step_hyp_53404, h_step_hyp_31552⟩ := hμ
    rw [core_arithmetic_eq_lem_10122 g S hi s P MatrixLinearNs298 1 h_step_hyp_53404 h_step_hyp_31552 m, core_arithmetic_eq_lem_10122 g S hi s P MatrixLinearNs298 0 h_step_hyp_53404 h_step_hyp_31552 m,
      core_arithmetic_eq_lem_10122 g S hi s P MatrixLinearNs298 0 h_step_hyp_53404 h_step_hyp_31552 (m + 1)]
    have hq : 0 ≤ matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298 := div_nonneg (core_arithmetic_le_lem_212 g S hi P i hs) h_measurable_hyp_14.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [core_arithmetic_eq_zero_lem_182 g S hi s P MatrixLinearNs298 _ hμ, le_refl, and_self]

theorem core_arithmetic_eq_lem_12042 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [c.convex_measure_eq_zero_lem_332]
  | cons x l ih => simp [c.convex_measure_eq_lem_510, ih]

theorem core_arithmetic_eq_zero_lem_920 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem core_arithmetic_eq_of_prime_zmod_lem_10 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, ConvexMeasureNs1910 n (a k)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω k => E k ω) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun t => w.cone_2 P n (a (e t)) (E (e t))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => w.cone_2 P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.cone_2 P n (a k) (E k) = (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [CombinatoricsGraphNs232.cone_2, hP]
    simp only [hc]
    rw [← core_arithmetic_eq_lem_12042, ← core_arithmetic_eq_lem_12042]
    congr 1
    obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := (w.sys P hP).convex_measure_eq_zero_of_zmod_lem_32 hE
    have hu : ∀ k, primeZmodDef_20 (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.abs_mem_lem_258 _ (ha k))
    rw [← Finset.map_univ_equiv e, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_57356 e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.cone_2 P n (a k) (E k) = 0 := by
      intro k
      simp [CombinatoricsGraphNs232.cone_2, hP]
    rw [core_arithmetic_eq_zero_lem_920 _ (fun t => hc (e t)), core_arithmetic_eq_zero_lem_920 _ hc]

theorem artin_galois_eq_lem_8314 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, ConvexMeasureNs1910 sc.n (a k))
    {V : σ → towerBound → ℤ} {x : w.A.M.F} (h : w.ArtinGaloisNs2986 sc a V x) :
    w.ArtinGaloisNs2986 sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E h_step_hyp_57612 h_eq_hyp_6414
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω k => E (e.symm k) ω := MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem h_step_hyp_57612 e.symm.injective
  have hp' : ∀ k, card_abs_prod_le_lem (fun ω => E (e.symm k) ω ≠ matrixLinearDef_666 _ (V k) ω) ≤ sc.τ := by
    intro k
    have := h_eq_hyp_6414 (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) h_exp_le_hyp_114 hp'
  have hb := core_arithmetic_eq_of_prime_zmod_lem_10 w P sc.n e ha h_exp_le_hyp_114
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem artin_galois_ne_of_card_lem {val_fld_1148 mvpolyPolyMvpolyDef_40 : ℕ} [NeZero val_fld_1148] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod val_fld_1148} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * mvpolyPolyMvpolyDef_40 ≤ τ * val_fld_1148) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148)) ω ≠ core_arithmetic_iff_lem_206 X ω + (-(P : ℤ)) * core_arithmetic_iff_lem_206 Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * core_arithmetic_iff_lem_206 Y ω) :=
    hXY.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * core_arithmetic_iff_lem_206 Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * mvpolyPolyMvpolyDef_40 := by
    intro ω
    have core_arithmetic_eq_lem_15176 : ((Y ω).val : ℝ) < mvpolyPolyMvpolyDef_40 := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [core_arithmetic_iff_lem_206]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176.le (Nat.cast_nonneg _)
  have hw := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 hX hi hm
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 X (fun ω => -(P : ℤ) * core_arithmetic_iff_lem_206 Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148) := by
    funext ω
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    push_cast
    ring
  rw [h_coeff_eq_hyp_48] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < val_fld_1148 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne val_fld_1148)
  rw [div_le_iff₀ hq]
  linarith

def IsAbsZmodMemPred {σ : Type} (val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim val_fld_1148 mvpolyPolyMvpolyDef_40

def absDef_434 {σ : Type} [DecidableEq σ] {val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, towerBound → ZMod (val_fld_1148 α))
    (IsArtinGaloisLtPred22 : ∀ α, towerBound → ZMod (mvpolyPolyMvpolyDef_40 α)) : ∀ k : σ ⊕ σ, towerBound → ZMod (IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (IsArtinGaloisLtPred22 β ω).val : ℕ) : ZMod (val_fld_1148 β))) else U β
  | .inr β => IsArtinGaloisLtPred22 β

def coreArithmeticDef_1228 {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end AnalyticZeroFree.ArtinGaloisNs2490
