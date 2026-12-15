module

public import Proofs.PolynomialRings.CombinatoricsGraphNs638AlgebraCoreArithmeticEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs638ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open CoreArithmeticNs3666 MatrixLinearNs370 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem inj_zmod_eq_lem : Injective (zmodZmodDef_250 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def convexMeasureDef_14 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨zmodZmodDef_250, inj_zmod_eq_lem⟩

def zmodZmodDef_226 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun zmodZmodDef_250 v)

omit [NeZero p] in
@[simp] theorem sum_zmod_mem_lem_8 {X : Type*} (z : ZMod p → X) (s : ZMod p) : zmodZmodDef_226 z (zmodZmodDef_250 s) = z s := by
  rw [zmodZmodDef_226, Function.leftInverse_invFun (inj_zmod_eq_lem (p := p)) s]

omit [NeZero p] in
theorem sum_mem_lem_1212 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ convexMeasureDef_14 T, f v (zmodZmodDef_226 z v) = ∑ t ∈ T, f (zmodZmodDef_250 t) (z t) := by
  simp only [convexMeasureDef_14, Finset.sum_map, Function.Embedding.coeFn_mk, sum_zmod_mem_lem_8]

variable {W : MatrixLinearNs370.primeZmodDef_40 p}

def sumDef_12 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := convexMeasureDef_844 p (convexMeasureDef_14 T) (zmodZmodDef_226 z) (zmodZmodDef_250 s)

omit [NeZero p] in
theorem sum_le_of_zmod_lem_52 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T z s) ≤ ∑ t ∈ T, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z t) := by
  unfold sumDef_12
  exact (sum_le_lem_898 p _ _ _).trans (sum_mem_lem_1212 T z fun _ x => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x).le

omit [NeZero p] in
theorem sum_le_of_zmod_lem_4 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t) u ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T z s) u := by
  have hg := convex_measure_eq_lem_3984 p (convexMeasureDef_14 T) (zmodZmodDef_226 z)
  have c := hg.le (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (by unfold ConvexMeasureNs2026.ConvexMeasureNs1422.ConvexMeasureNs310; rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]; simp)
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.sum_le_lem_1438] at c
  have f := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (submoduleDef p (convexMeasureDef_14 T) (zmodZmodDef_226 z)) (zmodZmodDef_250 s)
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696] at f
  have e : ∑ v ∈ convexMeasureDef_14 T, CoreArithmeticNs3666.tensorLiouvilleDef_126 (zmodZmodDef_226 z v) u = ∑ t ∈ T, CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t) u :=
    sum_mem_lem_1212 T z fun _ x => CoreArithmeticNs3666.tensorLiouvilleDef_126 x u
  have comm : CoreArithmeticNs3666.tensorLiouvilleDef_126 u (sumDef_12 T z s) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T z s) u := by
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_comm]; ring
  unfold sumDef_12 at comm ⊢
  linarith

omit [NeZero p] in
theorem combinatorics_graph_eq_of_inj_zmod_lem {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    primeDef_4 p (fun v => zmodZmodDef_250 (N v)) (fun v => z (N v)) (zmodZmodDef_250 s) = sumDef_12 (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold primeDef_4 sumDef_12
  refine (convex_measure_eq_zero_lem_892 p _ _ (zmodZmodDef_226 z) _ fun v core_arithmetic_eq_lem_15176 => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    rw [sum_zmod_mem_lem_8]
    exact (inj_zmod_eq_lem.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [convexMeasureDef_14]

omit [NeZero p] in
theorem sum_mem_of_disjoint_card_lem_2 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (r v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (q v).integrable_integral_eq_of_tendsto_lem = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • sumDef_12 T' q v) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) +
        ∑ t ∈ T', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v)) -
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) * (∑ t ∈ T', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s)) ≤
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T (fun v => a v ⊞₂ r v) s) (sumDef_12 T' q s) := by
  have key := sum_mem_of_disjoint_card_lem p (M := W.M) W.2
    (convexMeasureDef_14 T) (convexMeasureDef_14 T') ((Finset.disjoint_map _).2 hd) (by rwa [convexMeasureDef_14, Finset.card_map])
    (zmodZmodDef_226 a) (zmodZmodDef_226 r) (zmodZmodDef_226 q) (fun v => h0 (invFun zmodZmodDef_250 v)) ξ (by rwa [convexMeasureDef_14, Finset.card_map]) (zmodZmodDef_250 s)
  simp only [sumDef_12, convexMeasureDef_14, Finset.sum_map, Function.Embedding.coeFn_mk, sum_zmod_mem_lem_8] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω δ => E δ ω) (coeff_ne_zero_of_val_lem : α ≠ γ)
include hE

theorem sum_eq_lem_1476 (w w' : σ × Λ × Fin n → ℝ≥0) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb E w) (𝒥.comb E w') = sum_eq_lem_32 η w w' := by
  exact 𝒥.gram E w w' hE

theorem sum_le_lem_372 (w : σ × Λ × Fin n → ℝ≥0) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E w) ^ 2 = sum_eq_lem_32 η w w := by
  rw [← sum_eq_lem_1476 𝒥 hE w w]
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126
  simp

theorem sum_le_lem_504 (h0 : 0 ≤ absDef_16 η) (h1 : absDef_16 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := combinatorics_graph_le_lem_38 h0 h1 w
  rw [← sum_le_lem_372 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include coeff_ne_zero_of_val_lem

theorem combinatorics_graph_eq_of_zmod_lem_32 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.MatrixLinearNs1182 l j (E α) (E γ) s = 𝒥.comb (poly_eq_lem_2 E α γ s) (val_exists_lem α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [coeff_ne_zero_of_val_lem.symm]⟩
  have i0 : i 0 = α := rfl
  have core_arithmetic_le_lem_4728 : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → val_exists_lem α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact core_arithmetic_eq_zero_lem_942 (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, core_arithmetic_le_lem_4728.trans h.symm⟩) l l' j k
  rw [𝒥.sub (poly_eq_lem_2 E α γ s) i (val_exists_lem α γ l j) (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) hz]
  dsimp only [ConvexMeasureNs280.MatrixLinearNs1182]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, poly_eq_lem_2, zmodZmodDef_22]
    · simp [core_arithmetic_le_lem_4728, poly_eq_lem_2, update_of_ne coeff_ne_zero_of_val_lem.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = val_exists_lem α γ l j (α, l', m)
      rw [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem]
      simp only [zmodZmodDef_58, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = val_exists_lem α γ l j (γ, l', m)
      rw [core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem]
      simp only [zmodZmodDef_58]
      split_ifs <;> simp_all

theorem combinatorics_graph_prop_of_card_zmod_lem (hK : 𝒥.IsCardZmodLePred) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (poly_eq_lem_2 E α γ t) (val_exists_lem α γ l j)
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * absDef_16 η -
      2 * T.card * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) + (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (sumDef_12 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (prime_integral_eq_lem hE coeff_ne_zero_of_val_lem) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have mvpoly_poly_coeff_eq_lem_106 : N.map (linear_recurrence_le_lem p) = convexMeasureDef_14 T := by
    rw [hN, Finset.map_map]
    rfl
  have key : convexMeasureDef_844 p (N.map (linear_recurrence_le_lem p))
      (fun v => (lo η l).toNNReal • 𝒥.MatrixLinearNs1182 l j (E α) (E γ) (Function.invFun (linear_recurrence_le_lem p) v))
      (linear_recurrence_le_lem p (s : OnePoint (ZMod p))) = sumDef_12 T q s := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    have ht : Function.invFun (linear_recurrence_le_lem p) (zmodZmodDef_250 t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (linear_recurrence_le_lem p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, sum_zmod_mem_lem_8, ht, combinatorics_graph_eq_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, combinatorics_graph_eq_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem] at h2
  exact h2

theorem combinatorics_graph_eq_of_zmod_lem_34 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ abelian_heights_eq_lem_3072 α γ R l m)
    (h_step_hyp_14068 : abelian_heights_eq_lem_3072 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb (poly_eq_lem_2 E α γ t) (val_exists_lem α γ l j)) (𝒥.comb (poly_eq_lem_2 E α γ v) R) = sum_eq_lem_32 η (val_exists_lem α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      core_arithmetic_eq_of_matrix_lem_476 (fun i => val_exists_lem α γ l j (γ, l', i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => val_exists_lem α γ l j (α, l', i)) m := by
    intro l' m
    rw [← core_arithmetic_iff_lem_86, core_arithmetic_eq_lem_2638 coeff_ne_zero_of_val_lem]
    split_ifs <;> norm_num
  rw [core_arithmetic_eq_of_zmod_lem_26 hE coeff_ne_zero_of_val_lem 𝒥 h hP, witt_subspace_eq_lem_2298,
    core_arithmetic_eq_of_zmod_lem_62 hE coeff_ne_zero_of_val_lem 𝒥 h fun l' m => core_arithmetic_iff_lem_86.1 (hR l' m)]
  have key : CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb (tensorLiouvilleDef_8 E α γ v t) (val_exists_lem γ α l j)) (𝒥.comb (tensorLiouvilleDef_8 E α γ v t) R) =
      sum_eq_lem_32 η (val_exists_lem γ α l j) R := 𝒥.gram _ _ _ (core_arithmetic_prop_lem_3102 hE coeff_ne_zero_of_val_lem h)
  rw [key, core_arithmetic_eq_lem_1992, h_step_hyp_14068, zero_mul, sub_zero]

theorem combinatorics_graph_prop_of_card_zmod_lem_2 (hK : 𝒥.IsCardZmodLePred) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ polynomial_rings_prop_lem_12 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ abelian_heights_eq_lem_3072 α γ R l m)
    (h_step_hyp_14068 : abelian_heights_eq_lem_3072 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • val_exists_lem α γ l j
    let h := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • P + R)) s
    T.card * sum_eq_lem_32 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * absDef_16 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := convex_measure_le_lem_4258 val_fld_128 hl.1
  have h_exp_hyp_76 : lo η l ≤ polynomial_rings_prop_lem_12 η l := convex_measure_le_lem_3348 hη hl.1
  have h_eq_hyp_7906 : 0 ≤ absDef_16 η := log_exp_le_lem_174 hη val_fld_128
  have h_step_hyp_41892 : absDef_16 η ≤ 1 := convex_measure_le_lem_4110 hη val_fld_128
  have val_fld_2332 : polynomial_rings_prop_lem_12 η l - lo η l ≤ (1 + η) * lo η l * absDef_16 η := convex_measure_le_lem_1408 hη val_fld_128 hl.1
  have hL : polynomial_rings_prop_lem_12 η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, MatrixLinearNs1134 fun ω δ => poly_eq_lem_2 E α γ v δ ω := fun v => matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem v
  set lo' : ℝ≥0 := (lo η l).toNNReal with h_step_hyp_56588
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • lo' • val_exists_lem α γ l j + R)) s with h_ne_zero_hyp_296
  have hH : 0 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hC := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_20764 : sum_eq_lem_32 η (val_exists_lem α γ l j) (val_exists_lem α γ l j) = (2 * j + 1) * absDef_16 η := core_arithmetic_eq_lem_2760 coeff_ne_zero_of_val_lem l j
  have sumDef_264 : sum_eq_lem_32 η (c • lo' • val_exists_lem α γ l j) (c • lo' • val_exists_lem α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * absDef_16 η) + sum_eq_lem_32 η (val_exists_lem α γ l j) R) := by
    rw [core_arithmetic_eq_lem_20946, core_arithmetic_eq_lem_20946, sum_mem_lem_1064, core_arithmetic_eq_lem_11610, core_arithmetic_eq_lem_20946, core_arithmetic_eq_lem_20946,
      sum_mem_lem_1064 R, h_step_hyp_20764, hlor]
    ring
  rw [sumDef_264]
  rcases eq_or_ne c 0 with hc0 | h_ne_zero_hyp_144
  · subst hc0
    rw [𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hu s), convex_measure_eq_lem_5064]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hC * L) / p := by
      have : 0 < L := hlo.trans_le (h_exp_hyp_76.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := combinatorics_graph_prop_of_card_zmod_lem 𝒥 hE coeff_ne_zero_of_val_lem hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (poly_eq_lem_2 E α γ t) (val_exists_lem α γ l j) with hq
  have h_ideal_hyp_104 : ∀ t, q t = 𝒥.comb (poly_eq_lem_2 E α γ t) (lo' • val_exists_lem α γ l j) := fun t =>
    (𝒥.convex_measure_eq_of_zmod_lem_578 (poly_eq_lem_2 E α γ t) lo' (val_exists_lem α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with h_step_hyp_57466
  have h_le_hyp_6158 : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [h_step_hyp_57466]
    exact_mod_cast this
  have h_step_hyp_18246 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [h_step_hyp_57466]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 h_ne_zero_hyp_144
  have h_step_hyp_41694 : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have h_ne_zero_hyp_106 : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with h_step_hyp_45016
  have h_mem_hyp_2520 : (ξ : ℝ) = N / c := by rw [h_step_hyp_45016, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [h_mem_hyp_2520, le_div_iff₀ h_step_hyp_41694]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • lo' • val_exists_lem α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) R with hr
  have h0 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (r v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (q v).integrable_integral_eq_of_tendsto_lem = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [h_ideal_hyp_104]; exact 𝒥.mean _ _ (hu v)⟩
  have test := sum_mem_of_disjoint_card_lem_2 hd h3 a r q h0 ξ hξ s
  have hh : hC = sumDef_12 T (fun v => a v ⊞₂ r v) s := by
    rw [h_ne_zero_hyp_296]
    congr 1
    funext v
    exact 𝒥.combinatorics_graph_eq_lem_6112 _ _ _ (hu v)
  rw [← hh] at test
  set G := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) with h_step_hyp_17858
  set D := dist (sumDef_12 T' q s) ((T'.card : ℝ≥0) • q s) with h_step_hyp_8568
  have h_step_hyp_43102 : ∀ v, dist (sumDef_12 T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (combinatorics_graph_prop_of_card_zmod_lem 𝒥 hE coeff_ne_zero_of_val_lem hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [h_ideal_hyp_104]
    exact 𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hu v)
  have h_step_hyp_42908 : ∀ v, dist (a v) (ξ⁻¹ • sumDef_12 T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, h_step_hyp_45016, inv_div, div_eq_mul_inv, ← smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← h_step_hyp_43102 v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ h_ne_zero_hyp_106 (q v)]
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v) = N * (lo η l * sum_eq_lem_32 η (val_exists_lem α γ l j) R) := by
    intro v core_arithmetic_eq_lem_15176
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * sum_eq_lem_32 η (val_exists_lem α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd core_arithmetic_eq_lem_15176 (e ▸ ht)
    simp only [hq, hr]
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, combinatorics_graph_eq_of_zmod_lem_34 𝒥 hE coeff_ne_zero_of_val_lem l j hR h_step_hyp_14068 hvt, hlor]
  have hnq : ∀ t, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * absDef_16 η) := fun t => by
    rw [h_ideal_hyp_104, sum_le_lem_372 𝒥 (hu t), core_arithmetic_eq_lem_20946, sum_mem_lem_1064, core_arithmetic_eq_lem_20946, h_step_hyp_20764, hlor]
    ring
  have h_step_hyp_45318 : ∀ t, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q s) := fun t =>
    (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • sumDef_12 T' q v) * G +
      ∑ t ∈ T', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * sum_eq_lem_32 η (val_exists_lem α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h_step_hyp_42908 v, hip v core_arithmetic_eq_lem_15176]
  have hsq : ∑ t ∈ T', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) = N * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q s) := by
    rw [Finset.sum_congr rfl fun t _ => h_step_hyp_45318 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, h_mem_hyp_2520, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hu s), convex_measure_eq_lem_5064, ← h_ideal_hyp_104 s]
  have hB := abs_le_lem_896 hC (sumDef_12 T' q s) ((T'.card : ℝ≥0) • q s)
  rw [convex_measure_eq_lem_5064, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← h_step_hyp_8568] at hB'
  simp only [← h_step_hyp_57466] at test hB'
  set H := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hC
  set J := CoreArithmeticNs3666.tensorLiouvilleDef_126 hC (q s)
  set I := CoreArithmeticNs3666.tensorLiouvilleDef_126 hC (sumDef_12 T' q s)
  set euclid_norm_eq_lem_8 := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q s)
  set F := sum_eq_lem_32 η (val_exists_lem α γ l j) R
  have h_ne_zero_hyp_1506 : 0 ≤ G := convex_measure_eq_zero_lem_728 _
  have hD0 : 0 ≤ D := dist_nonneg
  have h_le_hyp_7480 : 0 ≤ euclid_norm_eq_lem_8 := convex_measure_eq_zero_lem_728 _
  have val_fld_4718 := cn.1
  have val_fld_5152 := cn.2
  have h_step_hyp_20132 : euclid_norm_eq_lem_8 ^ 2 = lo η l ^ 2 * ((2 * j + 1) * absDef_16 η) := hnq s
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := absDef_16 η
  set x := lo η l
  set y := polynomial_rings_prop_lem_12 η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ h_le_hyp_1950.ne'
  have h_eq_hyp_1090 : 0 < N⁻¹ := inv_pos.2 h_le_hyp_1950
  have h_step_hyp_1202 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_hyp_3672 : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [h_step_hyp_3672] at test
  clear_value G D H J I euclid_norm_eq_lem_8 F w x y N
  have e1 : G * (N * euclid_norm_eq_lem_8 - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have linear_recurrence_eq_lem_486 : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left val_fld_2332 (mul_nonneg h_le_hyp_1950.le hlo.le)
    have linear_recurrence_eq_lem_500 : (N * euclid_norm_eq_lem_8) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_step_hyp_20132]
    linarith [sq_nonneg (N * euclid_norm_eq_lem_8 - G), sq_nonneg D, cn.1, cn.2]
  have h_le_hyp_4022 : 0 ≤ L := hlo.le.trans (h_exp_hyp_76.trans hL)
  have hxL : x ≤ L := h_exp_hyp_76.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) h_le_hyp_4022
  have h_le_hyp_12854 : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 h_le_hyp_4022 two_ne_zero).1 h_le_hyp_12854
  have h_le_hyp_6542 : euclid_norm_eq_lem_8 ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left h_step_hyp_41892 (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : euclid_norm_eq_lem_8 ^ 2 ≤ (n * L) ^ 2 := by rw [h_step_hyp_20132]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ h_le_hyp_7480 (mul_nonneg (Nat.cast_nonneg n) h_le_hyp_4022) two_ne_zero).1 this
  have linear_recurrence_eq_lem_486 : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg h_le_hyp_1950.le hlo.le) (sub_nonneg.2 h_exp_hyp_76)
  have linear_recurrence_eq_lem_500 : (N * euclid_norm_eq_lem_8) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_step_hyp_20132]
  have h_le_hyp_14222 : G ≤ N * euclid_norm_eq_lem_8 + D := by
    have : G ^ 2 ≤ (N * euclid_norm_eq_lem_8 + D) ^ 2 := by
      linarith only [cn.1, cn.2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, mul_nonneg (mul_nonneg h_le_hyp_1950.le h_le_hyp_7480) hD0]
    exact (pow_le_pow_iff_left₀ h_ne_zero_hyp_1506 (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have matrix_linear_eq_lem_9940 : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have mvpoly_poly_eq_lem_1986 : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 h_exp_hyp_76) h_le_hyp_4022
    have e := mul_le_mul_of_nonneg_left h_le_hyp_14222 (mul_nonneg h_eq_hyp_1090.le hD0)
    have e' : N⁻¹ * D * (N * euclid_norm_eq_lem_8 + D) = D * euclid_norm_eq_lem_8 + N⁻¹ * D ^ 2 := by
      linear_combination (D * euclid_norm_eq_lem_8) * hinv
    have polynomial_rings_eq_lem_3516 : D * euclid_norm_eq_lem_8 ≤ L * (n * L) := mul_le_mul hDL h_le_hyp_6542 h_le_hyp_7480 h_le_hyp_4022
    have polynomial_rings_exists_lem_690 : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) h_step_hyp_1202
    have core_arithmetic_le_lem_4402 : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 h_exp_hyp_76))
        (mul_nonneg (mul_nonneg h_eq_hyp_1090.le hD0) h_ne_zero_hyp_1506)
    have val_fld_2500 : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ h_step_hyp_41694.le hc1
    have val_fld_2352 := mul_le_of_le_one_left core_arithmetic_le_lem_4402 val_fld_2500
    linarith only [val_fld_2352, mvpoly_poly_eq_lem_1986, e, e', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, h_le_hyp_12854, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have coreArithmeticDef_482 : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have MatrixLinearNs766 : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH h_le_hyp_4022)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h_step_hyp_18246 MatrixLinearNs766]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have val_fld_2864 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 val_fld_2864
  have matrix_linear_eq_lem_8308 : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg val_fld_2864 (sq_nonneg _)) (mul_nonneg (sq_nonneg D) h_eq_hyp_1090.le)
  have h_le_hyp_1966 : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have PolynomialRingsNs244 := mul_le_mul_of_nonneg_left e1 h_step_hyp_41694.le
  have BinaryPolynomial := mul_le_mul_of_nonneg_left hB' h_step_hyp_41694.le
  have MatrixLinearNs1854 := mul_le_mul_of_nonneg_left test h_step_hyp_41694.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, h_le_hyp_1966, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, coreArithmeticDef_482, e2]
  exact le_of_mul_le_mul_left key h_le_hyp_1950

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
