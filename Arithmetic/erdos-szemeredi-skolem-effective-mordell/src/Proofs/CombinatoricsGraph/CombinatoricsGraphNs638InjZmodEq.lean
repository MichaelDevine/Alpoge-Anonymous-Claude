module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs638AlgebraCoreArithmeticEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs638ConvexMeasureEq
public import Proofs.ConvexMeasure.HeightsSumMemDisjoint

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open CoreArithmeticNs3666 MatrixLinearNs370 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem inj_zmod_eq_lem : Injective (zmodZmodDef_250 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def convexMeasureDef_14 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨zmodZmodDef_250, inj_zmod_eq_lem⟩

def zmodZmodDef_226 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun zmodZmodDef_250 v)

omit [NeZero p] in
@[simp] theorem sum_zmod_mem_lem_8 {X : Type*} (z : ZMod p → X) (s : ZMod p) : zmodZmodDef_226 z (zmodZmodDef_250 s) = z s :=
  congrArg z (leftInverse_invFun inj_zmod_eq_lem s)

omit [NeZero p] in
theorem sum_mem_lem_1212 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ convexMeasureDef_14 T, f v (zmodZmodDef_226 z v) = ∑ t ∈ T, f (zmodZmodDef_250 t) (z t) := by
  rw [convexMeasureDef_14, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (sum_zmod_mem_lem_8 z t)

variable {W : MatrixLinearNs370.primeZmodDef_40 p}

def sumDef_12 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := convexMeasureDef_844 p (convexMeasureDef_14 T) (zmodZmodDef_226 z) (zmodZmodDef_250 s)

omit [NeZero p] in
theorem sum_le_of_zmod_lem_52 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T z s) ≤ ∑ t ∈ T, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z t) :=
  (sum_le_lem_898 p _ _ _).trans_eq (sum_mem_lem_1212 T z fun _ => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem)

omit [NeZero p] in
theorem sum_le_of_zmod_lem_4 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t) u ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T z s) u :=
  (sum_mem_lem_1212 T z fun _ x => CoreArithmeticNs3666.tensorLiouvilleDef_126 x u).ge.trans (sum_le_lem_424 p _ _ _ u)

omit [NeZero p] in
theorem combinatorics_graph_eq_of_inj_zmod_lem {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    primeDef_4 p (fun v => zmodZmodDef_250 (N v)) (fun v => z (N v)) (zmodZmodDef_250 s) = sumDef_12 (Finset.univ.map ⟨N, hN⟩) z s := by
  have statement_type_bridge : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => zmodZmodDef_250 (N v)) = convexMeasureDef_14 (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [convexMeasureDef_14]
  rw [primeDef_4, statement_type_bridge _, sumDef_12]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((inj_zmod_eq_lem.comp hN).extend_apply _ _ t).trans (sum_zmod_mem_lem_8 z _).symm

omit [NeZero p] in
theorem sum_mem_of_disjoint_card_lem_2 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (r v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (q v).integrable_integral_eq_of_tendsto_lem = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • sumDef_12 T' q v) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) +
        ∑ t ∈ T', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v)) -
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) * (∑ t ∈ T', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s)) ≤
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T (fun v => a v ⊞₂ r v) s) (sumDef_12 T' q s) := by
  have := sum_mem_of_disjoint_card_lem p W.mass (convexMeasureDef_14 T) (convexMeasureDef_14 T') ((Finset.disjoint_map _).2 hd) (by rwa [convexMeasureDef_14, Finset.card_map])
    (zmodZmodDef_226 a) (zmodZmodDef_226 r) (zmodZmodDef_226 q) (fun v => h0 _) ξ (by rwa [convexMeasureDef_14, Finset.card_map]) (zmodZmodDef_250 s)
  simp only [convexMeasureDef_14, Finset.sum_map, Embedding.coeFn_mk, sum_zmod_mem_lem_8] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω δ => E δ ω) (coeff_ne_zero_of_val_lem : α ≠ γ)
include hE

theorem sum_eq_lem_1476 (w w' : σ × Λ × Fin n → ℝ≥0) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb E w) (𝒥.comb E w') = sum_eq_lem_32 η w w' :=
  𝒥.gram E w w' hE

theorem sum_le_lem_372 (w : σ × Λ × Fin n → ℝ≥0) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E w) ^ 2 = sum_eq_lem_32 η w w := by
  rw [← convex_measure_eq_zero_lem_266, sum_eq_lem_1476 𝒥 hE]

theorem sum_le_lem_504 (h0 : 0 ≤ absDef_16 η) (h1 : absDef_16 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (sum_le_lem_372 𝒥 hE w ▸ combinatorics_graph_le_lem_38 h0 h1 w) (by positivity)

include coeff_ne_zero_of_val_lem

theorem combinatorics_graph_eq_of_zmod_lem_32 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.MatrixLinearNs1182 l j (E α) (E γ) s = 𝒥.comb (poly_eq_lem_2 E α γ s) (val_exists_lem α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (poly_eq_lem_2 E α γ s) ⟨_, inj⟩ (val_exists_lem α γ l j) (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) fun q hq =>
    core_arithmetic_eq_zero_lem_942 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![zmodZmodDef_22 E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [poly_eq_lem_2]
    · simp [poly_eq_lem_2, update_of_ne coeff_ne_zero_of_val_lem.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, zmodZmodDef_58, ite_and]
    · simp [core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, zmodZmodDef_58, ite_and]

theorem combinatorics_graph_prop_of_card_zmod_lem (hK : 𝒥.IsCardZmodLePred) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (poly_eq_lem_2 E α γ t) (val_exists_lem α γ l j)
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * absDef_16 η -
      2 * T.card * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) + (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (sumDef_12 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (prime_integral_eq_lem hE coeff_ne_zero_of_val_lem) (by rwa [Finset.card_map])
  have statement_type_bridge : convexMeasureDef_844 p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (linear_recurrence_le_lem p))
      (fun v => (lo η l).toNNReal • 𝒥.MatrixLinearNs1182 l j (E α) (E γ) (invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) = sumDef_12 T q s := by
    rw [Finset.map_map]
    refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    refine Eq.trans ?_ (sum_zmod_mem_lem_8 q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (linear_recurrence_le_lem p).injective]
    exact congrArg _ (combinatorics_graph_eq_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem l j t)
  simp only [statement_type_bridge, Finset.card_map, combinatorics_graph_eq_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem, mul_smul] at this
  exact this

theorem combinatorics_graph_eq_of_zmod_lem_34 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ abelian_heights_eq_lem_3072 α γ R l m)
    (h_step_hyp_14068 : abelian_heights_eq_lem_3072 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb (poly_eq_lem_2 E α γ t) (val_exists_lem α γ l j)) (𝒥.comb (poly_eq_lem_2 E α γ v) R) = sum_eq_lem_32 η (val_exists_lem α γ l j) R := by
  rw [core_arithmetic_eq_of_zmod_lem_62 hE coeff_ne_zero_of_val_lem 𝒥 h fun l m => core_arithmetic_iff_lem_86.1 (hR l m),
    core_arithmetic_eq_of_zmod_lem_26 hE coeff_ne_zero_of_val_lem 𝒥 h fun l' m => core_arithmetic_iff_lem_86.1 (by rw [core_arithmetic_eq_lem_2638 coeff_ne_zero_of_val_lem]; positivity),
    sum_eq_lem_1476 𝒥 (core_arithmetic_prop_lem_3102 hE coeff_ne_zero_of_val_lem h), witt_subspace_eq_lem_2298, core_arithmetic_eq_lem_1992, h_step_hyp_14068, zero_mul, sub_zero]

omit hE coeff_ne_zero_of_val_lem in
private theorem combinatorics_graph_le_lem_1874 {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (h_card_hyp_48 : G ≤ k' * q)
    (val_fld_4718 : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left h_card_hyp_48 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem combinatorics_graph_prop_of_disjoint_card_lem (hK : 𝒥.IsCardZmodLePred) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ polynomial_rings_prop_lem_12 η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ abelian_heights_eq_lem_3072 α γ R l m)
    (h_step_hyp_14068 : abelian_heights_eq_lem_3072 α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • val_exists_lem α γ l j
    let h := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • P + R)) s
    T.card * sum_eq_lem_32 η (c • P) (c • P + R) - c * (lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) -
      (T.card * (2 * (lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) + √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) * √(sum_eq_lem_32 η P P)) +
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2)) / T'.card ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) (c • P)) := by
  intro P h
  have hL := matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (poly_eq_lem_2 E α γ t) P with hq
  have CoreArithmeticNs3962 := fun t => combinatorics_graph_prop_of_card_zmod_lem 𝒥 hE coeff_ne_zero_of_val_lem hK l j h3 t
  simp only [← 𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hL _)] at CoreArithmeticNs3962
  simp only [𝒥.convex_measure_eq_of_zmod_lem_578 _ (T'.card : ℝ≥0) _ (hL _)] at CoreArithmeticNs3962
  have sum_ne_zero_of_abs_lem : ∀ t, dist (sumDef_12 T' q t) ((T'.card : ℝ≥0) • q t) = √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (CoreArithmeticNs3962 t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) = √(sum_eq_lem_32 η P P) := fun t => by
    rw [← sum_le_lem_372 𝒥 (hL t), Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have h_eq_hyp_7050 : √(sum_eq_lem_32 η P P) ^ 2 = sum_eq_lem_32 η P P := by rw [← size s, sum_le_lem_372 𝒥 (hL s)]
  have val : sum_eq_lem_32 η P P = lo η l ^ 2 * (2 * j + 1) * absDef_16 η := by
    rw [core_arithmetic_eq_lem_20946, sum_mem_lem_1064, core_arithmetic_eq_lem_20946, core_arithmetic_eq_lem_2760 coeff_ne_zero_of_val_lem, hlo]
    ring
  have test := sum_mem_of_disjoint_card_lem_2 hd h3 (fun v => c • q v) (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) R) q
    (fun v => ⟨𝒥.convex_measure_eq_of_zmod_lem_578 _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have IsConvexMeasureExistsPred58 : (fun v => c • q v ⊞₂ 𝒥.comb (poly_eq_lem_2 E α γ v) R) = fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.combinatorics_graph_eq_lem_6112 _ _ _ (hL v), 𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hL v)]
  have convex_measure_eq_lem_1400 : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • sumDef_12 T' q v) =
      c / T'.card * √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, sum_ne_zero_of_abs_lem]
    rfl
  have IsCombinatoricsGraphLtPred14 : ∀ v ∈ T, ∑ t ∈ T', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (𝒥.comb (poly_eq_lem_2 E α γ v) R) = T'.card * sum_eq_lem_32 η P R := by
    intro v core_arithmetic_eq_lem_15176
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, core_arithmetic_eq_lem_20946, ← combinatorics_graph_eq_of_zmod_lem_34 𝒥 hE coeff_ne_zero_of_val_lem l j hR h_step_hyp_14068 (hd.forall_ne_finset core_arithmetic_eq_lem_15176 ht), ← convex_measure_eq_lem_1146,
      ← 𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hL t)]
  have back : CoreArithmeticNs3666.tensorLiouvilleDef_126 h (sumDef_12 T' q s) ≤
      T'.card * CoreArithmeticNs3666.tensorLiouvilleDef_126 h (q s) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) := by
    have := convex_measure_le_lem_66 h (sumDef_12 T' q s) ((T'.card : ℝ≥0) • q s)
    rw [sum_ne_zero_of_abs_lem, convex_measure_eq_lem_5064, NNReal.coe_natCast] at this
    linarith
  rw [IsConvexMeasureExistsPred58, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [convex_measure_eq_lem_1400 v, IsCombinatoricsGraphLtPred14 v core_arithmetic_eq_lem_15176]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T' q s) ≤ T'.card * √(sum_eq_lem_32 η P P) := by simpa [size] using sum_le_of_zmod_lem_52 T' q s
  have := combinatorics_graph_le_lem_1874 (A := lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 h) bound
    (by rw [(CoreArithmeticNs3962 s).1, h_eq_hyp_7050, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (hL s), convex_measure_eq_lem_5064, core_arithmetic_eq_lem_20946, sum_mem_lem_1064, core_arithmetic_eq_lem_11610, core_arithmetic_eq_lem_20946,
    sum_mem_lem_1064 R]
  rwa [h_eq_hyp_7050] at this

theorem combinatorics_graph_prop_of_card_zmod_lem_2 (hK : 𝒥.IsCardZmodLePred) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ polynomial_rings_prop_lem_12 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ abelian_heights_eq_lem_3072 α γ R l m)
    (h_step_hyp_14068 : abelian_heights_eq_lem_3072 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • val_exists_lem α γ l j
    let h := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) (c • P + R)) s
    T.card * sum_eq_lem_32 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * absDef_16 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) (c • P)) := by
  intro P h
  have h0 := convex_measure_le_lem_4258 val_fld_128 hl.1
  have h1 := convex_measure_le_lem_3348 hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := convex_measure_eq_zero_lem_728 h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.convex_measure_eq_of_zmod_lem_578 _ _ _ (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s), convex_measure_eq_lem_5064, core_arithmetic_eq_lem_20946]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have det_eq_lem_278 : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (combinatorics_graph_prop_of_disjoint_card_lem 𝒥 hE coeff_ne_zero_of_val_lem hK l j h0 h1 hc0 hc hR h_step_hyp_14068 disjoint_compl_right (by omega) s)
  have deg : lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * absDef_16 η) :=
    (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1408 hη val_fld_128 hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(sum_eq_lem_32 η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (combinatorics_graph_le_lem_38 (log_exp_le_lem_174 hη val_fld_128) (convex_measure_le_lem_4110 hη val_fld_128) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sum_le_lem_394 l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) + √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) * √(sum_eq_lem_32 η P P)) +
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * √(polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left det_eq_lem_278 num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
