module
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.MvPowerSeries.Basic

@[expose] public section

namespace Corollaries

open Real Filter

section WittMvpolyPolyStruct18

variable {σ ι ι' A B : Type*} [CommRing A] [CommRing B]

def combinatoricsGraphDef_522 [DecidableEq σ] (A : Type*) [CommRing A] (e : σ →₀ ℕ) :
    Submonoid (MvPowerSeries σ A) where
  carrier := {f | ∀ e' ≤ e, MvPowerSeries.coeff e' f = MvPowerSeries.coeff e' 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg e' matrix_linear_eq_zero_lem_1192
    rw [← hf e' matrix_linear_eq_zero_lem_1192, MvPowerSeries.coeff_mul]
    conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x.2 (le_trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self) matrix_linear_eq_zero_lem_1192)]

lemma coeff_eq_lem_208 [DecidableEq σ] {e : σ →₀ ℕ} {g : MvPowerSeries σ A}
    (hg : g ∈ combinatoricsGraphDef_522 A e) (f : MvPowerSeries σ A) :
    MvPowerSeries.coeff e (f * g) = MvPowerSeries.coeff e f := by
  rw [MvPowerSeries.coeff_mul]
  conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self)]

def CombinatoricsGraphAnalyticNs2 (f : ι → MvPowerSeries σ A) (P : MvPowerSeries σ A) : Prop :=
  ∀ e, ∀ᶠ s : Finset ι in atTop,
    MvPowerSeries.coeff e (∏ i ∈ s, f i) = MvPowerSeries.coeff e P

lemma combinatorics_graph_exists_of_abs_lem_2 [DecidableEq σ] {f : ι → MvPowerSeries σ A} {k : ι → σ →₀ ℕ}
    (hk : ∀ i, k i ≠ 0) (hfin : ∀ e, {i | k i ≤ e}.Finite)
    (hf : ∀ i e, ¬ k i ≤ e → f i ∈ combinatoricsGraphDef_522 A e) :
    ∃ P, CombinatoricsGraphAnalyticNs2 f P ∧ MvPowerSeries.constantCoeff P = 1 := by
  classical
  refine ⟨fun e => MvPowerSeries.coeff e (∏ i ∈ (hfin e).toFinset, f i), fun e => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (hfin e).toFinset] with s hs
    rw [← Finset.prod_sdiff hs, mul_comm]
    refine coeff_eq_lem_208 (prod_mem fun i hi => hf i e ?_) _
    simpa using (Finset.mem_sdiff.1 hi).2
  · have h : (hfin 0).toFinset = ∅ := by
      ext i
      simpa using hk i
    change MvPowerSeries.coeff 0 (∏ i ∈ (hfin 0).toFinset, f i) = 1
    rw [h]
    simp

lemma CombinatoricsGraphAnalyticNs2.convex_measure_mem_lem_14 {f : ι → MvPowerSeries σ A} {P Q : MvPowerSeries σ A}
    (hP : CombinatoricsGraphAnalyticNs2 f P) (hQ : CombinatoricsGraphAnalyticNs2 f Q) : P = Q := by
  classical
  ext e
  obtain ⟨s, h₁, h₂⟩ := ((hP e).and (hQ e)).exists
  rw [← h₁, h₂]

lemma CombinatoricsGraphAnalyticNs2.map {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : CombinatoricsGraphAnalyticNs2 f P) (φ : A →+* B) :
    CombinatoricsGraphAnalyticNs2 (fun i => MvPowerSeries.map φ (f i)) (MvPowerSeries.map φ P) := fun e => by
  filter_upwards [hP e] with s hs
  rw [← map_prod, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, hs]

lemma tendsto_prop_lem_38 (u : ι ≃ ι') :
    Tendsto (Finset.map u.toEmbedding) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => Finset.map_subset_map.2 h) fun s =>
    ⟨s.map u.symm.toEmbedding, fun i hi => by simpa using hi⟩

lemma CombinatoricsGraphAnalyticNs2.artin_galois_eq_lem_134 {f : ι' → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : CombinatoricsGraphAnalyticNs2 f P) (u : ι ≃ ι') : CombinatoricsGraphAnalyticNs2 (fun i => f (u i)) P := fun e => by
  filter_upwards [(tendsto_prop_lem_38 u).eventually (hP e)] with s hs
  rw [← hs, Finset.prod_map]
  rfl

noncomputable def injDef_28 (k : σ →₀ ℕ) (b : ℕ → A) : MvPowerSeries σ A :=
  Function.extend (fun j : ℕ => j • k) b 0

lemma combinatorics_graph_eq_of_inj_lem_20 {k : σ →₀ ℕ} (hk : k ≠ 0) :
    Function.Injective fun j : ℕ => j • k := by
  intro i j h
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hk
  simpa [show k l ≠ 0 from hl] using DFunLike.congr_fun h l

def IsCombinatoricsGraphLePred34 (a : A) (n : ℤ) (j : ℕ) : A :=
  if n < 0 then a ^ j else if j ≤ 1 then (-a) ^ j else 0

noncomputable def combinatoricsGraphDef_378 (a : A) (k : σ →₀ ℕ) (n : ℤ) : MvPowerSeries σ A :=
  injDef_28 k (IsCombinatoricsGraphLePred34 a n) ^ n.natAbs

lemma combinatorics_graph_eq_lem_620 (φ : A →+* B) (a : A) (k : σ →₀ ℕ) (n : ℤ) :
    MvPowerSeries.map φ (combinatoricsGraphDef_378 a k n) = combinatoricsGraphDef_378 (φ a) k n := by
  rw [combinatoricsGraphDef_378, combinatoricsGraphDef_378, map_pow]
  congr 1
  ext e
  rw [MvPowerSeries.coeff_map]
  refine (Function.apply_extend φ _ _ _).trans ?_
  have h₁ : φ ∘ IsCombinatoricsGraphLePred34 a n = IsCombinatoricsGraphLePred34 (φ a) n := by
    funext j
    simp only [Function.comp, IsCombinatoricsGraphLePred34]
    split_ifs <;> simp
  have h₂ : φ ∘ (0 : (σ →₀ ℕ) → A) = 0 := by
    funext j
    simp
  rw [h₁, h₂]
  rfl

lemma combinatorics_graph_mem_lem_150 [DecidableEq σ] (a : A) {k e : σ →₀ ℕ} (n : ℤ)
    (h : ¬ k ≤ e) : combinatoricsGraphDef_378 a k n ∈ combinatoricsGraphDef_522 A e := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact h zero_le
  refine (combinatoricsGraphDef_522 A e).pow_mem ?_ _
  intro e' matrix_linear_eq_zero_lem_1192
  rw [MvPowerSeries.coeff_one]
  change Function.extend (fun j : ℕ => j • k) (IsCombinatoricsGraphLePred34 a n) 0 e' = _
  split_ifs with h0
  · have := (combinatorics_graph_eq_of_inj_lem_20 hk).extend_apply (IsCombinatoricsGraphLePred34 a n) 0 0
    simp only [zero_smul] at this
    rw [h0, this]
    simp [IsCombinatoricsGraphLePred34]
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    rcases j with _ | j
    · simp at h0
    · exact h (le_trans (by rw [succ_nsmul]; exact le_add_self) matrix_linear_eq_zero_lem_1192)

end WittMvpolyPolyStruct18

section Analytic

variable {σ ι A : Type*} [CommRing A] [Fintype σ]

def prodDef_122 {M : Type*} [CommMonoid M] (x : σ → M) (e : σ →₀ ℕ) : M := ∏ j, x j ^ e j

lemma combinatorics_graph_eq_lem_2754 {M : Type*} [CommMonoid M] (x : σ → M) (e e' : σ →₀ ℕ) :
    prodDef_122 x (e + e') = prodDef_122 x e * prodDef_122 x e' := by
  simp [prodDef_122, pow_add, Finset.prod_mul_distrib]

lemma combinatorics_graph_eq_lem_4940 {M : Type*} [CommMonoid M] (x : σ → M) (j : ℕ) (e : σ →₀ ℕ) :
    prodDef_122 x (j • e) = prodDef_122 x e ^ j := by
  simp [prodDef_122, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma norm_le_lem_524 {x : σ → ℂ} {R : ℝ} (hx : ∀ j, ‖x j‖ ≤ R) (e : σ →₀ ℕ) :
    ‖prodDef_122 x e‖ ≤ prodDef_122 (fun _ => R) e := by
  rw [prodDef_122, prodDef_122, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _

lemma combinatorics_graph_le_lem_402 {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) :
    prodDef_122 (fun _ => R) k ≤ R := by
  rw [prodDef_122, Finset.prod_pow_eq_pow_sum]
  refine pow_le_of_le_one h0 h1 fun h => hk ?_
  ext j
  exact (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ j)

lemma has_sum_sum_mem_of_norm_lem {M K : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    [NormedRing K] [CompleteSpace K] {f g : M → K} {a b : K} (hf : HasSum f a) (hg : HasSum g b)
    (hf' : Summable fun e => ‖f e‖) (hg' : Summable fun e => ‖g e‖) :
    HasSum (fun e => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, f x.1 * g x.2) (a * b) :=
  ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := M)).hasSum_iff.mpr
    (hf.mul hg (summable_mul_of_summable_norm hf' hg'))).sigma fun e =>
      Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) fun x => f x.1 * g x.2

variable (φ : A →+* ℂ) (R : ℝ) (x : σ → ℂ)

structure CombinatoricsGraphAnalyticNs (f : MvPowerSeries σ A) (v : ℂ) (M : ℝ) : Prop where
  core_arithmetic_exists_of_has_deriv_abs_lem : ∃ (g : (σ →₀ ℕ) → ℝ) (m : ℝ), HasSum g m ∧ m ≤ M ∧
    ∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * prodDef_122 (fun _ => R) e ≤ g e
  hasSum : HasSum (fun e => φ (MvPowerSeries.coeff e f) * prodDef_122 x e) v

variable {φ R x}

lemma combinatorics_graph_le_lem_2158 (hR : 0 ≤ R) (e : σ →₀ ℕ) :
    0 ≤ prodDef_122 (fun _ : σ => R) e :=
  Finset.prod_nonneg fun _ _ => pow_nonneg hR _

lemma CombinatoricsGraphAnalyticNs.mvpoly_poly_eq_lem : CombinatoricsGraphAnalyticNs φ R x 1 1 1 := by
  classical
  refine ⟨⟨fun e => if e = 0 then 1 else 0, 1, hasSum_ite_eq 0 1, le_rfl, fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, prodDef_122]
  · convert hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℂ) using 2 with e
    rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, prodDef_122]

lemma CombinatoricsGraphAnalyticNs.mul (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f f' : MvPowerSeries σ A} {v v' : ℂ}
    {M M' : ℝ} (h : CombinatoricsGraphAnalyticNs φ R x f v M) (h' : CombinatoricsGraphAnalyticNs φ R x f' v' M') :
    CombinatoricsGraphAnalyticNs φ R x (f * f') (v * v') (M * M') := by
  classical
  obtain ⟨⟨g, m, hg, hm, hle⟩, hs⟩ := h
  obtain ⟨⟨g', m', hg', hm', hle'⟩, hs'⟩ := h'
  have hw := combinatorics_graph_le_lem_2158 (σ := σ) hR
  have h0 : ∀ e, 0 ≤ g e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle e)
  have h_deriv_hyp_28 : ∀ e, 0 ≤ g' e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle' e)
  have hn : ∀ {f : MvPowerSeries σ A} {g : (σ →₀ ℕ) → ℝ}, Summable g →
      (∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * prodDef_122 (fun _ => R) e ≤ g e) →
      Summable fun e => ‖φ (MvPowerSeries.coeff e f) * prodDef_122 x e‖ := fun hg hle =>
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_le_lem_524 hx e) (norm_nonneg _)).trans (hle e)
  refine ⟨⟨_, m * m', has_sum_sum_mem_of_norm_lem hg hg' hg.summable.norm hg'.summable.norm,
    mul_le_mul hm hm' (hg'.nonneg h_deriv_hyp_28) ((hg.nonneg h0).trans hm), fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_mul, map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw e)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, combinatorics_graph_eq_lem_2754, map_mul, norm_mul,
      mul_mul_mul_comm]
    exact mul_le_mul (hle _) (hle' _) (mul_nonneg (norm_nonneg _) (hw _)) (h0 _)
  · convert has_sum_sum_mem_of_norm_lem hs hs' (hn hg.summable hle) (hn hg'.summable hle') using 2 with e
    rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, combinatorics_graph_eq_lem_2754, map_mul, mul_mul_mul_comm]

lemma CombinatoricsGraphAnalyticNs.sum_prod_mem_of_mvpoly_poly_lem (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f : ι → MvPowerSeries σ A}
    {v : ι → ℂ} {M : ι → ℝ} (h : ∀ i, CombinatoricsGraphAnalyticNs φ R x (f i) (v i) (M i)) (s : Finset ι) :
    CombinatoricsGraphAnalyticNs φ R x (∏ i ∈ s, f i) (∏ i ∈ s, v i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CombinatoricsGraphAnalyticNs.mvpoly_poly_eq_lem
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul hR hx ih

lemma abs_eq_of_norm_lem (hR : 0 ≤ R) (hR1 : R < 1) (hx : ∀ j, ‖x j‖ ≤ R) {a : A}
    (ha : ‖φ a‖ ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) (n : ℤ) :
    CombinatoricsGraphAnalyticNs φ R x (combinatoricsGraphDef_378 a k n) ((1 - φ a * prodDef_122 x k) ^ n)
      (exp (|(n : ℝ)| * prodDef_122 (fun _ => R) k / (1 - R))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = prodDef_122 (fun _ : σ => R) k := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ combinatorics_graph_le_lem_2158 hR k
  have hrR : r ≤ R := hr ▸ combinatorics_graph_le_lem_402 hR hR1.le hk
  have hinj := combinatorics_graph_eq_of_inj_lem_20 hk
  have hy : ‖φ a * prodDef_122 x k‖ < 1 := by
    rw [norm_mul]
    have := norm_le_lem_524 hx k
    nlinarith [norm_nonneg (φ a), norm_nonneg (prodDef_122 x k)]
  have hb : ∀ j, ‖φ (IsCombinatoricsGraphLePred34 a n j)‖ ≤ 1 := fun j => by
    have := pow_le_one₀ (norm_nonneg _) ha (n := j)
    rw [IsCombinatoricsGraphLePred34]
    split_ifs <;> simp [this]
  have h_step_hyp_45128 : CombinatoricsGraphAnalyticNs φ R x (injDef_28 k (IsCombinatoricsGraphLePred34 a n))
      (if n < 0 then (1 - φ a * prodDef_122 x k)⁻¹ else 1 - φ a * prodDef_122 x k)
      (exp (r / (1 - R))) := by
    refine ⟨⟨Function.extend (fun j : ℕ => j • k) (fun j => r ^ j) 0, (1 - r)⁻¹,
      (hasSum_extend_zero hinj).2 (hasSum_geometric_of_lt_one hr0 (by linarith)), ?_,
      fun e => ?_⟩, ?_⟩
    · have h₁ : 0 < 1 - r := by linarith
      have h₂ : 0 < 1 - R := by linarith
      calc (1 - r)⁻¹ = r / (1 - r) + 1 := by field_simp; ring
        _ ≤ r / (1 - R) + 1 := by gcongr
        _ ≤ _ := add_one_le_exp _
    · change ‖φ (Function.extend (fun j : ℕ => j • k) (IsCombinatoricsGraphLePred34 a n) 0 e)‖ * _ ≤ _
      by_cases he : ∃ j : ℕ, j • k = e
      · obtain ⟨j, rfl⟩ := he
        rw [hinj.extend_apply, hinj.extend_apply, combinatorics_graph_eq_lem_4940, ← hr]
        exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hb j)
      · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ he]
        simp
    · refine (hinj.hasSum_iff fun e he => ?_).1 ?_
      · change φ (Function.extend (fun j : ℕ => j • k) (IsCombinatoricsGraphLePred34 a n) 0 e) * _ = _
        rw [Function.extend_apply' _ _ _ he]
        simp
      · have hc : ∀ j : ℕ, MvPowerSeries.coeff (j • k) (injDef_28 k (IsCombinatoricsGraphLePred34 a n)) =
            IsCombinatoricsGraphLePred34 a n j := fun j => hinj.extend_apply _ _ j
        simp only [Function.comp_def, hc, combinatorics_graph_eq_lem_4940, IsCombinatoricsGraphLePred34]
        split_ifs with hn
        · simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hy
        · have h : HasSum (fun j : ℕ => φ (if j ≤ 1 then (-a) ^ j else 0) * prodDef_122 x k ^ j)
              (∑ j ∈ Finset.range 2, φ (if j ≤ 1 then (-a) ^ j else 0) * prodDef_122 x k ^ j) :=
            hasSum_sum_of_ne_finset_zero fun j hj => by
              have : ¬ j ≤ 1 := by simpa [Nat.lt_succ_iff] using hj
              simp [this]
          simpa [Finset.sum_range_succ, sub_eq_add_neg] using h
  have h := CombinatoricsGraphAnalyticNs.sum_prod_mem_of_mvpoly_poly_lem hR hx (fun _ : ℕ => h_step_hyp_45128) (Finset.range n.natAbs)
  simp only [Finset.prod_const, Finset.card_range] at h
  rw [combinatoricsGraphDef_378]
  convert h using 1
  · split_ifs with hn
    · rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.natCast_natAbs, abs_of_neg hn, neg_neg]
    · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hn)]
  · rw [← Real.exp_nat_mul, ← hr, Nat.cast_natAbs, Int.cast_abs, mul_div_assoc]

lemma CombinatoricsGraphAnalyticNs2.has_sum_coeff_eq_of_has_prod_norm_lem {ρ : ℝ} (hR : 0 < R) (h_lt_hyp_894 : 0 ≤ ρ) (h_le_hyp_10326 : ρ ≤ 1)
    (hρ : Summable (prodDef_122 fun _ : σ => ρ)) (hx : ∀ j, ‖x j‖ ≤ ρ * R)
    {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A} (hP : CombinatoricsGraphAnalyticNs2 f P) {v : ι → ℂ}
    {m : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : Summable m)
    (h : ∀ i, CombinatoricsGraphAnalyticNs φ R x (f i) (v i) (exp (m i))) {V : ℂ} (hV : HasProd v V) :
    HasSum (fun e => φ (MvPowerSeries.coeff e P) * prodDef_122 x e) V := by
  classical
  have hxR : ∀ j, ‖x j‖ ≤ R := fun j => (hx j).trans (mul_le_of_le_one_left hR.le h_le_hyp_10326)
  have hs := CombinatoricsGraphAnalyticNs.sum_prod_mem_of_mvpoly_poly_lem hR.le hxR h
  have hbound : ∀ s : Finset ι, ∀ e, ‖φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) * prodDef_122 x e‖ ≤
      exp (∑' i, m i) * prodDef_122 (fun _ => ρ) e := by
    intro s e
    obtain ⟨g, M, hg, hM, hle⟩ := (hs s).core_arithmetic_exists_of_has_deriv_abs_lem
    have h0 : ∀ e, 0 ≤ g e := fun e =>
      le_trans (mul_nonneg (norm_nonneg _) (combinatorics_graph_le_lem_2158 hR.le e)) (hle e)
    have h₁ : g e ≤ exp (∑' i, m i) := by
      refine (le_hasSum hg e fun e' _ => h0 e').trans (hM.trans ?_)
      rw [← Real.exp_sum, exp_le_exp]
      exact hm.sum_le_tsum s fun i _ => hm0 i
    have h₂ : prodDef_122 (fun _ : σ => ρ * R) e =
        prodDef_122 (fun _ => R) e * prodDef_122 (fun _ => ρ) e := by
      simp [prodDef_122, mul_pow, Finset.prod_mul_distrib, mul_comm]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_le_lem_524 hx e) (norm_nonneg _)).trans ?_
    rw [h₂, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hle e).trans h₁) (combinatorics_graph_le_lem_2158 h_lt_hyp_894 e)
  have hlim : ∀ e, Tendsto (fun s : Finset ι => φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) *
      prodDef_122 x e) atTop (nhds (φ (MvPowerSeries.coeff e P) * prodDef_122 x e)) := fun e =>
    tendsto_const_nhds.congr' ((hP e).mono fun s hs => by simp only [hs])
  have ht := tendsto_tsum_of_dominated_convergence (hρ.mul_left _) hlim (.of_forall hbound)
  simp only [(hs _).hasSum.tsum_eq] at ht
  rw [tendsto_nhds_unique hV ht]
  refine (Summable.of_norm_bounded (hρ.mul_left (exp (∑' i, m i))) fun e => ?_).hasSum
  exact le_of_tendsto' (hlim e).norm fun s => hbound s e

end Analytic

end Corollaries
