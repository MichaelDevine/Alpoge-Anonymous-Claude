module
public import Proofs.CoreArithmetic.HeightsPrimeIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville
open CoreArithmeticNs3666

theorem ConvexMeasureNs62.log_sum_le_of_prime_disjoint_lem {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).convex_measure_eq_lem_7024 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z ρ) :
    d.logPrimeSumDef_4 y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 := convex_measure_iff_lem_166.2 hz
  have val_iff_lem_128 : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.suppSumDef ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.convex_measure_le_of_prime_lem_18 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366 ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have lin_indep_submodule_disjoint_exists_lem : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y z)
  rw [Finset.sum_biUnion lin_indep_submodule_disjoint_exists_lem] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => val_iff_lem_128 a
  simp only [ConvexMeasureNs62.logPrimeSumDef_4]
  linarith

namespace Heights

def CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred : CoreArithmeticNs226 → ℕ → Finset Nat.Primes
  | .fin u, i => ConvexMeasureNs30.coreArithmeticDef_100 (u i)
  | .inf _, _ => ∅
def CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred : CoreArithmeticNs226 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem CoreArithmeticNs226.ArtinGaloisNs2326.disjoint_abs_eventually_lem {R : ConvexMeasureNs2052} : ∀ {𝔭 𝔮 : CoreArithmeticNs226}, 𝔭.ArtinGaloisNs2326 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.IsDisjointAbsPrimeEventuallyPred i) (𝔮.IsDisjointAbsPrimeEventuallyPred i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (ConvexMeasureNs30.prime_iff_lem.1 h1)
        (ConvexMeasureNs30.prime_iff_lem.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred]
  | .inf _, _, _ => .of_forall fun _ => by simp [CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred]

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_log_abs_eq_zero_lem : ∀ {𝔭 : CoreArithmeticNs226}, 𝔭.ConvexMeasureSitesNs2 R → ∀ p : (S.norm_iff_lem 𝔭).B, ∃ n : S.PolynomialRingsNs1702,
    (∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.CoreArithmeticNs42 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.IsDisjointAbsPrimeEventuallyPred i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.IsDisjointAbsAbsEventuallyPred * (𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.convex_measure_eq_lem_6150 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred] using S.tendsto_eq_of_log_lem_2 h ((S.convex_measure_eq_lem_6150 h).tendsto_eq_fld_4 x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).nu_2 0, fun _ ℓ => ((S.A.pl ℓ).abs_eq_zero_lem_218 0 0).2.1,
      fun _ _ _ => by simp [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem core_arithmetic_le_of_tendsto_lem_12 (hy : S.CoreArithmeticNs42 y x.1) (hy' : S.CoreArithmeticNs42 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logPrimeSumDef_4 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.tendsto_log_eventually_lem_8] with i hi ⟨hl, matrix_eq_zero_lem_168⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (convex_measure_iff_lem_166.2 (int i)) (convex_measure_iff_lem_166.2 (convex_measure_eq_lem_2568 i))
    push_cast at box hr
    rw [div_one] at box
    have diff_on_diff_exists_lem_8 : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.matrix_eq_zero_lem_168.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem core_arithmetic_prop_of_tendsto_lem_20 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) {u} (hu : 𝔭 = .inf u) (p : (S.norm_iff_lem 𝔭).B)
    (hy : S.CoreArithmeticNs42 y x.1) (hy' : S.CoreArithmeticNs42 y' z.1)
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logPrimeSumDef_4 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.norm_iff_lem 𝔭).convexMeasureDef_398 x p + (S.norm_iff_lem 𝔭).convexMeasureDef_398 z p - (S.norm_iff_lem 𝔭).convexMeasureDef_398 (x ⊞ z) p) ≤ e := by
  subst hu
  have finrank_lt_lem_46 : 0 < (CoreArithmeticNs226.inf u).depth R := h.2.2 u rfl
  have lim := S.tendsto_log_eq_lem_22 h finrank_lt_lem_46 he
  have abelian_heights_eq_lem_3072 : (S.norm_iff_lem (.inf u)).convexMeasureDef_398 x p + (S.norm_iff_lem (.inf u)).convexMeasureDef_398 z p -
      (S.norm_iff_lem (.inf u)).convexMeasureDef_398 (x ⊞ z) p ≤ e / (CoreArithmeticNs226.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (CoreArithmeticNs226.inf u).depth R) hε))
    have hb := (S.abs_eq_lem_1398 h).col x z y y' c (e / (CoreArithmeticNs226.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.tendsto_log_eventually_lem, S.tendsto_log_eventually_lem_8] with i hi matrix_linear_eq_of_mvpoly_poly_lem_12 diff_on_diff_exists_lem_8 hs
    refine ⟨int i, convex_measure_eq_lem_2568 i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((CoreArithmeticNs226.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) diff_on_diff_exists_lem_8
    exact ((div_lt_iff₀ pos).1 matrix_linear_eq_of_mvpoly_poly_lem_12).le
  calc _ ≤ (CoreArithmeticNs226.inf u).depth R * (e / (CoreArithmeticNs226.inf u).depth R) := mul_le_mul_of_nonneg_left abelian_heights_eq_lem_3072 finrank_lt_lem_46.le
    _ = e := by field_simp

theorem sum_le_lem_1392 {ι : Type} [Fintype ι] {𝔭 : ι → CoreArithmeticNs226} (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).IsDisjointAbsAbsEventuallyPred * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).IsDisjointAbsAbsEventuallyPred * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).ArtinGaloisNs2326 R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).IsDisjointAbsAbsEventuallyPred * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).IsDisjointAbsAbsEventuallyPred * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).IsDisjointAbsAbsEventuallyPred = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → CoreArithmeticNs226} (h : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R)
  (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) (p : ∀ a, (S.norm_iff_lem (𝔭 a)).B)
include h hd

theorem sum_le_lem_284 {a₀ : ℝ≥0} (hx : x ∈ S.core_arithmetic_eq_lem_244 a₀) (hz : z ∈ S.core_arithmetic_eq_lem_244 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, h_step_hyp_46168, h_step_hyp_48574⟩ := S.core_arithmetic_exists_lem_296 hx hc
  obtain ⟨y', hy', h_eq_zero_hyp_30, h_step_hyp_23426⟩ := S.core_arithmetic_exists_lem_296 hz hc
  have hb : S.CoreArithmeticNs42 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (ConvexMeasureNs30.CoreArithmeticNs42.box hy hy').1
  choose n core_arithmetic_le_lem_1142 h_step_hyp_16806 using fun a => S.tendsto_log_abs_eq_zero_lem (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).IsDisjointAbsPrimeEventuallyPred i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logPrimeSumDef_4 (y i) (y' i) ≤ E i := by
    have lin_indep_submodule_disjoint_exists_lem : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).IsDisjointAbsPrimeEventuallyPred i) ((𝔭 a').IsDisjointAbsPrimeEventuallyPred i) := by
      simp only [Filter.eventually_all]
      intro a a' prop_fld_1970
      exact (hd prop_fld_1970).disjoint_abs_eventually_lem
    filter_upwards [lin_indep_submodule_disjoint_exists_lem] with i hi
    exact S.d.log_sum_le_of_prime_disjoint_lem hi (fun a => n a i) (fun a => core_arithmetic_le_lem_1142 a i) (hy.1.fin i) (hy'.1.fin i)
      (h_step_hyp_48574 i) (h_step_hyp_23426 i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).IsDisjointAbsAbsEventuallyPred * f a)) := by
    have t1 := (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1
    have t2 := (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hy'.1).1
    have matrix_linear_le_lem_2088 := (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hb.1).1
    have core_arithmetic_eq_lem_17954 := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((h_step_hyp_16806 a x y hy).add (h_step_hyp_16806 a z y' hy')).sub (h_step_hyp_16806 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub matrix_linear_le_lem_2088).sub core_arithmetic_eq_lem_17954 using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := core_arithmetic_le_of_tendsto_lem_12 hy hy' hc1 h_step_hyp_48574 h_step_hyp_23426 hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    core_arithmetic_prop_of_tendsto_lem_20 (h a) hu (p a) hy hy' h_step_hyp_48574 h_step_hyp_23426 hE lim
  have tot := sum_le_lem_1392 hd f e0 real
  have least := S.convex_measure_exists_lem_336 hb
  rw [h_step_hyp_46168, h_eq_zero_hyp_30] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem sum_le_lem_876 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have artinGaloisDef_132 := S.tendsto_eq_lem_298 x
  have submoduleDef_248 := S.tendsto_eq_lem_298 z
  have h_tendsto_hyp_80 : Tendsto (fun t => S.convex_measure_le_lem_8 t x ⊞ S.convex_measure_le_lem_8 t z) atTop (𝓝 (x ⊞ z)) :=
    (ConvexMeasureNs1358.convex_measure_le_of_cont_lem_2.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.convex_measure_le_lem_8 t x, S.convex_measure_le_lem_8 t z))
      (artinGaloisDef_132.prodMk_nhds submoduleDef_248)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 (S.convex_measure_le_lem_8 t x) (p a) +
      (S.norm_iff_lem _).convexMeasureDef_398 (S.convex_measure_le_lem_8 t z) (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (S.convex_measure_le_lem_8 t x ⊞ S.convex_measure_le_lem_8 t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) -
        (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 artinGaloisDef_132 tendsto_const_nhds).add
      ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 submoduleDef_248 tendsto_const_nhds)).sub
      ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 h_tendsto_hyp_80 tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have matrix_linear_eventually_lem_52 := S.convex_measure_eq_lem_3980 (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((h_tendsto_hyp_80.eventually matrix_linear_eventually_lem_52).mono fun t ht => ?_)
  have hb := sum_le_lem_284 h hd p (S.core_arithmetic_eq_zero_lem_720 t x) (S.core_arithmetic_eq_zero_lem_720 t z)
  have := S.convex_measure_le_lem_470 t x
  have := S.convex_measure_le_lem_470 t z
  linarith

end ConvexMeasureNs30
end Heights
end PlacedTensorLiouville
