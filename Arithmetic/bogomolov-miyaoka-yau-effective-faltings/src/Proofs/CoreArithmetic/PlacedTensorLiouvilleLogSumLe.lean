module

public import Proofs.CoreArithmetic.HeightsPrimeIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16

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
  have part := (d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.convex_measure_le_of_prime_lem_18 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366 ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace Heights

def CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred : CoreArithmeticNs226 → ℕ → Finset Nat.Primes
  | .fin u, i => ConvexMeasureNs30.coreArithmeticDef_100 (u i)
  | .inf _, _ => ∅
def CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred : CoreArithmeticNs226 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem CoreArithmeticNs226.ArtinGaloisNs2326.disjoint_abs_eventually_lem {R : ConvexMeasureNs2052} : ∀ {𝔭 𝔮 : CoreArithmeticNs226}, 𝔭.ArtinGaloisNs2326 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.IsDisjointAbsPrimeEventuallyPred i) (𝔮.IsDisjointAbsPrimeEventuallyPred i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (ConvexMeasureNs30.prime_iff_lem.1 h₁) (ConvexMeasureNs30.prime_iff_lem.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_log_abs_eq_zero_lem : ∀ {𝔭 : CoreArithmeticNs226}, 𝔭.ConvexMeasureSitesNs2 R → ∀ p : (S.norm_iff_lem 𝔭).B, ∃ n : S.PolynomialRingsNs1702,
    (∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.CoreArithmeticNs42 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.IsDisjointAbsPrimeEventuallyPred i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.IsDisjointAbsAbsEventuallyPred * (𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.convex_measure_eq_lem_6150 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, one_mul]
    exact S.tendsto_eq_of_log_lem_2 h ((S.convex_measure_eq_lem_6150 h).tendsto_eq_fld_4 x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => Chain2.o, fun _ ℓ => (S.A.pl ℓ).convex_measure_eq_zero_lem_570, fun x y _ => by simp [CoreArithmeticNs226.IsDisjointAbsPrimeEventuallyPred, CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem core_arithmetic_le_of_tendsto_lem_12 (hy : S.CoreArithmeticNs42 y x.1) (hy' : S.CoreArithmeticNs42 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logPrimeSumDef_4 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendsto_abs_eventually_lem_2
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.tendsto_log_eventually_lem_8] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (convex_measure_iff_lem_166.2 (int i))
    (convex_measure_iff_lem_166.2 (convex_measure_eq_lem_2568 i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have matrix_linear_le_lem_536 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem core_arithmetic_prop_of_tendsto_lem_20 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) {u} (hu : 𝔭 = .inf u) (p : (S.norm_iff_lem 𝔭).B)
    (hy : S.CoreArithmeticNs42 y x.1) (hy' : S.CoreArithmeticNs42 y' z.1)
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logPrimeSumDef_4 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.norm_iff_lem 𝔭).convexMeasureDef_398 x p + (S.norm_iff_lem 𝔭).convexMeasureDef_398 z p - (S.norm_iff_lem 𝔭).convexMeasureDef_398 (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' matrix_linear_eq_zero_lem_1192 => ?_
  have ev := (S.tendsto_log_eq_lem_22 h hd he).eventually_lt_const matrix_linear_eq_zero_lem_1192
  subst hu
  have col := (S.abs_eq_lem_1398 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.tendsto_log_eventually_lem, S.tendsto_log_eventually_lem_8] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, convex_measure_eq_lem_2568 i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_lem_1392 {ι : Type} [Fintype ι] {𝔭 : ι → CoreArithmeticNs226} (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).IsDisjointAbsAbsEventuallyPred * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').ArtinGaloisNs2326 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [CoreArithmeticNs226.IsDisjointAbsAbsEventuallyPred, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → CoreArithmeticNs226} (h : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R)
  (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) (p : ∀ a, (S.norm_iff_lem (𝔭 a)).B)
include h hd

theorem sum_le_lem_284 {a₀ : ℝ≥0} (hx : x ∈ S.core_arithmetic_eq_lem_244 a₀) (hz : z ∈ S.core_arithmetic_eq_lem_244 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := core_arithmetic_exists_lem_296 hx hc
  obtain ⟨y', hy', ht', convex_measure_eq_lem_2568⟩ := core_arithmetic_exists_lem_296 hz hc
  have hw : S.CoreArithmeticNs42 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n convex_measure_eq_lem_7024 lim using fun a => S.tendsto_log_abs_eq_zero_lem (h a) (p a)
  have lin_indep_submodule_disjoint_exists_lem : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).IsDisjointAbsPrimeEventuallyPred i) ((𝔭 a').IsDisjointAbsPrimeEventuallyPred i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).disjoint_abs_eventually_lem
  have hE := lin_indep_submodule_disjoint_exists_lem.mono fun i hi =>
    S.d.log_sum_le_of_prime_disjoint_lem hi (fun a => n a i) (fun a => convex_measure_eq_lem_7024 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (convex_measure_eq_lem_2568 i)
  have he := ((((ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1.add (ConvexMeasureNs1540.tendsto_le_lem_56 hy'.1).1).sub (ConvexMeasureNs1540.tendsto_le_lem_56 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_lem_1392 hd _ (core_arithmetic_le_of_tendsto_lem_12 hy hy' (Nat.le_add_left _ _) int convex_measure_eq_lem_2568 hE he)
    fun a u ha => core_arithmetic_prop_of_tendsto_lem_20 (h a) ha (p a) hy hy' int convex_measure_eq_lem_2568 hE he
  linarith [S.convex_measure_exists_lem_336 hw]

theorem sum_le_lem_876 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.norm_iff_lem _).convexMeasureDef_398 x (p a) + (S.norm_iff_lem _).convexMeasureDef_398 z (p a) - (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.convex_measure_le_lem_8 A x ⊞ S.convex_measure_le_lem_8 A z) atTop (𝓝 (x ⊞ z)) :=
    (ConvexMeasureNs1358.convex_measure_le_of_cont_lem_2.tendsto (x, z)).comp (f := fun A => (S.convex_measure_le_lem_8 A x, S.convex_measure_le_lem_8 A z))
      ((S.tendsto_eq_lem_298 x).prodMk_nhds (S.tendsto_eq_lem_298 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 (S.tendsto_eq_lem_298 x) (tendsto_const_nhds (x := p a))).add
      ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 (S.tendsto_eq_lem_298 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 (h a)).tendsto_eq_lem_414 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.convex_measure_eq_lem_3980 _ r hr)] with A hA
  linarith [sum_le_lem_284 h hd p (core_arithmetic_eq_zero_lem_720 A x) (core_arithmetic_eq_zero_lem_720 A z), S.convex_measure_le_lem_470 A x, S.convex_measure_le_lem_470 A z]

end ConvexMeasureNs30
end Heights
end PlacedTensorLiouville
