import Proofs.AbelianHeights.MatrixLinearNs466LogHeightFinrank
import Proofs.PolynomialRings.MatrixLinearNs466AbelianHeightsLe
import Proofs.TensorLiouville.MatrixLinearNs466TensorLiouvilleExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.MatrixLinearNs466
open Matrix MvPolynomial Filter Topology PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties (ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)

theorem matrix_linear_eq_lem_5416 : IsComplexAnalyticEqPred6 := fun lim h0 dq linear_recurrence_eq_lem_228 complex_analytic_prop_of_mvpoly_poly_lem_14 plus core_arithmetic_eq_of_matrix_lem_476 polynomial_rings_eq_zero_of_inj_lem_4 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : AlgClosureLoc10) (_ : NumberField k) (R : ℝ), C.ArtinGaloisNs846 k y ∧ CombinatoricsGraphNs72 C k y R ∧
      ¬ C.PolynomialRingsNs56 k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k sum_exists_of_lin_indep_lem R a b => by_contra fun c => n ⟨y, k, sum_exists_of_lin_indep_lem, R, a, b, c⟩⟩
  choose y k sum_exists_of_lin_indep_lem R hi hr hh using h'
  have MatrixLinearNs1918 : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ AlgebraicNumbers (hyperfilter ℕ) (fun m => linear_recurrence_le_lem (C.θ 3) c₁ (y m)) artin_galois_eq_lem_7014).1
  obtain ⟨p, hp, p1, rfl⟩ := tensor_liouville_exists_lem_88 C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, PolynomialRingsNs498, lv, p0, bas, idealMatrixDetDef⟩ := plus D C p hp c₁ p1
  obtain ⟨x, sqrtNormIntegralDef, hx⟩ := lift C lim core_arithmetic_eq_of_matrix_lem_476 n hp p1 l PolynomialRingsNs498 lv p0
  obtain ⟨c, hc⟩ := polynomial_rings_eq_zero_of_inj_lem_4 D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : AlgClosureLoc10 // NumberField k'}, (∀ j, IsConvexMeasureLePred C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @discrFinrankLogDef_6 k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', h_step_hyp_9210, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', h_step_hyp_9210⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m)) ∧
      (@discrFinrankLogDef_6 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    have := MatrixLinearNs1918 m
    exact abelian_heights_le_lem_14 (MatrixLinearNs1918 m) (not_le.1 fun b => hh m (mvpoly_poly_coeff_le_lem_2 h0 linear_recurrence_eq_lem_228 (hi m) polynomial_rings_eq_lem_4406 (by positivity) b)) polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986.2
  have pos : ∀ m, 0 < max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs1188 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@log_height_finrank_log_ne_zero_lem _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), IsConvexMeasureLePred C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : IsConvexMeasureLePred C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have matrix_linear_eq_lem_9940 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = linear_recurrence_le_lem (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact funext fun i => (congrFun mvpoly_poly_eq_lem_1986 _).symm.trans ((logSqrtDef_10 C PolynomialRingsNs498 c₀ (x m) i).trans (congrFun polynomial_rings_eq_lem_4406.2.1 i))
  have key := complex_analytic_prop_of_mvpoly_poly_lem_14 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (tensor_liouville_eq_lem_224 sqrtNormIntegralDef hw) bas ⟨c₁, (logSqrtDef_10 C PolynomialRingsNs498 c₀ p c₁).trans (div_self p1)⟩ idealMatrixDetDef
    (1 / 2) one_half_pos
  · obtain ⟨m, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (matrix_linear_eq_lem_9940.and e2)).exists
    replace mvpoly_poly_eq_lem_1986 : absDef_560 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))) := mvpoly_poly_eq_lem_1986
    rw [polynomial_rings_eq_lem_4406, max_eq_right polynomial_rings_eq_lem_3516.1] at mvpoly_poly_eq_lem_1986
    linarith [polynomial_rings_eq_lem_3516.1]
  refine (matrix_linear_eq_lem_9940.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact val_iff_lem_104 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end PureShimura.Z.MatrixLinearNs466
