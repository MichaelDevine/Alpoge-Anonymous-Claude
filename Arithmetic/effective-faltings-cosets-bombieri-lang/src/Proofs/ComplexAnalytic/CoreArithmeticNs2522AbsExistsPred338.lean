import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix70
import Proofs.ComplexAnalytic.CombinatoricsGraphNs334AnalyticCoeffSumPart2
import Proofs.PolynomialRings.CombinatoricsGraphNs334SumExists64Part2
import Proofs.ConvexMeasure.CoreArithmeticNs2522CoreArithmeticLe

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

def IsAbsExistsPred338 (g M : ℕ) : Set (CoreArithmeticNs3768 g M → ℂ) :=
  {p | ∃ τ, Siegel τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • matrixDef_668 M τ}

noncomputable def polynomialRingsDef_376 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : CoreArithmeticNs3768 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def IsMvpolyPolyIffPred10 : Prop :=
  ∀ g M : ℕ, coreArithmeticDef_1530 g ≤ M → 4 ∣ M → ∀ p : CoreArithmeticNs3768 g M → ℂ, p ∈ IsAbsExistsPred338 g M ↔
  (∃ χ, PolynomialRingsNs452 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (abelianHeightsDef_650 (coreArithmeticDef_2372 g M)) →
    (∀ q ∈ IsAbsExistsPred338 g M, eval q G = 0) → eval p G = 0

def IsMvpolyPolyCoeffIffPred8 : Prop :=
  ∀ g M : ℕ, coreArithmeticDef_1530 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ IsAbsExistsPred338 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ coreArithmeticDef_2372 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (polynomialRingsDef_376 M (wittSubspaceDef_304 (2 / M ^ 2))) G) = 0)

def _root_.CombinatoricsGraphNs334.System.IsPolynomialRingsPropPred2 {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end CoreArithmeticNs2522

end

section

namespace CombinatoricsGraphNs334

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def IsComplexAnalyticExistsPred20 (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem complex_analytic_ne_zero_lem_60 {p : ι → ℂ} (hp : p ∈ X.cone_2) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ IsComplexAnalyticExistsPred20 X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', val_fld_48, h_step_hyp_30254, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', val_fld_48), mul_ne_zero hc hc', h_step_hyp_30254, by rw [IsComplexAnalyticExistsPred20, h, smul_smul]⟩

private theorem complex_analytic_eventually_lem_16 (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (IsComplexAnalyticExistsPred20 X s) x :=
  analyticAt_fst.smul ((X.analytic_coeff_sum_eq_lem s _ hx).comp analyticAt_snd)

private theorem complex_analytic_eventually_lem_6 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, IsComplexAnalyticExistsPred20 X s z ∈ X.cone_2 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem deriv_eventually_lem_18 (hX : X.IsHasDerivEqZeroPred id) (hχ : X.IsPolynomialRingsPropPred2 χ) :
    ∀ p ∈ X.cone_2, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.cone_2) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := complex_analytic_ne_zero_lem_60 hp
  have hd := X.val_fld_4358 hξ
  refine ⟨IsComplexAnalyticExistsPred20 X s, (c, ξ), complex_analytic_eventually_lem_16 s hd, rfl, complex_analytic_eventually_lem_6 hc hd, ?_⟩
  rintro ⟨a, w⟩ core_arithmetic_eq_lem_15176
  have hg := (X.analytic_coeff_sum_eq_lem s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (IsComplexAnalyticExistsPred20 X s) (c, ξ) = _ from hφ.fderiv] at core_arithmetic_eq_lem_15176
    simpa using core_arithmetic_eq_lem_15176
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem complex_analytic_ne_zero_lem_58 [Finite γ] [Nonempty γ] (hχ : X.IsPolynomialRingsPropPred2 χ) :
    ∀ p ∈ closure X.cone_2, (∀ c, p (χ c) ≠ 0) → p ∈ X.cone_2 := by
  intro p hp h0
  obtain ⟨δ, hδ, h_mem_hyp_3054⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm h_nat_deg_hyp_70 using fun s =>
    (hK s).exists_forall_le' ((X.analytic_coeff_sum_eq_lem s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, IsComplexAnalyticExistsPred20 X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (complex_analytic_eventually_lem_16 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 h_mem_hyp_3054,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := complex_analytic_ne_zero_lem_60 hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 polynomial_rings_eq_lem_774 c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (h_nat_deg_hyp_70 s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt norm_le_lem_540))

private theorem complex_analytic_eventually_of_mvpoly_poly_lem_2 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.cone_2, (∀ᶠ q in 𝓝[X.cone_2] p, eval q G = 0) → ∀ q ∈ X.cone_2, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := complex_analytic_ne_zero_lem_60 hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.val_fld_4358 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (IsComplexAnalyticExistsPred20 X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (complex_analytic_eventually_lem_16 s hx.2)
  rw [h, smul_smul]
  change eval (IsComplexAnalyticExistsPred20 X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(complex_analytic_eventually_lem_16 s hd).continuousAt, complex_analytic_eventually_lem_6 hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.abs_mem_lem_404 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.IsHasDerivEqZeroPred id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.IsPolynomialRingsPropPred2 χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (abelianHeightsDef_650 B) →
      (∀ q ∈ X.cone_2, eval q G = 0) → eval p G = 0) : p ∈ X.cone_2 := by
  have ne (c : γ) : ∃ q ∈ X.cone_2, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : abelianHeightsDef_650 B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ abelianHeightsDef_650 B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := polynomial_rings_prop_of_finrank_deriv_lem (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := abelianHeightsDef_650 B) (T := X.cone_2) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (deriv_eventually_lem_18 hX hχ) ne (complex_analytic_ne_zero_lem_58 hχ) complex_analytic_eventually_of_mvpoly_poly_lem_2
      (mvpoly_poly_eq_lem_854 σ ι S B X)
  exact complex_analytic_ne_zero_lem_58 hχ p
    (polynomial_rings_mem_of_mvpoly_poly_lem_6 hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end CombinatoricsGraphNs334

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

variable {g M : ℕ}

private theorem has_sum_sum_mem_lem_16 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v core_arithmetic_eq_lem_15176) f]
  refine hasSum_sum_of_ne_finset_zero fun v core_arithmetic_eq_lem_15176 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem complex_analytic_eq_lem_966 (hM : M ≠ 0) (N : ℤ) :
    wittSubspaceDef_304 (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = wittSubspaceDef_304 (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [wittSubspaceDef_304, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← sum_prod_mem_lem_124 (N / (M : ℤ) ^ 2), wittSubspaceDef_304, wittSubspaceDef_304,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem deg_abs_le_lem_6 (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (combinatoricsGraphDef_18 v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (combinatoricsGraphDef_18 v).degree := Finsupp.le_degree s(i, i) (combinatoricsGraphDef_18 v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem abs_eq_lem_654 (hM : M ≠ 0) (b : CoreArithmeticNs3768 g M) :
    PolynomialRingsNs2194 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)}
    (polynomialRingsDef_376 M (wittSubspaceDef_304 (2 / M ^ 2)) b) fun ξ => matrixDef_668 M (matrixSumDef M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => wittSubspaceDef_304 (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * sumDef_510 (combinatoricsGraphDef_18 x) ξ else 0
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (matrixDef_680 b) l i = v l i := fun l i => by
    simp only [IsIdealCardAbsExistsPred, matrixDef_680, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have h_abs_hyp_36 : ∀ l, coreArithmeticDef_2526 b * term (matrixSumDef M ξ) (matrixDef_680 b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [complex_analytic_eq_lem_966 hM, term, sum_eq_lem_772 (core_arithmetic_eq_lem_15176 l), matrix_linear_eq_lem_13108, mul_left_comm, mul_comm,
      coreArithmeticDef_2526,
      ← matrix_linear_eq_lem_13108]
    congr 2
    simp only [dotProduct, matrixDef_856, matrixDef_680, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (matrixDef_668 M (matrixSumDef M ξ) b) := by
    have h := (norm_eq_lem_266 hξ.2 (matrixDef_680 b) none).of_norm.hasSum.mul_left
      (coreArithmeticDef_2526 b)
    rw [core_arithmetic_eq_lem_9660 hξ.1, ← witt_subspace_eq_lem_2744 hξ.1]
    simpa only [Option.elim_none, one_mul, sum_eq_lem_1990, Function.comp_def, ← h_abs_hyp_36] using h
  have h2 : HasSum F (matrixDef_668 M (matrixSumDef M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have matrix_linear_eq_lem_5150 : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      combinatoricsGraphDef_18 x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_sum_mem_lem_16 h2 combinatoricsGraphDef_18 (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => matrix_linear_eq_lem_5150 (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (deg_abs_le_lem_6 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, polynomialRingsDef_376, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, matrix_linear_eq_lem_5150 he]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

variable {g M : ℕ}

private theorem card_le_lem_518 (hM : M ≠ 0) (p : CoreArithmeticNs160 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → CoreArithmeticStruct10 (Fin g) M → CoreArithmeticStruct10 (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.combinatorics_graph_eq_lem_258 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CoreArithmeticNs160.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (CoreArithmeticStruct10 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_56 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : CoreArithmeticStruct10 (Fin g) M) :
    ‖s.phase b * coreArithmeticDef_2526 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 _) (by positivity), one_mul]

private theorem norm_eq_of_matrix_lem_30 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : ComplexAnalyticNs12 Ω)
    (b : CoreArithmeticStruct10 (Fin g) M) : ‖s.null Ω b‖ = ‖matrixDef_518 Ω (matrixDef_680 (s.map b))‖ := by
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h.1, ← mul_assoc, norm_mul, norm_eq_lem_56 hM,
    one_mul]

private theorem norm_le_of_matrix_lem_26 (hM : M ≠ 0) (hL : coreArithmeticDef_1530 g ≤ M) (s : CoreArithmeticNs160 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CombinatoricsGraphNs10 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.norm_exists_lem_194 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (norm_eq_of_matrix_lem_30 hM _ h.absDef_314 a).symm).trans (norm_le_pi_norm _ a)

private theorem matrix_linear_ne_zero_of_matrix_lem {s t : CoreArithmeticNs160 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.CoreArithmeticNs3616 Ω W)
    (ht : t.CoreArithmeticNs3616 Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem AbsStruct98 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) S (coreArithmeticDef_2372 g M)) (o : S),
      X.domain = {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} ∧
      X.domain.Nonempty ∧ X.cone_2 = IsAbsExistsPred338 g M ∧ X.IsHasDerivEqZeroPred id ∧ (∀ χ, PolynomialRingsNs452 χ →
        X.IsPolynomialRingsPropPred2 χ) ∧
      (∀ ξ, X.value o ξ = matrixDef_668 M (matrixSumDef M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : CoreArithmeticNs3768 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := card_le_lem_518 (g := g) hM CoreArithmeticNs160.CoreArithmeticNs44
  let := Fintype.ofFinite {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
    (coreArithmeticDef_2372 g M) :=
    { domain := {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef M ξ)}
      value := fun s ξ => s.1.null (matrixSumDef M ξ)
      pos := by unfold coreArithmeticDef_2372; positivity
      card_abs_ne_zero_lem_2 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      card_le_lem_416 := by
        rw [← Nat.card_eq_fintype_card, coreArithmeticDef_2372]
        omega
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      combinatorics_graph_exists_lem_66 := fun s b => by
        refine ((((combinatorics_graph_eq_lem_328 g M (s.1.map b) none).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, abs_ne_zero_lem_282 (s.1.map b)⟩)).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.combinatorics_graph_eq_lem_258 b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 hξ.1, witt_subspace_eq_lem_2744 hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.1
        exact ⟨val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨t, k₃, k₄⟩ := combinatorics_graph_prop_lem_666 hM h₂ h₁ k₂
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.symm
        exact ⟨⟨t, k₃⟩, val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((matrix_abs_prop_lem g).val_fld_1818 _ hξ).shift (by
          simpa using MatrixLinearNs1918) (B := coreArithmeticDef_2372 g M)
          (by rw [coreArithmeticDef_2372]; omega) ht
        have k := MatrixLinearNs242.sumDef_8 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [norm_eq_of_matrix_lem_30 hM _ k, ← core_arithmetic_eq_lem_7624 k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ coreArithmeticDef_2372 g M :=
          Nat.cast_le.2 (by rw [coreArithmeticDef_2372]; omega)
        push_cast at e
        refine (norm_le_lem_460 MatrixLinearNs1918 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_26 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : ComplexAnalyticNs12 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := matrix_linear_exists_of_matrix_lem_44 hM h.1
    exact ⟨ξ, show ComplexAnalyticNs12 (matrixSumDef M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine matrix_linear_ne_zero_lem_468 hM (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * coreArithmeticDef_2526 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_eq_lem_56 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * coreArithmeticDef_2526 (s.1.map a))⁻¹
    simp only [X, id, CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 (matrix_linear_eq_lem_8514 _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [matrix_lt_lem_158] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, compact_abs_mem_of_matrix_lem hM (compact_abs_le_lem_2 g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.absDef_314,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (norm_le_of_matrix_lem_26 hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_26 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) _).trans_le (CombinatoricsGraphNs10.exp_norm_le_lem_14 hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * matrixSumMatrixDef_2 (matrixSumDef M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using norm_eq_lem_56 hM s.1 j

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

private theorem mvpoly_poly_ne_zero_lem_32 {g M : ℕ} (h : coreArithmeticDef_1530 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) h).ne'

theorem polynomial_rings_eq_lem_5624 : IsMvpolyPolyIffPred10 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 (mvpoly_poly_ne_zero_lem_32 hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [core_arithmetic_eq_lem_9660 hτ.1]
    exact mul_ne_zero (matrix_linear_ne_zero_lem_250 _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, core_arithmetic_eq_lem_19028, proper, -⟩ := AbsStruct98 hL h₄
    rw [← cone] at h ⊢
    exact X.abs_mem_lem_404 core_arithmetic_eq_lem_19028 (proper χ hχ) h₀ h

theorem polynomial_rings_eq_lem_5836 : IsMvpolyPolyCoeffIffPred8 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := AbsStruct98 hL h₄
  rw [← cone]
  refine X.coeff_deg_eq_zero_of_mvpoly_poly_lem_2 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact abs_eq_lem_654 (mvpoly_poly_ne_zero_lem_32 hL) b

end CoreArithmeticNs2522

end
