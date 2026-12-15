import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.MvPowerSeries.Basic
import Proofs.CoreArithmetic.LinearRecurrenceNatNs10PolynomialRings846

section

namespace CombinatoricsGraphNs334

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def sumDef_510 (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def PolynomialRingsNs2194 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * sumDef_510 d ξ) (F ξ)

def CombinatoricsGraphNs712 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def CombinatoricsGraphNs868 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, PolynomialRingsNs2194 H a F ∧ ∀ d, CombinatoricsGraphNs712 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  card_abs_ne_zero_lem_2 : Fintype.card σ ≤ B
  card_le_lem_416 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  val_fld_4358 : reduced ⊆ domain
  abelian_heights_mem_lem_42 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  combinatorics_graph_exists_lem_66 : ∀ s i, CombinatoricsGraphNs868 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ val_fld_48 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' val_fld_48
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ val_fld_48 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' val_fld_48
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def cone_2 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def Dominates (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def IsHasDerivEqZeroPred (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def MvpolyPolyStruct322 : Prop :=
  ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (abelianHeightsDef_650 B) ∧ ∀ p ∈ X.cone_2, eval (L p) P = 0

def IsMvpolyPolyCoeffExistsPred38 : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.IsHasDerivEqZeroPred y → X.Dominates y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (abelianHeightsDef_650 B) ∧
      G.coeff (Finsupp.single none (abelianHeightsDef_650 B)) ≠ 0 ∧ ∀ p ∈ X.cone_2,
        eval (fun o => p (o.elim f y)) G = 0

def IsLogHeightFinrankCardNeZeroPred : Prop :=
  ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B →
    X.IsHasDerivEqZeroPred y →
  (∀ j, X.Dominates y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J →
    L) (w : κ → L),
    ∀ p ∈ X.cone_2, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + abelianHeightsDef_44 B * finrank ℚ L

end CombinatoricsGraphNs334

end

namespace CombinatoricsGraphNs334.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def complexAnalyticDef_118 (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.cone_2

private def artin_galois_eq_lem_7100 (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) :
    Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem witt_subspace_mem_lem_586 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    artin_galois_eq_lem_7100 X y f s x ∈ X.complexAnalyticDef_118 y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem witt_subspace_prop_of_prime_spectrum_ideal_lem {p : Option κ → ℂ} (hp : p ∈ X.complexAnalyticDef_118 y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ artin_galois_eq_lem_7100 X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', val_fld_48, h_step_hyp_30254, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', val_fld_48), mul_ne_zero hc hc', h_step_hyp_30254, funext fun o => by simp [artin_galois_eq_lem_7100, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem matrix_linear_exists_lem_1342 {p : Option κ → ℂ} (hp : p ∈ X.complexAnalyticDef_118 y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ artin_galois_eq_lem_7100 X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨val_fld_48, h_step_hyp_30254, c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', val_fld_48), h_step_hyp_30254, funext fun o => by simp [artin_galois_eq_lem_7100, h, mul_assoc]⟩

private theorem complex_analytic_prop_of_analytic_lem_2 (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (artin_galois_eq_lem_7100 X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (matrix_linear_eq_lem_6810 s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem complex_analytic_eventually_lem_42 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, artin_galois_eq_lem_7100 X y f s z ∈ X.complexAnalyticDef_118 y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using witt_subspace_mem_lem_586 h1
      h2

private theorem norm_eq_lem_160 (s : S) (x : ℂ × (σ → ℂ)) :
    ‖artin_galois_eq_lem_7100 X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem norm_eq_lem_58 (s : S) (x : ℂ × (σ → ℂ)) :
    ‖artin_galois_eq_lem_7100 X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem Dominates.matrix_linear_ne_zero_lem_18 (hf : X.Dominates y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem norm_exists_of_analytic_compact_lem (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((matrix_linear_eq_lem_6810 s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem deriv_eventually_of_analytic_lem (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hy : X.IsHasDerivEqZeroPred y) {j : ι}
    (hf : X.Dominates y j) :
    ∀ p ∈ X.complexAnalyticDef_118 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.complexAnalyticDef_118 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hp
  have hd := X.val_fld_4358 hξ
  refine ⟨artin_galois_eq_lem_7100 X y f s, (c, ξ), complex_analytic_prop_of_analytic_lem_2 matrix_linear_eq_lem_6810 s hd, rfl, complex_analytic_eventually_lem_42 hc hd, ?_⟩
  rintro ⟨a, w⟩ core_arithmetic_eq_lem_15176
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ :=
    fun i =>
    (analyticAt_pi_iff.1 (matrix_linear_eq_lem_6810 s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 :=
    fun l => by
    have := congrFun core_arithmetic_eq_lem_15176 l
    rw [show fderiv ℂ (artin_galois_eq_lem_7100 X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.matrix_linear_ne_zero_lem_18 s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem convex_measure_exists_lem_112 (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.IsHasDerivEqZeroPred y)
    (hf : X.Dominates y f) :
    ∀ p ∈ X.complexAnalyticDef_118 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.complexAnalyticDef_118 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  deriv_eventually_of_analytic_lem matrix_linear_eq_lem_6810 hy hf

theorem complex_analytic_ne_zero_of_analytic_lem_2 (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.Dominates y (o.elim f y)) :
      ∀ p ∈ closure (X.complexAnalyticDef_118 y f), p o ≠ 0 → p ∈ X.complexAnalyticDef_118 y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, h_mem_hyp_3054⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm h_nat_deg_hyp_70 using fun s => norm_exists_of_analytic_compact_lem matrix_linear_eq_lem_6810 s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter
      (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s,
    artin_galois_eq_lem_7100 X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (complex_analytic_prop_of_analytic_lem_2 matrix_linear_eq_lem_6810 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨h_mem_hyp_3054, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact witt_subspace_mem_lem_586 (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hq
    rw [norm_eq_lem_160] at polynomial_rings_eq_lem_774 norm_le_lem_540
    rw [artin_galois_eq_lem_7100, norm_mul, mul_left_comm] at polynomial_rings_eq_lem_774
    have hxK := h2 s _ hx (le_of_mul_le_mul_left polynomial_rings_eq_lem_774.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (h_nat_deg_hyp_70 s _ hxK) (norm_nonneg _)).trans norm_le_lem_540.le

theorem complex_analytic_ne_zero_of_analytic_lem (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hf : X.Dominates y f) :
    ∀ p ∈ closure (X.complexAnalyticDef_118 y f), p none ≠ 0 → p ∈ X.complexAnalyticDef_118 y f :=
  complex_analytic_ne_zero_of_analytic_lem_2 matrix_linear_eq_lem_6810 none hf

theorem witt_subspace_exists_lem_6 (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.Dominates y f) :
    ∃ C : ℝ, ∀ p ∈ X.complexAnalyticDef_118 y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, h_nat_deg_hyp_70⟩ := norm_exists_of_analytic_compact_lem matrix_linear_eq_lem_6810 s hK hd h1
    obtain ⟨C, hC⟩ :=
      hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((matrix_linear_eq_lem_6810 s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have h_eq_hyp_8486 := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ h_eq_hyp_8486).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (h_nat_deg_hyp_70 ξ h_eq_hyp_8486) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hp
  rw [norm_eq_lem_160, norm_eq_lem_58, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem complex_analytic_eventually_of_mvpoly_poly_lem_8 (matrix_linear_eq_lem_6810 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.complexAnalyticDef_118 y f, (∀ᶠ q in 𝓝[X.complexAnalyticDef_118 y f] p, eval q G = 0) → ∀ q ∈ X.complexAnalyticDef_118 y f,
      eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hp
  obtain ⟨z, hz, rfl⟩ := matrix_linear_exists_lem_1342 hq s
  have hd := X.val_fld_4358 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (artin_galois_eq_lem_7100 X y f s x) G) (Set.univ ×ˢ X.domain) :=
    fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (complex_analytic_prop_of_analytic_lem_2 matrix_linear_eq_lem_6810 s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(complex_analytic_prop_of_analytic_lem_2 matrix_linear_eq_lem_6810 s hd).continuousAt, complex_analytic_eventually_lem_42 hc hd⟩).eventually hG)
        ⟨Set.mem_univ _, hz⟩

end CombinatoricsGraphNs334.System
