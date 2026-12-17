import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.MvPowerSeries.Basic
import Proofs.Matrix.MatrixComplexComputable2

section

namespace AuxNs2315

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def auxDef_10911 (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def AuxNs6518 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * auxDef_10911 d ξ) (F ξ)

def AuxNs4501 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def AuxNs5558 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, AuxNs6518 H a F ∧ ∀ d, AuxNs4501 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  aux_sym_5335 : Fintype.card σ ≤ B
  aux_sym_3852 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  fld_1919 : reduced ⊆ domain
  aux_sym_3319 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  aux_sym_1989 : ∀ s i, AuxNs5558 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ aux_sym_444 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' aux_sym_444
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ aux_sym_444 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' aux_sym_444
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def aux_decl_194 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def AuxNs4911 (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def auxDef_5007 (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def mvpolyLinearMapComplexDef_6 : Prop :=
  ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (aux_decl_865 B) ∧ ∀ p ∈ X.aux_decl_194, eval (L p) P = 0

def mvpolyComplexCoeffDef_16 : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.auxDef_5007 y → X.AuxNs4911 y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (aux_decl_865 B) ∧
      G.coeff (Finsupp.single none (aux_decl_865 B)) ≠ 0 ∧ ∀ p ∈ X.aux_decl_194,
        eval (fun o => p (o.elim f y)) G = 0

def numberFieldFinrankRingHomDef_48 : Prop :=
  ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B →
    X.auxDef_5007 y →
  (∀ j, X.AuxNs4911 y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J →
    L) (w : κ → L),
    ∀ p ∈ X.aux_decl_194, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + auxDef_629 B * finrank ℚ L

end AuxNs2315

end

namespace AuxNs2315.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def aux_decl_843 (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.aux_decl_194

private def aux_sym_7565 (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) :
    Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem aux_mem_lem_2452 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    aux_sym_7565 X y f s x ∈ X.aux_decl_843 y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem aux_lem_15611 {p : Option κ → ℂ} (hp : p ∈ X.aux_decl_843 y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ aux_sym_7565 X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', aux_sym_444, h_step_26704, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', aux_sym_444), mul_ne_zero hc hc', h_step_26704, funext fun o => by simp [aux_sym_7565, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem aux_lem_28993 {p : Option κ → ℂ} (hp : p ∈ X.aux_decl_843 y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ aux_sym_7565 X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨aux_sym_444, h_step_26704, c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', aux_sym_444), h_step_26704, funext fun o => by simp [aux_sym_7565, h, mul_assoc]⟩

private theorem complex_analytic_lem_23 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (aux_sym_7565 X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (aux_sym_5420 s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem eventually_nhds_mem_of_complex_lem_3 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, aux_sym_7565 X y f s z ∈ X.aux_decl_843 y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using aux_mem_lem_2452 h1
      h2

private theorem norm_eq_of_complex_lem_18 (s : S) (x : ℂ × (σ → ℂ)) :
    ‖aux_sym_7565 X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem norm_eq_of_complex_lem_8 (s : S) (x : ℂ × (σ → ℂ)) :
    ‖aux_sym_7565 X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem AuxNs4911.aux_sym_356 (hf : X.AuxNs4911 y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem norm_le_of_complex_compact_lem_2 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((aux_sym_5420 s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem complex_analytic_eq_zero_lem_5 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hy : X.auxDef_5007 y) {j : ι}
    (hf : X.AuxNs4911 y j) :
    ∀ p ∈ X.aux_decl_843 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.aux_decl_843 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := aux_lem_15611 hp
  have hd := X.fld_1919 hξ
  refine ⟨aux_sym_7565 X y f s, (c, ξ), complex_analytic_lem_23 aux_sym_5420 s hd, rfl, eventually_nhds_mem_of_complex_lem_3 hc hd, ?_⟩
  rintro ⟨a, w⟩ aux_sym_6589
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ :=
    fun i =>
    (analyticAt_pi_iff.1 (aux_sym_5420 s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 :=
    fun l => by
    have := congrFun aux_sym_6589 l
    rw [show fderiv ℂ (aux_sym_7565 X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.aux_sym_356 s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem aux_lem_7012 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.auxDef_5007 y)
    (hf : X.AuxNs4911 y f) :
    ∀ p ∈ X.aux_decl_843 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.aux_decl_843 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  complex_analytic_eq_zero_lem_5 aux_sym_5420 hy hf

theorem ne_zero_of_complex_option_lem (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.AuxNs4911 y (o.elim f y)) :
      ∀ p ∈ closure (X.aux_decl_843 y f), p o ≠ 0 → p ∈ X.aux_decl_843 y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, h_step_39298⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm h_step_50450 using fun s => norm_le_of_complex_compact_lem_2 aux_sym_5420 s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter
      (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s,
    aux_sym_7565 X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (complex_analytic_lem_23 aux_sym_5420 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨h_step_39298, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact aux_mem_lem_2452 (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨aux_sym_1386, aux_sym_5010⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := aux_lem_15611 hq
    rw [norm_eq_of_complex_lem_18] at aux_sym_1386 aux_sym_5010
    rw [aux_sym_7565, norm_mul, mul_left_comm] at aux_sym_1386
    have hxK := h2 s _ hx (le_of_mul_le_mul_left aux_sym_1386.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (h_step_50450 s _ hxK) (norm_nonneg _)).trans aux_sym_5010.le

theorem ne_zero_of_complex_lem_51 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hf : X.AuxNs4911 y f) :
    ∀ p ∈ closure (X.aux_decl_843 y f), p none ≠ 0 → p ∈ X.aux_decl_843 y f :=
  ne_zero_of_complex_option_lem aux_sym_5420 none hf

theorem aux_sym_385 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.AuxNs4911 y f) :
    ∃ C : ℝ, ∀ p ∈ X.aux_decl_843 y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, h_step_50450⟩ := norm_le_of_complex_compact_lem_2 aux_sym_5420 s hK hd h1
    obtain ⟨C, hC⟩ :=
      hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((aux_sym_5420 s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have h_step_48506 := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ h_step_48506).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (h_step_50450 ξ h_step_48506) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := aux_lem_15611 hp
  rw [norm_eq_of_complex_lem_18, norm_eq_of_complex_lem_8, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem eventually_nhds_eq_zero_of_mvpoly_lem_2 (aux_sym_5420 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.aux_decl_843 y f, (∀ᶠ q in 𝓝[X.aux_decl_843 y f] p, eval q G = 0) → ∀ q ∈ X.aux_decl_843 y f,
      eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := aux_lem_15611 hp
  obtain ⟨z, hz, rfl⟩ := aux_lem_28993 hq s
  have hd := X.fld_1919 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (aux_sym_7565 X y f s x) G) (Set.univ ×ˢ X.domain) :=
    fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (complex_analytic_lem_23 aux_sym_5420 s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(complex_analytic_lem_23 aux_sym_5420 s hd).continuousAt, eventually_nhds_mem_of_complex_lem_3 hc hd⟩).eventually hG)
        ⟨Set.mem_univ _, hz⟩

end AuxNs2315.System
