import Mathlib.Topology.Algebra.Module.Cardinality
import Proofs.Matrix.MatrixDetFinrankMem2

section

namespace aux_sym_4781.AuxNs5210.AuxNs43

open NumberField Matrix Complex MvPolynomial

def complexDef_224 {ι : Type} (x y : ι → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ x = c • y

end aux_sym_4781.AuxNs5210.AuxNs43

namespace aux_sym_4781.AuxNs5210.AuxNs43

open Matrix Complex Filter Topology Polynomial

variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure AuxNs1149 (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  aux_sym_1139 : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, complexDef_224 (f z) (f w) ↔ π z = π w
  aux_sym_8220 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  aux_sym_1588 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def complexEventuallyNhdsDef_5 (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end aux_sym_4781.AuxNs5210.AuxNs43

section
open aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs5210.AuxNs43

open Matrix Complex Filter Topology Polynomial

variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A]
    [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem of_complex_lem_544 {x y : ι → ℂ} (h : complexDef_224 x y) : complexDef_224 y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem of_complex_lem_165 {x y z : ι → ℂ} (h : complexDef_224 x y) (k : complexDef_224 y z) :
    complexDef_224 x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem eq_of_complex_lem_38 {x y : ι → ℂ} (h : complexDef_224 x y) (i : ι) :
    (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0,
    mul_one]

theorem complex_analytic_ne_zero_lem_8 (h : AuxNs1149 π f) (z₀ : ν → ℂ) :
    ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have aux_sym_10778 : AnalyticAt ℂ f z₀ :=
    complex_of_deriv_lem_2 isOpen_univ h.diff.differentiableOn z₀ trivial
  have aux_sym_5436 : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 aux_sym_10778 i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (aux_sym_5436.inv hi).smul aux_sym_10778
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [aux_sym_5436.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (aux_sym_5436.differentiableAt.hasFDerivAt.fun_smul
    ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.aux_sym_8220 z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have aux_sym_10696 : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have aux_sym_5214 : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν →
    ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have aux_sym_9065 : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := aux_sym_10696.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, aux_sym_9065.localInverse aux_sym_5214 n0 ∘ L, hi, ?_, ?_⟩
  · have := (aux_sym_9065.to_localInverse aux_sym_5214 n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (aux_sym_9065.hasStrictFDerivAt' aux_sym_5214 n0).eventually_left_inverse
    subst hch
    exact this

theorem AuxNs1149.aux_lem_12211 (h : AuxNs1149 π f) : complexEventuallyNhdsDef_5 π := by
  obtain ⟨i, G, -, -, e⟩ := complex_analytic_ne_zero_lem_8 h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [eq_of_complex_lem_38 ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end aux_sym_4781.AuxNs5210.AuxNs43

end

end

section

namespace aux_sym_4781.AuxNs5210.AuxNs271

open Filter Topology
variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']

theorem eq_zero_of_norm_lem_2 [NormedSpace ℝ E'] {S : AddSubgroup (E × E')}
    (n : {b | (0, b) ∈ S}.Countable)
    {b : E'} (h : ∀ s : ℝ, (0, s • b) ∈ S) : b = 0 := by
  by_contra h0
  exact Set.not_countable_univ (α := ℝ) (n.preimage_of_injOn (f := fun s : ℝ => s • b)
    (smul_left_injective ℝ h0).injOn |>.mono fun s _ => h s)

theorem mem_of_compact_norm_lem [NormedSpace ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E']
    {S : AddSubgroup (E × E')} (c : IsClosed (S : Set (E × E'))) {C : Set E'} (k : IsCompact C)
    (o : ∀ a, ∃ b ∈ C, (a, b) ∈ S) (n : {b | (0, b) ∈ S}.Countable) (a : E) :
    ∃ b, ∀ s : ℝ, s • (a, b) ∈ S := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, fun s => by rw [Prod.mk_zero_zero, smul_zero]; exact S.zero_mem⟩
  have t0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • a) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  choose b₀ aux_sym_5336 aux_sym_5555 using fun n : ℕ => o ((1 / ((n : ℝ) + 1)) • a)
  obtain ⟨y, -, φ, hφ, aux_sym_6691⟩ := k.tendsto_subseq aux_sym_5336
  have aux_sym_5404 : ((0 : E), y) ∈ S := c.mem_of_tendsto
    ((t0.comp hφ.tendsto_atTop).prodMk_nhds aux_sym_6691) (Eventually.of_forall fun n => aux_sym_5555 _)
  let g : ℕ → E × E' := fun n => ((1 / ((φ n : ℝ) + 1)) • a, b₀ (φ n) - y)
  have g1 (n) : g n ∈ S := by simpa [g] using S.sub_mem (aux_sym_5555 (φ n)) aux_sym_5404
  have g2 : Tendsto g atTop (𝓝 0) :=
    (t0.comp hφ.tendsto_atTop).prodMk_nhds (tendsto_sub_nhds_zero_iff.2 aux_sym_6691)
  have aux_sym_8244 (n) : g n ≠ 0 := fun e =>
    smul_ne_zero (by positivity : 1 / ((φ n : ℝ) + 1) ≠ 0) a0 (congrArg Prod.fst e)
  have := FiniteDimensional.proper_real (E × E')
  have hK : IsCompact (Metric.sphere (0 : E × E') 1 ∩ Prod.fst ⁻¹' (Submodule.span ℝ {a})) :=
    (isCompact_sphere _ _).inter_right
      ((Submodule.closed_of_finiteDimensional _).preimage continuous_fst)
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, ψ, hψ, hw⟩ := hK.tendsto_subseq (x := fun n => ‖g n‖⁻¹ • g n) fun n =>
    ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (aux_sym_8244 n)), Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))⟩
  have key := AuxNs43.mem_of_tendsto_nhds_lem_8 c (fun n => g1 (ψ n)) (fun n =>
    norm_pos_iff.2 (aux_sym_8244 (ψ n)))
    (tendsto_zero_iff_norm_tendsto_zero.1 (g2.comp hψ.tendsto_atTop)) hw
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 aux_sym_2416
  have t1 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    have : w.2 = 0 := eq_zero_of_norm_lem_2 n fun s => by
      have := key s
      rwa [← Prod.mk.eta (p := w), ← ht, Prod.smul_mk, smul_zero] at this
    rw [show w = 0 from Prod.ext ht.symm this] at aux_sym_3055
    simp at aux_sym_3055
  refine ⟨t⁻¹ • w.2, fun s => ?_⟩
  have := key (s * t⁻¹)
  rwa [mul_smul, ← Prod.mk.eta (p := w), ← ht, Prod.smul_mk t⁻¹, inv_smul_smul₀ t1] at this

theorem linear_map_mem_of_compact_norm_lem_2 [NormedSpace ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E']
    {S : AddSubgroup (E × E')} (c : IsClosed (S : Set (E × E'))) {C : Set E'} (k : IsCompact C)
    (o : ∀ a, ∃ b ∈ C, (a, b) ∈ S) (n : {b | (0, b) ∈ S}.Countable) :
    ∃ L : E →ₗ[ℝ] E', ∀ a, (a, L a) ∈ S := by
  choose T hT using mem_of_compact_norm_lem c k o n
  have aux_sym_1952 (a b) (h : ∀ s : ℝ, s • (a, b) ∈ S) : T a = b :=
    sub_eq_zero.1 (eq_zero_of_norm_lem_2 n fun s => by
      simpa [smul_sub] using S.sub_mem (hT a s) (h s))
  refine ⟨⟨⟨T, fun a b => aux_sym_1952 _ _ fun s => ?_⟩, fun t a => aux_sym_1952 _ _ fun s => ?_⟩, fun a => ?_⟩
  · simpa [smul_add] using S.add_mem (hT a s) (hT b s)
  · simpa [mul_smul] using hT a (s * t)
  · have := hT a 1
    rwa [one_smul] at this

theorem complex_dist_eq_zero_lem_3 {f : ℂ → ℂ} {r : ℝ} (aux_sym_6612 : 0 < r) (h : AnalyticOnNhd ℂ f
    (Metric.ball 0 r))
    (z : ∀ t : ℝ, |t| < r → f t = 0) : ∀ s ∈ Metric.ball (0 : ℂ) r, f s = 0 := by
  refine h.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self aux_sym_6612) ?_
  have t : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx⟩
  refine t.frequently (Eventually.frequently (Eventually.filter_mono nhdsWithin_le_nhds ?_))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) aux_sym_6612] with x hx
  exact z x (by simpa using hx)

theorem eventually_nhds_eq_zero_of_complex_lem {F : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ F 0)
    (z : ∀ᶠ p : ℝ × ℝ in 𝓝 0, F (p.1, p.2) = 0) : ∀ᶠ p in 𝓝 0, F p = 0 := by
  obtain ⟨r₁, a₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  obtain ⟨r₂, a₂, h₂⟩ := Metric.eventually_nhds_iff_ball.1 z
  have aux_sym_6612 : 0 < min r₁ r₂ := lt_min a₁ a₂
  have aux_sym_5420 (s t : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (min r₁ r₂)) (ht : t ∈ Metric.ball (0 : ℂ)
    (min r₁ r₂)) :
      AnalyticAt ℂ F (s, t) := h₁ _ (by
    rw [mem_ball_zero_iff] at hs ht ⊢
    exact max_lt (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) aux_sym_6612] with p hp
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, ← mem_ball_zero_iff, ← mem_ball_zero_iff] at hp
  refine complex_dist_eq_zero_lem_3 (f := fun s => F (s, p.2)) aux_sym_6612
    (fun s hs => (aux_sym_5420 s p.2 hs hp.2).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
    (fun s hs => ?_) p.1 hp.1
  refine complex_dist_eq_zero_lem_3 (f := fun t => F (s, t)) aux_sym_6612
    (fun t ht => (aux_sym_5420 s t (by
      simpa using hs) ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
    (fun t ht => h₂ (s, t) ?_) p.2 hp.2
  rw [mem_ball_zero_iff]
  exact max_lt (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))

theorem matrix_complex_eq_of_linear_map_lem {I ν J : Type} [Fintype I] [Fintype ν] [Finite J] (L : (I →
    ℂ) →ₗ[ℝ] ν → ℂ)
    {Φ : J → (I → ℂ) × (ν → ℂ) → ℂ} {a : I → ℂ} (h : ∀ j, AnalyticAt ℂ (Φ j) (a, L a))
    (z : ∀ᶠ x in 𝓝 a, ∀ j, Φ j (x, L x) = 0) {U : Set (ν → ℂ)} (u : U ∈ 𝓝 (L a))
    (n : {b ∈ U | ∀ j, Φ j (a, b) = 0}.Countable) : ∃ M : Matrix ν I ℂ, ∀ x, L x = M.mulVec x := by
  classical
  have hI (x : I → ℂ) : L (Complex.I • x) = Complex.I • L x := by
    let β : ℂ × ℂ → (I → ℂ) × (ν → ℂ) := fun p =>
      (a + p.1 • x + p.2 • Complex.I • x, L a + p.1 • L x + p.2 • L (Complex.I • x))
    have h_step_7396 : AnalyticAt ℂ β 0 := by
      refine AnalyticAt.prod ?_ ?_ <;>
      exact (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add
        (analyticAt_snd.smul analyticAt_const)
    have h_step_31829 : β 0 = (a, L a) := by simp [β]
    have t : Tendsto (fun p : ℝ × ℝ => a + p.1 • x + p.2 • Complex.I • x) (𝓝 0) (𝓝 a) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have e (j) : ∀ᶠ p in 𝓝 0, Φ j (β p) = 0 :=
      eventually_nhds_eq_zero_of_complex_lem (F := fun p => Φ j (β p)) ((h j).comp_of_eq h_step_7396 h_step_31829)
        ((t.eventually z).mono fun p hp => by
        have := hp j
        rw [map_add, map_add, map_smul, map_smul] at this
        simpa only [β, Complex.coe_smul] using this)
    have t₂ : Tendsto (fun s : ℂ => (s, Complex.I * s)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    let w := L x + Complex.I • L (Complex.I • x)
    have t₃ : Tendsto (fun s : ℂ => L a + s • w) (𝓝 0) (𝓝 (L a)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have aux_sym_10214 (s : ℂ) : β (s, Complex.I * s) = (a, L a + s • w) := by
      refine Prod.ext ?_ ?_
      · change a + s • x + (Complex.I * s) • Complex.I • x = a
        rw [smul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_smul, add_neg_cancel_right]
      · change L a + s • L x + (Complex.I * s) • L (Complex.I • x) = L a + s • w
        simp only [w, smul_add, smul_smul, add_assoc, mul_comm]
    have e₂ : (fun s : ℂ => L a + s • w) ⁻¹' {b ∈ U | ∀ j, Φ j (a, b) = 0} ∈ 𝓝 0 := by
      filter_upwards [t₃.eventually u, t₂.eventually (eventually_all.2 e)] with s h₁ h₂
      exact ⟨h₁, fun j => aux_sym_10214 s ▸ h₂ j⟩
    have aux_sym_6643 : w = 0 := by
      by_contra aux_sym_6643
      have c := n.preimage_of_injOn (f := fun s : ℂ => L a + s • w)
        ((add_right_injective _).comp (smul_left_injective ℂ aux_sym_6643)).injOn
      obtain ⟨s, h₁, h₂⟩ := (c.dense_compl ℝ).inter_nhds_nonempty e₂
      exact h₁ h₂
    have := congrArg (Complex.I • ·) aux_sym_6643
    simp only [w, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at this
    exact (add_neg_eq_zero.1 this).symm
  have k : ∀ {κ : Type} (c : ℂ) (z : κ → ℂ), c • z = c.re • z + c.im • Complex.I • z :=
    fun c z => by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  refine ⟨LinearMap.toMatrix' ⟨L.toAddHom, fun c z => ?_⟩, fun z => by
    rw [LinearMap.toMatrix'_mulVec]; rfl⟩
  change L (c • z) = c • L z
  rw [k c z, k c (L z), map_add, map_smul, map_smul, hI]

end aux_sym_4781.AuxNs5210.AuxNs271

section
open aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs5210.AuxNs271

open Filter Topology Matrix MvPolynomial
variable {I ν ι A : Type} [Fintype I] [Fintype ν] [Fintype ι] [AddCommGroup A] {π : (ν → ℂ) →+ A}
  {f : (ν → ℂ) → ι → ℂ}

omit [Fintype ι] in
theorem aux_lem_3874 (d : AuxNs43.complexEventuallyNhdsDef_5 π) {T : Set A} (t : T.Finite) :
    (π ⁻¹' T).Countable := by
  rw [← Set.biUnion_preimage_singleton]
  refine t.countable.biUnion fun y _ => ?_
  have : DiscreteTopology (π ⁻¹' {y}) := discreteTopology_subtype_iff.2 fun x m => by
    rw [inf_principal_eq_bot]
    have k : Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_sub_right x).tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z a => sub_ne_zero.2 a⟩
    filter_upwards [k.eventually d] with z a b
    exact a (by rw [map_sub, show π z = y from b, show π x = y from m, sub_self])
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem ne_zero_of_complex_lem_41 (e : AuxNs43.AuxNs1149 π f) {R : Set ℂ} (r : R.Finite)
    (j : ι) :
    (π '' {w | f w j ≠ 0 ∧ ∀ i, f w i / f w j ∈ R}).Finite := by
  choose! g hg using fun y (h : ∃ w, AuxNs43.complexDef_224 y (f w)) => h
  refine ((Set.Finite.pi' fun _ : ι => r).image fun y => π (g y)).subset ?_
  rintro _ ⟨w, ⟨a, b⟩, rfl⟩
  have p : AuxNs43.complexDef_224 (fun i => f w i / f w j) (f w) :=
    ⟨(f w j)⁻¹, inv_ne_zero a, funext fun i => div_eq_inv_mul ..⟩
  exact ⟨_, b, (e.inj _ _).1 (AuxNs43.of_complex_lem_165 (AuxNs43.of_complex_lem_544 (hg _ ⟨w,
    p⟩)) p)⟩

omit [Fintype I] in
theorem eval_eq_zero_of_mvpoly_complex_lem_3 {P : MvPolynomial (Option I) ℂ} {t : I →
    ℂ} {z : ℂ} (h : eval (fun o => o.elim z t) P ≠ 0) :
    {z | eval (fun o => o.elim z t) P = 0}.Finite := by
  have k : ∀ z, (aeval (fun o : Option I => o.elim Polynomial.X fun i =>
    Polynomial.C (t i)) P).eval z =
      eval (fun o => o.elim z t) P := fun z => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    congr 2
    funext o
    cases o <;> simp
  simp only [← k] at h ⊢
  exact Polynomial.finite_setOfPred_isRoot fun o => h (by rw [o, Polynomial.eval_zero])

theorem aux_eq_zero_lem_875 (δ : (I → ℂ) →+ A) (h : (Set.range δ).Finite) (x : I → ℂ) :
    δ x = 0 := by
  have : Finite δ.range := h
  have n : (Nat.card δ.range : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := congrArg Subtype.val (card_nsmul_eq_zero' (x := δ.rangeRestrict
    ((Nat.card δ.range : ℂ)⁻¹ • x)))
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n] at this
  exact this

theorem matrix_complex_eq_of_mvpoly_lem_5 (e : AuxNs43.AuxNs1149 π f) (μ : (I → ℂ) →+ A) {τ : (I →
    ℂ) → I → ℂ} (a : AnalyticAt ℂ τ 0)
    (d : HasFDerivAt τ (ContinuousLinearMap.id ℂ _) 0) {P : MvPolynomial (Option I) ℂ} (n : P ≠ 0)
    (h : ∀ᶠ x in 𝓝 0, ∀ w i j, π w = μ x → f w j ≠ 0 →
      eval (fun o => o.elim (f w i / f w j) (τ x)) P = 0) :
    ∃ M : Matrix ν I ℂ, ∀ x, μ x = π (M *ᵥ x) := by
  obtain ⟨O, hO, h_step_54488, aux_sym_9333⟩ := eventually_nhds_iff.1 (h.and a.eventually_analyticAt)
  have st : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (I → ℂ) : (I → ℂ) →L[ℂ] I → ℂ) 0 := by
    have := a.hasStrictFDerivAt
    rwa [d.fderiv] at this
  obtain ⟨r, aux_sym_6612, hr⟩ :=
    Metric.mem_nhds_iff.1 (st.map_nhds_eq_of_equiv ▸ image_mem_map (h_step_54488.mem_nhds aux_sym_9333))
  obtain ⟨x₀, m₀, z, hz⟩ : ∃ x ∈ O, ∃ z, eval (fun o => o.elim z (τ x)) P ≠ 0 := by
    by_contra! k
    refine n (funext_set (fun o => o.elim Set.univ fun i => Metric.ball (τ 0 i) r) (fun o =>
      ?_) fun y m => ?_)
    · cases o
      exacts [Set.infinite_univ, infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ aux_sym_6612)]
    obtain ⟨x, p, q⟩ :=
      hr ((dist_pi_lt_iff aux_sym_6612).2 fun i => m (some i) trivial : y ∘ some ∈ Metric.ball _ _)
    have := k x p (y none)
    rw [q, show (fun o : Option I => o.elim (y none) (y ∘ some)) = y from funext fun o => by
      cases o <;> rfl]
      at this
    rw [this, map_zero]
  have aux_sym_10732 := eval_eq_zero_of_mvpoly_complex_lem_3 hz
  have aux_sym_5420 : ∀ i j, ∀ x ∈ O, ∀ w, f w j ≠ 0 → AnalyticAt ℂ (fun p : (I → ℂ) × (ν → ℂ) =>
      eval (fun o => o.elim (f p.2 i / f p.2 j) (τ p.1)) P) (x, w) := fun i j x m w k => by
    have aux_sym_10778 := (complex_of_deriv_lem_2 isOpen_univ e.diff.differentiableOn w
      trivial).comp
      (x := (x, w)) analyticAt_snd
    refine AnalyticAt.aeval_mvPolynomial (fun o => ?_) P
    cases o
    · exact (analyticAt_pi_iff.1 aux_sym_10778 i).div (analyticAt_pi_iff.1 aux_sym_10778 j) k
    · exact analyticAt_pi_iff.1 ((hO x m).2.comp (x := (x, w)) analyticAt_fst) _
  let S₀ := (π.comp (AddMonoidHom.snd (I → ℂ) _)).eqLocus (μ.comp (AddMonoidHom.fst _ (ν → ℂ)))
  obtain ⟨w₀, hw⟩ := e.aux_sym_1139 (μ x₀)
  obtain ⟨T, aux_sym_3610, hT⟩ : ∃ T : Set A, T.Finite ∧ ∀ b, (0, b) ∈ S₀.topologicalClosure → π b ∈ T := by
    refine ⟨_, (Set.finite_iUnion (ne_zero_of_complex_lem_41 e aux_sym_10732)).image (· - π w₀), fun b m =>
      ⟨π (b + w₀), ?_, by simp⟩⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (b + w₀))
    refine Set.mem_iUnion.2 ⟨j, _, ⟨hj, fun i => ?_⟩, rfl⟩
    have m' := add_mem m (S₀.le_topologicalClosure (show (x₀, w₀) ∈ S₀ from hw))
    rw [Prod.mk_add_mk, zero_add] at m'
    have ev : ∀ᶠ p : (I → ℂ) × (ν → ℂ) in 𝓝 (x₀, b + w₀), p.1 ∈ O ∧ f p.2 j ≠ 0 :=
      (continuous_fst.continuousAt.eventually (h_step_54488.mem_nhds m₀)).and
        ((((continuous_apply j).comp e.diff.continuous).comp
          continuous_snd).continuousAt.eventually_ne hj)
    exact tendsto_nhds_unique_of_frequently_eq (aux_sym_5420 i j x₀ m₀ _ hj).continuousAt tendsto_const_nhds
      (((mem_closure_iff_frequently.1 m').and_eventually ev).mono fun p k =>
        (hO _ k.2.1).1 _ i j k.1 k.2.2)
  obtain ⟨K, aux_sym_1123, hK⟩ := e.aux_sym_1588
  obtain ⟨L, hL⟩ := linear_map_mem_of_compact_norm_lem_2 S₀.isClosed_topologicalClosure aux_sym_1123 (fun x => by
    obtain ⟨w, p⟩ := e.aux_sym_1139 (μ x)
    obtain ⟨b, m, q⟩ := hK w
    exact ⟨b, m, S₀.le_topologicalClosure (q.symm.trans p)⟩)
      ((aux_lem_3874 e.aux_lem_12211 aux_sym_3610).mono hT)
  have eq : ∀ x, π (L x) = μ x :=
    fun x => sub_eq_zero.1 (aux_eq_zero_lem_875 (π.comp L.toAddMonoidHom - μ)
    (aux_sym_3610.subset (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, p⟩ := e.aux_sym_1139 (μ x)
      have := sub_mem (hL x) (S₀.le_topologicalClosure (show (x, w) ∈ S₀ from p))
      rw [Prod.mk_sub_mk, sub_self] at this
      have := hT _ this
      rwa [map_sub, p] at this)) x)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (L x₀))
  have aux_sym_4629 := (continuous_apply j).comp e.diff.continuous
  obtain ⟨M, hM⟩ :=
    matrix_complex_eq_of_linear_map_lem L (fun i => aux_sym_5420 i j x₀ m₀ _ hj) (U := {w | f w j ≠ 0}) (by
    filter_upwards [h_step_54488.mem_nhds m₀,
      (aux_sym_4629.comp L.continuous_of_finiteDimensional).continuousAt.eventually_ne hj] with x p q i
    exact (hO x p).1 _ i j (eq x) q) (aux_sym_4629.continuousAt.eventually_ne hj)
    ((aux_lem_3874 e.aux_lem_12211 (ne_zero_of_complex_lem_41 e aux_sym_10732 j)).mono fun w
      m => Set.mem_image_of_mem π m)
  exact ⟨M, fun x => by rw [← eq, hM]⟩

end aux_sym_4781.AuxNs5210.AuxNs271

end

end
