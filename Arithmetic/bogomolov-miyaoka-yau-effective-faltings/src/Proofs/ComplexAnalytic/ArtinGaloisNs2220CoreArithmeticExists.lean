import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace ConvexMeasureNs1102

variable (G : CoreArithmeticNs3974)

lemma core_arithmetic_exists_of_abs_lem (a : G.K) : ∃ f : ℂ → ℂ, G.ι a = f :=
  Filter.Germ.inductionOn (p := fun x => ∃ f : ℂ → ℂ, x = f) (G.ι a) fun f => ⟨f, rfl⟩

lemma complex_analytic_mem_lem_128 {a : G.K} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : G.ι a = f) :
    a ∈ G.O :=
  (G.mem a).2 ⟨f, hf, h⟩

lemma polynomial_rings_ne_zero_lem_488 (x : G.O) (hx : G.ev x ≠ 0) : IsUnit x := by
  obtain ⟨f, hf, hxf⟩ := (G.mem x).1 x.2
  have h0 : f 0 ≠ 0 := by rwa [← G.value x f hf hxf]
  have hx0 : (x : G.K) ≠ 0 := by
    intro h
    apply hx
    rw [show x = 0 from Subtype.ext h, map_zero]
  have coeff_ne_zero_of_val_lem : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  have h1 : G.ι (x : G.K)⁻¹ * G.ι x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have h2 : G.ι x * ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
    rw [hxf, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [coeff_ne_zero_of_val_lem] with z hz
    simp [hz]
  have hinv : G.ι (x : G.K)⁻¹ = ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    left_inv_eq_right_inv h1 h2
  have hxy : x * ⟨_, complex_analytic_mem_lem_128 G (hf.inv h0) hinv⟩ = 1 :=
    Subtype.ext (by simp [mul_inv_cancel₀ hx0])
  exact ⟨⟨x, _, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

lemma core_arithmetic_eventually_lem_38 {x : G.O} (hx : IsUnit x) : G.ev x ≠ 0 := (hx.map G.ev).ne_zero

lemma val_eq_lem_416 {b : G.K} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0)
    (h : G.ι b = g) : G.O.valuation b = 1 := by
  have hu := polynomial_rings_ne_zero_lem_488 G ⟨b, complex_analytic_mem_lem_128 G hg h⟩ (by rwa [G.value _ g hg h])
  exact (G.O.valuation_eq_one_iff _).1 hu

def schemesCurvesDef_228 : G.O := ⟨G.s, (G.mem _).2 ⟨id, analyticAt_id, G.coord⟩⟩

lemma complex_analytic_ne_zero_lem_12 : G.ev (schemesCurvesDef_228 G) = 0 := G.value (schemesCurvesDef_228 G) id analyticAt_id G.coord

lemma complex_analytic_exists_lem_50 : schemesCurvesDef_228 G ≠ 0 := fun h => G.s.ne_zero (congrArg Subtype.val h)

lemma sum_eq_lem_1494 (x : G.O) (hx : x ≠ 0) : ∃ (k : ℕ) (u : G.Oˣ), x = schemesCurvesDef_228 G ^ k * u := by
  obtain ⟨f, hf, hxf⟩ := (G.mem x).1 x.2
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro htop
    apply hx
    apply Subtype.ext
    apply G.ι.injective
    rw [hxf, ZeroMemClass.coe_zero, map_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact (analyticOrderAt_eq_top.1 htop).filter_mono nhdsWithin_le_nhds
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.1 htop
  obtain ⟨b, hb⟩ := (G.range g).2 hg.meromorphicAt
  have hu := polynomial_rings_ne_zero_lem_488 G ⟨b, complex_analytic_mem_lem_128 G hg hb⟩ (by rwa [G.value _ g hg hb])
  refine ⟨analyticOrderNatAt f 0, hu.unit, Subtype.ext (G.ι.injective ?_)⟩
  have hc : ((schemesCurvesDef_228 G ^ analyticOrderNatAt f 0 * hu.unit : G.O) : G.K)
      = (G.s : G.K) ^ analyticOrderNatAt f 0 * b := by simp [schemesCurvesDef_228]
  rw [hc, map_mul, map_pow, G.coord, hb, hxf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul,
    Filter.Germ.coe_eq]
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
  simp [hz]

lemma irred_ne_zero_lem : Irreducible (schemesCurvesDef_228 G) := by
  refine ⟨fun h => core_arithmetic_eventually_lem_38 G h (complex_analytic_ne_zero_lem_12 G), fun a b hab => ?_⟩
  by_contra hc
  push Not at hc
  have ha0 : a ≠ 0 := by rintro rfl; exact complex_analytic_exists_lem_50 G (by simpa using hab)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; exact complex_analytic_exists_lem_50 G (by simpa using hab)
  obtain ⟨i, u, hu⟩ := sum_eq_lem_1494 G a ha0
  obtain ⟨j, v, core_arithmetic_eq_lem_15176⟩ := sum_eq_lem_1494 G b polynomial_rings_eq_lem_496
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    cases i with
    | zero => exact absurd (by simp [hu]) hc.1
    | succ i' => exact ⟨i', rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => exact absurd (by simp [core_arithmetic_eq_lem_15176]) hc.2
    | succ j' => exact ⟨j', rfl⟩
  have h1 : schemesCurvesDef_228 G * 1 = schemesCurvesDef_228 G * (schemesCurvesDef_228 G * (schemesCurvesDef_228 G ^ i * schemesCurvesDef_228 G ^ j * u * v)) := by
    rw [mul_one]; nth_rewrite 1 [hab]; rw [hu, core_arithmetic_eq_lem_15176]; ring
  have h2 := congrArg G.ev (mul_left_cancel₀ (complex_analytic_exists_lem_50 G) h1)
  simp [complex_analytic_ne_zero_lem_12] at h2

lemma matrix_linear_eq_lem_2910 : IsDiscreteValuationRing G.O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨schemesCurvesDef_228 G, irred_ne_zero_lem G, fun {x} hx => by
      obtain ⟨k, u, h⟩ := sum_eq_lem_1494 G x hx
      exact ⟨k, u, h.symm⟩⟩

lemma complex_analytic_exists_lem_88 (a : G.K) (ha : a ≠ 0) : ∃ (n : ℤ) (u : G.Oˣ), a = (G.s : G.K) ^ n * u := by
  obtain ⟨f, hf⟩ := core_arithmetic_exists_of_abs_lem G a
  obtain ⟨m, hm⟩ := (G.range f).1 ⟨a, hf⟩
  have hmem : (G.s : G.K) ^ m * a ∈ G.O := by
    refine complex_analytic_mem_lem_128 G hm ?_
    rw [map_mul, map_pow, G.coord, hf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul]
    congr 1
    funext z
    simp
  have hx : (⟨_, hmem⟩ : G.O) ≠ 0 := fun h =>
    mul_ne_zero (pow_ne_zero _ G.s.ne_zero) ha (congrArg Subtype.val h)
  obtain ⟨k, u, hu⟩ := sum_eq_lem_1494 G _ hx
  have hu' : (G.s : G.K) ^ m * a = (G.s : G.K) ^ k * u := by
    simpa [schemesCurvesDef_228] using congrArg Subtype.val hu
  refine ⟨(k : ℤ) - m, u, ?_⟩
  rw [zpow_sub₀ G.s.ne_zero, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ G.s.ne_zero), mul_comm, hu']

lemma val_exists_lem_102 (a : G.K) (ha : a ≠ 0) :
    ∃ (n : ℤ), G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ) := by
  obtain ⟨n, u, rfl⟩ := complex_analytic_exists_lem_88 G a ha
  refine ⟨n, ?_⟩
  rw [map_mul, G.O.valuation_unit u, mul_one, Units.val_zpow_eq_zpow_val]

lemma tendsto_prime_eq_lem_2 (N : ℕ) (hN : 0 < N) :
    Tendsto (fun z : ℂ => z ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [zero_pow hN.ne'] using this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact pow_ne_zero _ hz

lemma tot_deg_exists_of_mvpoly_poly_lem_2 (N : ℕ) (hN : 0 < N) (a : G.K) :
    ∃ b, G.ι b = (G.ι a).compTendsto (fun z : ℂ => z ^ N) (tendsto_prime_eq_lem_2 N hN) := by
  obtain ⟨f, hf⟩ := core_arithmetic_exists_of_abs_lem G a
  have hm0 : MeromorphicAt f 0 := (G.range f).1 ⟨a, hf⟩
  obtain ⟨b, hb⟩ := (G.range _).2 (MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z ^ N) (x := 0)
    (by simpa [zero_pow hN.ne'] using hm0) (by fun_prop))
  exact ⟨b, by rw [hb, hf, Filter.Germ.coe_compTendsto]⟩

def tau_2 (N : ℕ) (hN : 0 < N) : G.K →+* G.K where
  toFun a := (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN a).choose
  map_one' := G.ι.injective <| by
    rw [(tot_deg_exists_of_mvpoly_poly_lem_2 G N hN 1).choose_spec, map_one]; rfl
  map_mul' a b := G.ι.injective <| by
    rw [(tot_deg_exists_of_mvpoly_poly_lem_2 G N hN _).choose_spec, map_mul, map_mul, (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN a).choose_spec,
      (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl
  map_zero' := G.ι.injective <| by
    rw [(tot_deg_exists_of_mvpoly_poly_lem_2 G N hN 0).choose_spec, map_zero]; rfl
  map_add' a b := G.ι.injective <| by
    rw [(tot_deg_exists_of_mvpoly_poly_lem_2 G N hN _).choose_spec, map_add, map_add, (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN a).choose_spec,
      (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl

lemma complex_analytic_eq_lem_764 (N : ℕ) (hN : 0 < N) (a : G.K) (f : ℂ → ℂ) (h : G.ι a = f) :
    G.ι (tau_2 G N hN a) = (fun s => f (s ^ N) : ℂ → ℂ) := by
  change G.ι (tot_deg_exists_of_mvpoly_poly_lem_2 G N hN a).choose = _
  rw [(tot_deg_exists_of_mvpoly_poly_lem_2 G N hN a).choose_spec, h, Filter.Germ.coe_compTendsto]
  rfl

lemma val_lt_lem_242 (N : ℕ) (hN : 0 < N) : tau_2 G N hN G.s = (G.s : G.K) ^ N := by
  apply G.ι.injective
  rw [complex_analytic_eq_lem_764 G N hN _ id G.coord, map_pow, G.coord, ← Filter.Germ.coe_pow]
  rfl

lemma val_eq_lem_156 (N : ℕ) (hN : 0 < N) (u : G.Oˣ) :
    G.O.valuation (tau_2 G N hN u) = 1 := by
  obtain ⟨g, hg, h_step_hyp_2964⟩ := (G.mem u).1 (u : G.O).2
  have h0 : g 0 ≠ 0 := by rw [← G.value _ g hg h_step_hyp_2964]; exact core_arithmetic_eventually_lem_38 G u.isUnit
  refine val_eq_lem_416 G (g := fun s => g (s ^ N)) ?_ ?_ (complex_analytic_eq_lem_764 G N hN _ g h_step_hyp_2964)
  · exact hg.comp_of_eq (by fun_prop) (by simp [zero_pow hN.ne'])
  · simpa [zero_pow hN.ne'] using h0

lemma val_eq_lem_254 (N : ℕ) (hN : 0 < N) (a : G.K) :
    G.O.valuation (tau_2 G N hN a) = G.O.valuation a ^ N := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hN.ne']
  obtain ⟨n, u, rfl⟩ := complex_analytic_exists_lem_88 G a ha
  rw [map_mul, map_zpow₀, val_lt_lem_242, map_mul, map_mul, val_eq_lem_156, G.O.valuation_unit,
    mul_one, mul_one]
  simp only [map_zpow₀, map_pow]
  rw [← zpow_natCast, ← zpow_natCast (_ ^ n), ← zpow_mul, ← zpow_mul, mul_comm]

lemma complex_analytic_exists_lem_18 (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ)
    (hρ : ∀ a, MeromorphicAt (fun s => ρ s a) 0) : ∃ ρ', G.CoreArithmeticNs3258 ρ 1 ρ' := by
  have hex : ∀ a, ∃ b, G.ι b = (fun s => ρ (s ^ 1) a : ℂ → ℂ) := fun a =>
    (G.range _).2 (by simpa only [pow_one] using hρ a)
  let ρ' : R →+* G.K :=
    { toFun a := (hex a).choose
      map_one' := G.ι.injective <| by
        rw [(hex 1).choose_spec, map_one, ← Filter.Germ.coe_one]
        congr 1; funext s; simp
      map_mul' a b := G.ι.injective <| by
        rw [(hex _).choose_spec, map_mul, (hex a).choose_spec, (hex b).choose_spec,
          ← Filter.Germ.coe_mul]
        congr 1; funext s; simp
      map_zero' := G.ι.injective <| by
        rw [(hex 0).choose_spec, map_zero, ← Filter.Germ.coe_zero]
        congr 1; funext s; simp
      map_add' a b := G.ι.injective <| by
        rw [(hex _).choose_spec, map_add, (hex a).choose_spec, (hex b).choose_spec,
          ← Filter.Germ.coe_add]
        congr 1; funext s; simp }
  exact ⟨ρ', fun a => (hex a).choose_spec⟩

end ConvexMeasureNs1102

theorem ConvexMeasureNs1102 : IsConvexMeasureEqPred240 := by
  intro G
  open ConvexMeasureNs1102 in
  refine ⟨⟨matrix_linear_eq_lem_2910 G, fun c => ?_, fun z => ?_, ?_⟩, ?_, val_exists_lem_102 G,
    fun N hN => ⟨tau_2 G N hN, fun a f h => complex_analytic_eq_lem_764 G N hN a f h, val_eq_lem_254 G N hN⟩,
    fun R _ ρ hρ => complex_analytic_exists_lem_18 G R ρ hρ⟩
  · have hden : G.O.valuation (c.den : G.K) = 1 := by
      have hu : IsUnit (c.den : G.O) := polynomial_rings_ne_zero_lem_488 G _ (by simp)
      simpa using (G.O.valuation_eq_one_iff _).1 hu
    rw [Rat.cast_def, div_eq_mul_inv]
    refine mul_mem (intCast_mem G.O c.num) (G.O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hden, inv_one]
  · obtain ⟨a, ha⟩ := (G.range fun _ => z).2 analyticAt_const.meromorphicAt
    exact ⟨⟨a, complex_analytic_mem_lem_128 G analyticAt_const ha⟩, G.value _ _ analyticAt_const ha⟩
  · ext x
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => core_arithmetic_eventually_lem_38 G hu h, fun h => by_contra fun h' => h (polynomial_rings_ne_zero_lem_488 G x h')⟩
  · exact (G.O.valuation_lt_one_iff (schemesCurvesDef_228 G)).1
      ((IsLocalRing.mem_maximalIdeal _).2 fun h => core_arithmetic_eventually_lem_38 G h (complex_analytic_ne_zero_lem_12 G))

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
