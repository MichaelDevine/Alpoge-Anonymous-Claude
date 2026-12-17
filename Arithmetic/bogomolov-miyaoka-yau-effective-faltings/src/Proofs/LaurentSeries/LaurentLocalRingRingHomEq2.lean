import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs3558

variable (G : AuxNs6829)

lemma aux_lem_93 (a : G.K) : ∃ f : ℂ → ℂ, G.ι a = f :=
  Filter.Germ.inductionOn (p := fun x => ∃ f : ℂ → ℂ, x = f) (G.ι a) fun f => ⟨f, rfl⟩

lemma mem_of_complex_analytic_lem {a : G.K} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : G.ι a = f) :
    a ∈ G.O :=
  (G.mem a).2 ⟨f, hf, h⟩

lemma aux_lem_31545 (x : G.O) (hx : G.ev x ≠ 0) : IsUnit x := by
  obtain ⟨f, hf, hxf⟩ := (G.mem x).1 x.2
  have h0 : f 0 ≠ 0 := by rwa [← G.value x f hf hxf]
  have hx0 : (x : G.K) ≠ 0 := by
    intro h
    apply hx
    rw [show x = 0 from Subtype.ext h, map_zero]
  have aux_sym_8036 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  have h1 : G.ι (x : G.K)⁻¹ * G.ι x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have h2 : G.ι x * ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
    rw [hxf, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [aux_sym_8036] with z hz
    simp [hz]
  have hinv : G.ι (x : G.K)⁻¹ = ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    left_inv_eq_right_inv h1 h2
  have hxy : x * ⟨_, mem_of_complex_analytic_lem G (hf.inv h0) hinv⟩ = 1 :=
    Subtype.ext (by simp [mul_inv_cancel₀ hx0])
  exact ⟨⟨x, _, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

lemma aux_ne_zero_lem_276 {x : G.O} (hx : IsUnit x) : G.ev x ≠ 0 := (hx.map G.ev).ne_zero

lemma aux_eq_lem_15137 {b : G.K} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0)
    (h : G.ι b = g) : G.O.valuation b = 1 := by
  have hu := aux_lem_31545 G ⟨b, mem_of_complex_analytic_lem G hg h⟩ (by rwa [G.value _ g hg h])
  exact (G.O.valuation_eq_one_iff _).1 hu

def aux_sym_2887 : G.O := ⟨G.s, (G.mem _).2 ⟨id, analyticAt_id, G.coord⟩⟩

lemma aux_eq_zero_lem_273 : G.ev (aux_sym_2887 G) = 0 := G.value (aux_sym_2887 G) id analyticAt_id G.coord

lemma aux_sym_4568 : aux_sym_2887 G ≠ 0 := fun h => G.s.ne_zero (congrArg Subtype.val h)

lemma aux_decl_758 (x : G.O) (hx : x ≠ 0) : ∃ (k : ℕ) (u : G.Oˣ), x = aux_sym_2887 G ^ k * u := by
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
  have hu := aux_lem_31545 G ⟨b, mem_of_complex_analytic_lem G hg hb⟩ (by rwa [G.value _ g hg hb])
  refine ⟨analyticOrderNatAt f 0, hu.unit, Subtype.ext (G.ι.injective ?_)⟩
  have hc : ((aux_sym_2887 G ^ analyticOrderNatAt f 0 * hu.unit : G.O) : G.K)
      = (G.s : G.K) ^ analyticOrderNatAt f 0 * b := by simp [aux_sym_2887]
  rw [hc, map_mul, map_pow, G.coord, hb, hxf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul,
    Filter.Germ.coe_eq]
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
  simp [hz]

lemma aux_lem_22180 : Irreducible (aux_sym_2887 G) := by
  refine ⟨fun h => aux_ne_zero_lem_276 G h (aux_eq_zero_lem_273 G), fun a b hab => ?_⟩
  by_contra hc
  push Not at hc
  have ha0 : a ≠ 0 := by rintro rfl; exact aux_sym_4568 G (by simpa using hab)
  have aux_sym_989 : b ≠ 0 := by rintro rfl; exact aux_sym_4568 G (by simpa using hab)
  obtain ⟨i, u, hu⟩ := aux_decl_758 G a ha0
  obtain ⟨j, v, aux_sym_6589⟩ := aux_decl_758 G b aux_sym_989
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    cases i with
    | zero => exact absurd (by simp [hu]) hc.1
    | succ i' => exact ⟨i', rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => exact absurd (by simp [aux_sym_6589]) hc.2
    | succ j' => exact ⟨j', rfl⟩
  have h1 : aux_sym_2887 G * 1 = aux_sym_2887 G * (aux_sym_2887 G * (aux_sym_2887 G ^ i * aux_sym_2887 G ^ j * u * v)) := by
    rw [mul_one]; nth_rewrite 1 [hab]; rw [hu, aux_sym_6589]; ring
  have h2 := congrArg G.ev (mul_left_cancel₀ (aux_sym_4568 G) h1)
  simp [aux_eq_zero_lem_273] at h2

lemma aux_lem_6978 : IsDiscreteValuationRing G.O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨aux_sym_2887 G, aux_lem_22180 G, fun {x} hx => by
      obtain ⟨k, u, h⟩ := aux_decl_758 G x hx
      exact ⟨k, u, h.symm⟩⟩

lemma aux_eq_lem_11223 (a : G.K) (ha : a ≠ 0) : ∃ (n : ℤ) (u : G.Oˣ), a = (G.s : G.K) ^ n * u := by
  obtain ⟨f, hf⟩ := aux_lem_93 G a
  obtain ⟨m, hm⟩ := (G.range f).1 ⟨a, hf⟩
  have hmem : (G.s : G.K) ^ m * a ∈ G.O := by
    refine mem_of_complex_analytic_lem G hm ?_
    rw [map_mul, map_pow, G.coord, hf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul]
    congr 1
    funext z
    simp
  have hx : (⟨_, hmem⟩ : G.O) ≠ 0 := fun h =>
    mul_ne_zero (pow_ne_zero _ G.s.ne_zero) ha (congrArg Subtype.val h)
  obtain ⟨k, u, hu⟩ := aux_decl_758 G _ hx
  have hu' : (G.s : G.K) ^ m * a = (G.s : G.K) ^ k * u := by
    simpa [aux_sym_2887] using congrArg Subtype.val hu
  refine ⟨(k : ℤ) - m, u, ?_⟩
  rw [zpow_sub₀ G.s.ne_zero, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ G.s.ne_zero), mul_comm, hu']

lemma aux_eq_lem_7264 (a : G.K) (ha : a ≠ 0) :
    ∃ (n : ℤ), G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ) := by
  obtain ⟨n, u, rfl⟩ := aux_eq_lem_11223 G a ha
  refine ⟨n, ?_⟩
  rw [map_mul, G.O.valuation_unit u, mul_one, Units.val_zpow_eq_zpow_val]

lemma tendsto_lem (N : ℕ) (hN : 0 < N) :
    Tendsto (fun z : ℂ => z ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [zero_pow hN.ne'] using this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact pow_ne_zero _ hz

lemma aux_lem_16945 (N : ℕ) (hN : 0 < N) (a : G.K) :
    ∃ b, G.ι b = (G.ι a).compTendsto (fun z : ℂ => z ^ N) (tendsto_lem N hN) := by
  obtain ⟨f, hf⟩ := aux_lem_93 G a
  have hm0 : MeromorphicAt f 0 := (G.range f).1 ⟨a, hf⟩
  obtain ⟨b, hb⟩ := (G.range _).2 (MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z ^ N) (x := 0)
    (by simpa [zero_pow hN.ne'] using hm0) (by fun_prop))
  exact ⟨b, by rw [hb, hf, Filter.Germ.coe_compTendsto]⟩

def aux_sym_358 (N : ℕ) (hN : 0 < N) : G.K →+* G.K where
  toFun a := (aux_lem_16945 G N hN a).choose
  map_one' := G.ι.injective <| by
    rw [(aux_lem_16945 G N hN 1).choose_spec, map_one]; rfl
  map_mul' a b := G.ι.injective <| by
    rw [(aux_lem_16945 G N hN _).choose_spec, map_mul, map_mul, (aux_lem_16945 G N hN a).choose_spec,
      (aux_lem_16945 G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl
  map_zero' := G.ι.injective <| by
    rw [(aux_lem_16945 G N hN 0).choose_spec, map_zero]; rfl
  map_add' a b := G.ι.injective <| by
    rw [(aux_lem_16945 G N hN _).choose_spec, map_add, map_add, (aux_lem_16945 G N hN a).choose_spec,
      (aux_lem_16945 G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl

lemma complex_eq_lem_560 (N : ℕ) (hN : 0 < N) (a : G.K) (f : ℂ → ℂ) (h : G.ι a = f) :
    G.ι (aux_sym_358 G N hN a) = (fun s => f (s ^ N) : ℂ → ℂ) := by
  change G.ι (aux_lem_16945 G N hN a).choose = _
  rw [(aux_lem_16945 G N hN a).choose_spec, h, Filter.Germ.coe_compTendsto]
  rfl

lemma aux_eq_lem_13383 (N : ℕ) (hN : 0 < N) : aux_sym_358 G N hN G.s = (G.s : G.K) ^ N := by
  apply G.ι.injective
  rw [complex_eq_lem_560 G N hN _ id G.coord, map_pow, G.coord, ← Filter.Germ.coe_pow]
  rfl

lemma aux_eq_lem_4595 (N : ℕ) (hN : 0 < N) (u : G.Oˣ) :
    G.O.valuation (aux_sym_358 G N hN u) = 1 := by
  obtain ⟨g, hg, h_step_2567⟩ := (G.mem u).1 (u : G.O).2
  have h0 : g 0 ≠ 0 := by rw [← G.value _ g hg h_step_2567]; exact aux_ne_zero_lem_276 G u.isUnit
  refine aux_eq_lem_15137 G (g := fun s => g (s ^ N)) ?_ ?_ (complex_eq_lem_560 G N hN _ g h_step_2567)
  · exact hg.comp_of_eq (by fun_prop) (by simp [zero_pow hN.ne'])
  · simpa [zero_pow hN.ne'] using h0

lemma aux_eq_lem_8969 (N : ℕ) (hN : 0 < N) (a : G.K) :
    G.O.valuation (aux_sym_358 G N hN a) = G.O.valuation a ^ N := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hN.ne']
  obtain ⟨n, u, rfl⟩ := aux_eq_lem_11223 G a ha
  rw [map_mul, map_zpow₀, aux_eq_lem_13383, map_mul, map_mul, aux_eq_lem_4595, G.O.valuation_unit,
    mul_one, mul_one]
  simp only [map_zpow₀, map_pow]
  rw [← zpow_natCast, ← zpow_natCast (_ ^ n), ← zpow_mul, ← zpow_mul, mul_comm]

lemma exists_of_ring_hom_complex_lem (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ)
    (hρ : ∀ a, MeromorphicAt (fun s => ρ s a) 0) : ∃ ρ', G.AuxNs5559 ρ 1 ρ' := by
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

end AuxNs3558

theorem AuxNs3558 : auxDef_13218 := by
  intro G
  open AuxNs3558 in
  refine ⟨⟨aux_lem_6978 G, fun c => ?_, fun z => ?_, ?_⟩, ?_, aux_eq_lem_7264 G,
    fun N hN => ⟨aux_sym_358 G N hN, fun a f h => complex_eq_lem_560 G N hN a f h, aux_eq_lem_8969 G N hN⟩,
    fun R _ ρ hρ => exists_of_ring_hom_complex_lem G R ρ hρ⟩
  · have hden : G.O.valuation (c.den : G.K) = 1 := by
      have hu : IsUnit (c.den : G.O) := aux_lem_31545 G _ (by simp)
      simpa using (G.O.valuation_eq_one_iff _).1 hu
    rw [Rat.cast_def, div_eq_mul_inv]
    refine mul_mem (intCast_mem G.O c.num) (G.O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hden, inv_one]
  · obtain ⟨a, ha⟩ := (G.range fun _ => z).2 analyticAt_const.meromorphicAt
    exact ⟨⟨a, mem_of_complex_analytic_lem G analyticAt_const ha⟩, G.value _ _ analyticAt_const ha⟩
  · ext x
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => aux_ne_zero_lem_276 G hu h, fun h => by_contra fun h' => h (aux_lem_31545 G x h')⟩
  · exact (G.O.valuation_lt_one_iff (aux_sym_2887 G)).1
      ((IsLocalRing.mem_maximalIdeal _).2 fun h => aux_ne_zero_lem_276 G h (aux_eq_zero_lem_273 G))

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
