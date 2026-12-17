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

namespace AuxNs6319

def subringComplexNhdsDef : Subring (Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 0, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  zero_mem' := ⟨0, MeromorphicAt.const 0 0, Germ.coe_zero⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem complex_nhds_iff_lem_2 (g : Germ (𝓝[≠] (0 : ℂ)) ℂ) :
    g ∈ subringComplexNhdsDef ↔ ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g :=
  Iff.rfl

theorem eventually_ne_zero_lem {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((Germ.coe_eq.2 (h0 : f =ᶠ[𝓝[≠] (0 : ℂ)] 0)).trans Germ.coe_zero) h
  · exact h0

instance : Inv subringComplexNhdsDef :=
  ⟨fun x => ⟨x.1⁻¹, by
    obtain ⟨f, hf, h⟩ := (complex_nhds_iff_lem_2 _).1 x.2
    exact ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, h]⟩⟩⟩

theorem aux_eq_lem_250 (x : subringComplexNhdsDef) : (x⁻¹).1 = x.1⁻¹ := rfl

theorem aux_ne_zero_lem_1111 (a : subringComplexNhdsDef) (ha : a ≠ 0) {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = a.1) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
  eventually_ne_zero_lem hf (by rw [h]; exact fun h' => ha (Subtype.ext h'))

instance : Field subringComplexNhdsDef where
  __ := (inferInstance : CommRing subringComplexNhdsDef)
  inv := fun x => x⁻¹
  exists_pair_ne := ⟨0, 1, fun h =>
    zero_ne_one (congrArg Subtype.val h : (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1)⟩
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, hf, h⟩ := (complex_nhds_iff_lem_2 _).1 a.2
    apply Subtype.ext
    show a.1 * a.1⁻¹ = 1
    rw [← h, ← Germ.coe_inv, ← Germ.coe_mul, ← Germ.coe_one]
    apply Germ.coe_eq.2
    filter_upwards [aux_ne_zero_lem_1111 a ha hf h] with z hz
    simp [hz]
  inv_zero := by
    apply Subtype.ext
    show (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ)⁻¹ = 0
    rw [← Germ.coe_zero, ← Germ.coe_inv]
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero subringComplexNhdsDef := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h2 : (n : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := congrArg Subtype.val hn
  rw [← Germ.natCast_def] at h2
  have h3 : ((n : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := h2
  exact_mod_cast Germ.const_inj.1 h3

def complexDef_663 : ValuationSubring subringComplexNhdsDef where
  carrier := {a | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)}
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f * g, hf.mul hg, by rw [Germ.coe_mul, ← ha, ← hb]; rfl⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one.symm⟩
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f + g, hf.add hg, by rw [Germ.coe_add, ← ha, ← hb]; rfl⟩
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨-f, hf.neg, by rw [Germ.coe_neg, ← ha]; rfl⟩
  mem_or_inv_mem' := by
    intro a
    obtain ⟨f, hf, h⟩ := (complex_nhds_iff_lem_2 _).1 a.2
    by_cases ha : a = 0
    · left
      rw [ha]
      exact ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
    have aux_sym_8036 := aux_ne_zero_lem_1111 a ha hf h
    have htop : meromorphicOrderAt f 0 ≠ ⊤ := fun ht =>
      ((aux_sym_8036.and (meromorphicOrderAt_eq_top_iff.1 ht)).exists).elim fun z hz => hz.1 hz.2
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    rcases le_or_gt 0 n with aux_sym_1930 | aux_sym_1930
    · left
      lift n to ℕ using aux_sym_1930
      refine ⟨fun z => z ^ n * g z, (analyticAt_id.pow n).mul hg, ?_⟩
      rw [← h]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      rw [hz]
      simp
    · right
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      refine ⟨fun z => z ^ m * (g z)⁻¹, (analyticAt_id.pow m).mul (hg.inv hg0), ?_⟩
      show a.1⁻¹ = _
      rw [← h, ← Germ.coe_inv]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      simp only [Pi.inv_apply, hz, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, mul_inv,
        inv_inv]

theorem complex_analytic_iff_lem_2 (a : subringComplexNhdsDef) :
    a ∈ complexDef_663 ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  Iff.rfl

theorem aux_eq_lem_5790 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g) : f 0 = g 0 := by
  have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Germ.coe_eq.1 h).symm
  exact tendsto_nhds_unique h1 h2

def auxDef_12628 (a : complexDef_663) : ℂ := ((complex_analytic_iff_lem_2 _).1 a.2).choose 0

theorem eq_of_complex_analytic_lem_10 (a : complexDef_663) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (h : (a : subringComplexNhdsDef).1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)) : auxDef_12628 a = f 0 := by
  have hs := ((complex_analytic_iff_lem_2 _).1 a.2).choose_spec
  exact aux_eq_lem_5790 hs.1 hf (hs.2.symm.trans h)

def ev : complexDef_663 →+* ℂ where
  toFun := auxDef_12628
  map_one' := eq_of_complex_analytic_lem_10 1 1 analyticAt_const Germ.coe_one.symm
  map_mul' a b := by
    obtain ⟨f, hf, ha⟩ := (complex_analytic_iff_lem_2 _).1 a.2
    obtain ⟨g, hg, hb⟩ := (complex_analytic_iff_lem_2 _).1 b.2
    rw [eq_of_complex_analytic_lem_10 a f hf ha, eq_of_complex_analytic_lem_10 b g hg hb]
    exact eq_of_complex_analytic_lem_10 (a * b) (f * g) (hf.mul hg) (by rw [Germ.coe_mul, ← ha, ← hb]; rfl)
  map_zero' := eq_of_complex_analytic_lem_10 0 0 analyticAt_const Germ.coe_zero.symm
  map_add' a b := by
    obtain ⟨f, hf, ha⟩ := (complex_analytic_iff_lem_2 _).1 a.2
    obtain ⟨g, hg, hb⟩ := (complex_analytic_iff_lem_2 _).1 b.2
    rw [eq_of_complex_analytic_lem_10 a f hf ha, eq_of_complex_analytic_lem_10 b g hg hb]
    exact eq_of_complex_analytic_lem_10 (a + b) (f + g) (hf.add hg) (by rw [Germ.coe_add, ← ha, ← hb]; rfl)

theorem complex_ne_zero_lem_48 : (⟨(id : ℂ → ℂ), id, MeromorphicAt.id 0, rfl⟩ : subringComplexNhdsDef) ≠ 0 := by
  intro h
  have h1 : (id : ℂ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    Germ.coe_eq.1 ((congrArg Subtype.val h).trans Germ.coe_zero.symm)
  obtain ⟨z, aux_sym_10234, hz2⟩ := (h1.and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hz2 (by simpa using aux_sym_10234)

end AuxNs6319

theorem AuxNs6319 : auxDef_13295 :=
  ⟨{ K := AuxNs6319.subringComplexNhdsDef
     field := inferInstance
     char := inferInstance
     ι := AuxNs6319.subringComplexNhdsDef.subtype
     range := fun f => by
       constructor
       · rintro ⟨a, ha⟩
         obtain ⟨g, hg, h⟩ := (AuxNs6319.complex_nhds_iff_lem_2 _).1 a.2
         exact hg.congr (Germ.coe_eq.1 (h.trans ha))
       · intro hf
         exact ⟨⟨(f : Germ (𝓝[≠] (0 : ℂ)) ℂ), f, hf, rfl⟩, rfl⟩
     O := AuxNs6319.complexDef_663
     mem := fun a => Iff.rfl
     s := Units.mk0 _ AuxNs6319.complex_ne_zero_lem_48
     coord := rfl
     ev := AuxNs6319.ev
     value := fun a f hf h => AuxNs6319.eq_of_complex_analytic_lem_10 a f hf h }⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
