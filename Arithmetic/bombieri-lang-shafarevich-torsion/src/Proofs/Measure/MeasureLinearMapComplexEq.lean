import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasurableMeasureIntegrableEq5

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_3199
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : AuxNs6851 n}

theorem aux_eq_lem_4282 (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) (x : Z₀.M) : aux_decl_16 Φ c x = c (Φ x) := rfl

theorem aux_iff_lem_1509 {Φ : Z₀.M ≃ₜ Z.M} {c : AuxStruct121 n Z.M} {x : Z₀.M} : x ∈ (aux_decl_16 Φ c).source ↔ Φ x ∈ c.source := by
  simp [aux_decl_16]

theorem aux_eq_lem_13021 (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) : (aux_decl_16 Φ c).target = c.target := by
  simp [aux_decl_16]

theorem aux_eq_lem_5598 (Φ : Z₀.M ≃ₜ Z.M) (c c' : AuxStruct121 n Z.M) (y : E n) : aux_sym_79 (aux_decl_16 Φ c) (aux_decl_16 Φ c') y = aux_sym_79 c c' y := by
  have e : (aux_decl_16 Φ c') ∘ (aux_decl_16 Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold aux_sym_79
  rw [e]

theorem aux_eq_lem_11376 (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) (B : Set Z.M) : aux_decl_16 Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [aux_eq_lem_4282, Φ.apply_symm_apply]

def aux_sym_68 (G : AuxNs3443 n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (auxDef_3953 (aux_decl_16 Φ (chartAt (E n) (Φ x))) (aux_decl_16 Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem AuxNs334 (H : AuxStruct12) (Z : AuxNs6851 n) : ∃ (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) (A : Fin m → Set (E n)),
    (∀ l, detDef_3 (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      AuxNs3371 Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.aux_sym_8961.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.aux_sym_5811 x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.aux_sym_5811 l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem aux_eq_lem_16146 (H : AuxStruct12) (G : AuxNs3443 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : auxDef_11905 Φ) (u : Z.M → V) {c : AuxStruct121 n Z.M} (hc : detDef_3 c)
    {y : E n} (hy : y ∈ c.target) : G.rep (aux_sym_68 G Φ u) (aux_decl_16 Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : detDef_3 (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.aux_sym_5811 (Φ x))).1
  have b := ((H.aux_sym_918 n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (aux_decl_16 Φ (chartAt (E n) (Φ x))).source := aux_iff_lem_1509.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (aux_sym_68 G Φ u) x).2 _ (b c hc) (aux_iff_lem_1509.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have aux_sym_7858 : G.rep (aux_sym_68 G Φ u) (aux_decl_16 Φ (chartAt (E n) (Φ x))) (aux_decl_16 Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((aux_decl_16 Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold AuxNs3443.rep
    rw [(aux_decl_16 Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold aux_sym_68
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [aux_sym_7858, aux_eq_lem_5598, aux_eq_lem_4282] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem aux_lem_14860 (H : AuxStruct12) (G : AuxNs3443 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : auxDef_11905 Φ) {u : Z.M → V} (hu : eventuallyNhdsNormDef (G.rep u)) :
    eventuallyNhdsNormDef (G.rep (aux_sym_68 G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨aux_decl_16 Φ (chartAt (E n) (Φ x)), hΦ _, aux_iff_lem_1509.2 (mem_chart_source _ _), ?_⟩
  have h1 : detDef_3 (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.aux_sym_5811 (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [aux_eq_lem_4282]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using aux_eq_lem_16146 H G hΦ u h1 hy'

theorem aux_decl_21 (H : AuxStruct12) (G : AuxNs3443 n V) (K₀ : AuxNs400 G Z₀) (K : AuxNs400 G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : auxDef_11905 Φ) :
    ∃ e, auxDef_10329 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have aux_sym_10448 : ∀ s, eventuallyNhdsNormDef (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have h_step_49966 : ∀ s, eventuallyNhdsNormDef (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.aux_sym_918 n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (aux_lem_14860 H G hΦ (aux_sym_10448 s))
  have r : ∀ s (c : AuxStruct121 n Z.M), detDef_3 c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (aux_decl_16 Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact aux_eq_lem_16146 H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [aux_sym_68, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [aux_sym_68, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, aux_sym_5928⟩ := AuxNs334 H Z
  obtain ⟨C, hC⟩ := (H.aux_sym_1637 n V G Z₀ K₀).2.2.2.1 m (fun l => aux_decl_16 Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (aux_eq_lem_13021 Φ (c l)).ge⟩)
    fun x => (aux_sym_5928 (Φ x)).imp fun l h => ⟨aux_iff_lem_1509.2 h.1, h.2⟩
  choose D aux_sym_1531 hD using fun l => (H.aux_sym_1637 n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have aux_sym_2926 : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine aux_sym_4440 (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) aux_sym_1531 (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (integral_eq_of_measurable_measure_lem_2 (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ aux_sym_2926, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.aux_sym_8836 n V G Z₀).1 _ _ (h_step_49966 (f u)) (h_step_49966 (f v))
  have p := (H.aux_sym_8836 n V G Z).1 _ _ (aux_sym_10448 u) (aux_sym_10448 v)
  have v₀ := K₀.aux_sym_10069.1
  have v₁ := K.aux_sym_10069.1
  refine ((H.AuxNs4719 n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.AuxNs4719 n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine aux_sym_5798 K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (aux_sym_5928 z).imp fun l h => h.1) p₀.1 p.1 fun l B hB aux_sym_8287 => ?_
  refine (p₀.2 _ K₀.aux_sym_10069 (aux_decl_16 Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => aux_iff_lem_1509.2 (hB hx)) (Φ.continuous.measurable aux_sym_8287)).trans
    (Eq.trans ?_ (p.2 _ K.aux_sym_10069 (c l) (hA l).1 B hB aux_sym_8287).symm)
  rw [aux_eq_lem_11376]
  refine integral_eq_of_measurable_measure_lem_2 (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end aux_sym_3199

theorem aux_lem_17389 : AuxStruct12 → auxDef_6483 := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => aux_sym_3199.aux_decl_21 H G K₀ K Φ hΦ

end aux_sym_7646.aux_sym_8701
