import Proofs.Measure.MeasureMatrixLinearMapEq
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
open AuxNs800

theorem complex_sum_eq_of_eventually_lem (H : AuxStruct228) (aux_sym_1183 : eventuallyNhdsDef_6) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n} (K : AuxNs400 G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.AuxNs564 b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (h_step_54887 : AuxNs103 (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : auxDef_10385 b (K.aux_sym_1211 μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, aux_sym_57 μ c W x ∧ complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, aux_decl_11 k φ y = ∑ j, W y j * auxDef_9352 Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complexDerivDef_28 c → x ∈ c.source → aux_sym_57 μ c (auxDef_14233 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, aux_decl_11 k (f ∘ c.symm) (c x) = ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 Z.g c (c x) j k := by
  have aux_sym_1211 : auxDef_9328 μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ aux_sym_1211
  obtain ⟨h_step_18129, -, aux_sym_3823, -⟩ := H.AuxNs5476 n V G Z K Ω h_step_54887
  obtain ⟨-, -, aux_sym_7235, -, -, -, -, aux_sym_9827, -, aux_sym_1718, -⟩ := H.AuxNs3085 K.S K.P ((H.aux_sym_3143 n V G Z).2 K).1 r b hb
  obtain ⟨aux_sym_1814, -, -, -, -, -, -, -, -, -, aux_sym_6150, lin, -⟩ := H.aux_sym_8878 n V G
  obtain ⟨-, -, -, h_step_50053, h_step_23453, h_step_50063, h_step_8217, -⟩ := H.AuxNs6370 n V G
  have aux_sym_1850 := fun w => (aux_sym_1814 0 w).2.2.2
  generalize K.top Ω = t at h_step_18129 aux_sym_3823 hm
  have h_step_49667 : ∀ x, K.ι t x = Ω x • G.top := congrFun h_step_18129
  have nb : ∀ {c : AuxStruct121 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have aux_sym_5026 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.aux_sym_1211 μ t)) c y = G.aux_sym_1211 (auxDef_3530 μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [eq_of_complex_lem_171 K H hc hy _ (ac t), (((H.aux_sym_753 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, aux_sym_297 n 1 (G.N - G.h) (K.ι (K.aux_sym_1211 μ t) x) = K.ι (K.aux_sym_1211 μ t) x ∧
      aux_sym_297 n 1 (G.N + G.h) (K.ι (K.aux_sym_1211 μ t) x) = K.ι (K.aux_sym_1211 μ t) x := fun x => by
    have : K.ι (K.aux_sym_1211 μ t) x = Ω x • G.aux_sym_1211 (μ x) G.top := (ac t x).trans (by rw [h_step_49667]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (h_step_8217 _).1, (h_step_8217 _).2.1]
    exact ⟨rfl, rfl⟩
  have aux_sym_1801 : ∀ x, ∃ (c : AuxStruct121 n Z.M) (f : E n → V), complexDerivDef_28 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.auxDef_4781 f y = G.rep (K.ι (K.aux_sym_1211 μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := aux_sym_1211 x
    refine ⟨c, fun z => G.aux_sym_1850 (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨aux_sym_8799, aux_sym_9400⟩ hy
    refine ⟨of_sum_lem_27 G aux_sym_1850 aux_sym_8799 (aux_sym_10448 K H hc hy t), fun j => ?_, ?_⟩
    · rw [aux_sym_9622 K H hc hy h_step_18129, map_smul, map_smul, (h_step_50063 _ j).2, smul_zero]
    · rw [deriv_eq_lem_17 K H hc hy aux_sym_3823 aux_sym_8799, aux_sym_5026 hc hy, aux_eq_lem_5923 G aux_sym_9400]
  obtain ⟨s, aux_sym_4181, bs, ty⟩ := aux_sym_1183 n V G Z K 1 (K.aux_sym_1211 μ t)
    ((aux_sym_9827 _).2.2.1 (((aux_sym_1718 _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm aux_sym_3823).trans hm)) ty1 aux_sym_1801
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.aux_sym_1850 w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (h_step_23453 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [h_step_49667, map_smul, eq_of_complex_sum_lem_2 G aux_sym_1850]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have aux_sym_4713 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.aux_sym_1850 (auxDef_14233 w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [eq_of_complex_lem_171 K H hc hy (fun x => G.aux_sym_1850 (w x)) hw, ((H.aux_sym_753 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have aux_sym_2220 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (auxDef_14233 w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => aux_decl_4 K H hc hy h_step_18129 h0 (G.a j) s fun z hz => by
      rw [aux_sym_4713 hc hz, aux_sym_9622 K H hc hz h_step_18129, map_smul, map_smul, (h_step_50063 _ j).1, smul_comm]
  have aux_sym_7481 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → ∀ {y}, y ∈ c.target →
      aux_sym_19 (auxDef_3530 μ c y) = aux_sym_19 (fderiv ℝ (auxDef_14233 w c) y) := fun {c} hc {y} hy => by
    have e : G.aux_sym_1211 (auxDef_3530 μ c y) (G.rep (K.ι t) c y) = G.aux_sym_1211 (fderiv ℝ (auxDef_14233 w c) y) (G.rep (K.ι t) c y) := by
      rw [← deriv_eq_lem_17 K H hc hy aux_sym_3823 (aux_sym_2220 hc hy), ← aux_sym_5026 hc hy, ← bs, ← aux_eq_lem_16513 K H hc hy]
      exact aux_eq_lem_10742 G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => aux_sym_4713 hc hz)
    rw [aux_sym_9622 K H hc hy h_step_18129, map_smul, map_smul] at e
    have e' := (Ne.isUnit (ne_zero_of_complex_lem_80 H hc hy h0)).smul_left_cancel.1 e
    have := (h_step_8217 (auxDef_3530 μ c y - fderiv ℝ (auxDef_14233 w c) y)).2.2 (by rw [aux_eq_lem_13591]; exact sub_eq_zero.2 e')
    rwa [aux_eq_lem_13516, sub_eq_zero] at this
  have aux_sym_10696 : K.aux_decl_536 K.P.L fun x => G.L (Z.g x) :=
    (H.AuxNs4719 n V G Z K).1 _ ((H.aux_sym_753 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← complex_aux_2 G H.AuxNs6370, ← h_step_49667, ← hw]
    exact congrArg (I • ·) (aux_sym_10696 s x)
  have r2 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, auxDef_14233 w c y j * auxDef_9352 Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, eq_of_complex_lem_171 K H hc hy _ (aux_sym_10696 s), ((H.aux_sym_753 n V G Z).2.2.1 c hc y hy).2.2.2.1, aux_sym_4713 hc hy, aux_sym_9622 K H hc hy h_step_18129, complex_aux_2 G H.AuxNs6370]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.AuxNs5091ᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((aux_sym_9827 _).2.2.1 ?_)
    have := (aux_sym_7235 K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(aux_sym_9827 _).2.2.2 aux_sym_4181, mulVec_zero] at this
    simpa using this
  have aux_sym_10752 : ∀ x, ∃ (c : AuxStruct121 n Z.M) (f : E n → V), complexDerivDef_28 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.auxDef_4781 f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, h_step_34247⟩ := loc x
    unfold complexEventuallyNhdsDef_26 at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - auxDef_14233 w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, h_step_34247] with y ⟨aux_sym_8799, aux_sym_9400⟩ hy ⟨h_step_5200, h_step_22419⟩ ⟨h_step_47868, h_step_33492⟩
    have aux_sym_6786 : ContDiffAt ℝ ∞ (fun z => W z - auxDef_14233 w c z) y := aux_sym_8799.sub (aux_sym_2220 hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - auxDef_14233 w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (aux_sym_6786.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - auxDef_14233 w c z) y = fderiv ℝ W y - fderiv ℝ (auxDef_14233 w c) y :=
        ((aux_sym_8799.differentiableAt (by simp)).hasFDerivAt.sub ((aux_sym_2220 hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, aux_eq_lem_13516, ← aux_sym_9400, ← aux_sym_7481 hc hy, sub_self]
    have h_step_8442 : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - auxDef_14233 w c z) j) y :=
      h_step_47868.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h_step_5200 j).mul (contDiffAt_pi.1 aux_sym_6786 j))
    refine ⟨h_step_8442.smul (aux_sym_10448 K H hc hy t), fun j => ?_, (sum_eq_of_complex_lem_66 K H hc hy aux_sym_3823 h_step_8442).trans ?_⟩
    · rw [aux_sym_9622 K H hc hy h_step_18129, map_smul, map_smul, (aux_sym_6150 j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (sum_eq_of_complex_deriv_lem_2 (h_step_47868.differentiableAt (by simp)) (h_step_5200.differentiableAt (by simp)) du k).trans ?_
    rw [h_step_33492, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h_step_22419 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := aux_sym_1183 n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact sum_eq_of_complex_lem_47 G H.A1 H.aux_sym_8878 H.AuxNs6370 _ _) aux_sym_10752
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(h_step_50053 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, h_step_49667, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have aux_sym_8801 : ∀ c : AuxStruct121 n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold AuxNs3443.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := aux_decl_4 K H hc hy h_step_18129 h0 1 s₂ fun z _ => congrFun (aux_sym_8801 c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨aux_sym_2220 hc hy, aux_sym_7481 hc hy⟩⟩, sf, fun k => ?_⟩
  have e := aux_eq_lem_16513 K H hc hy s₂
  rw [aux_sym_8801, sum_eq_of_complex_lem_66 K H hc hy aux_sym_3823 sf, bs₂, r2 hc hy, aux_sym_9622 K H hc hy h_step_18129] at e
  exact aux_sym_294 G H.aux_sym_8878 (u := fun k => aux_decl_11 k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 Z.g c (c x) j k)
    (ne_zero_of_complex_lem_80 H hc hy h0) e k

theorem aux_lem_10514 : AuxStruct228 → eventuallyNhdsDef_6 → complexEventuallyNhdsDef_10 := fun H aux_sym_1183 _ _ _ _ _ _ _ K _ _ hb _ _ h_step_54887 h0 hm loc =>
  complex_sum_eq_of_eventually_lem H aux_sym_1183 K hb h_step_54887 h0 (by rw [hm, zero_mulVec]) loc

end aux_sym_7646.aux_sym_8701
