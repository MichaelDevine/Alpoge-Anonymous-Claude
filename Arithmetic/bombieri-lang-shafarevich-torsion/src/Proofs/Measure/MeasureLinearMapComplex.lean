import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Calculus.ComplexDerivNhds

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_28200 : AuxStruct12 → auxDef_12993 := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨aux_sym_9003, -, -, -, -, -, -, aux_sym_8446, aux_sym_6407⟩ := C.AuxNs4719 n V G Z K
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, -⟩ := C.aux_sym_753 n V G Z
  obtain ⟨r1, -, aux_sym_1252, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, aux_sym_8244⟩ := C.aux_sym_8878 n V G
  have aux_sym_10448 : ∀ {c : AuxStruct121 n Z.M}, complexDerivDef_28 c → detDef_3 c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : AuxStruct121 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, aux_sym_57 μ c W x → ∀ᶠ y in 𝓝 (c x), G.complexDef_488 (fun x => G.aux_sym_1211 (μ x)) c y = G.aux_sym_1211 (fderiv ℝ W y) ∧ G.complexDef_488 (fun x => G.complexDef_100 (μ x)) c y = G.complexDef_100 (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((aux_sym_9222 c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (AuxNs249.aux_eq_lem_5923 G q.2.2).1,
      ((aux_sym_9222 c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (AuxNs249.aux_eq_lem_5923 G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.aux_sym_1211 μ s) x = G.aux_sym_1211 (μ x) (K.ι s x) := aux_sym_9003 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, aux_sym_10448 h.1, h.2.1, ((AuxNs249.aux_lem_4575 G).contDiffAt.comp _ (AuxNs249.aux_decl_204 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.complexDef_100 μ s) x = G.complexDef_100 (μ x) (K.ι s x) := aux_sym_9003 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, aux_sym_10448 h.1, h.2.1, ((AuxNs249.aux_lem_33251 G).contDiffAt.comp _ (AuxNs249.aux_decl_204 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have aux_sym_5446 : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := aux_sym_9003 _ (aux_sym_8421 _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (aux_sym_10448 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (aux_sym_10448 hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : AuxStruct121 n Z.M), complexDerivDef_28 c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.complexDef_488 a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (aux_sym_10448 hc) y hy).1 a).2.1 _
  have e1 := fun s (c : AuxStruct121 n Z.M) (hc : complexDerivDef_28 c) y (hy : y ∈ c.target) =>
    (C.aux_sym_10280 n V G _ y ((aux_sym_1252 _ ((K.range _).1 ⟨s, rfl⟩)).2 c (aux_sym_10448 hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.aux_sym_1211 μ (K.P.aux_sym_2528 s))) c (c x) = G.rep (K.ι (K.P.aux_sym_2528 (K.aux_sym_1211 μ s))) c (c x)
    rw [act (a := fun x => G.aux_sym_1211 (μ x)) a1 _ c h.1 _ m, (aux_sym_6407 c _ h.1 _ m).1, (aux_sym_6407 c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact AuxNs249.aux_eq_lem_10742 G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.aux_sym_1211 (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.aux_sym_1211 μ s) - K.aux_sym_1211 μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.aux_sym_1211 μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, aux_sym_5446, a1, a1, aux_sym_5446]
    exact DFunLike.congr_fun (aux_sym_8244 (μ x)).1 (K.ι s x)
  · rw [aux_sym_8446, aux_sym_8446]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (aux_sym_8244 (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have aux_sym_1850 := fun (c : AuxStruct121 n Z.M) (hc : complexDerivDef_28 c) y (hy : y ∈ c.target) => (aux_sym_9222 c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.aux_decl_385 (fun x => G.aux_sym_1850 (w x)) s) x = G.aux_sym_1850 (w x) (K.ι s x) := aux_sym_9003 _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, aux_sym_10448 h.1, h.2.1, ((AuxNs249.aux_lem_894 G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (aux_sym_1850 c h.1))⟩)
  refine ⟨K.aux_decl_385 fun x => G.aux_sym_1850 (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.aux_decl_385 (fun x => G.aux_sym_1850 (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.aux_sym_1211 μ s)) c (c x) = G.rep (K.ι (K.P.aux_sym_2528 (Y s) + Y (K.P.aux_sym_2528 s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.aux_sym_1211 (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.aux_sym_1850 (w x)) a3 _ c h.1 _ m, (aux_sym_6407 c _ h.1 _ m).1, (aux_sym_6407 c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    aux_sym_1850 c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (AuxNs249.aux_eq_lem_10742 G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.aux_sym_1850 (w x)) a3 s c h.1 y q, aux_sym_1850 c h.1 y q]))
end aux_sym_7646.aux_sym_8701
