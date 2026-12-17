import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Calculus.ComplexDerivTendstoEq
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

namespace aux_sym_8336
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := aux_sym_9322 j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem aux_sym_5811 (G : AuxNs3443 n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [AuxNs3443.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.fld_1771]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.fld_249 (A t) (aux_sym_9322 j)) _

theorem aux_sym_229 [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : auxDef_8623) (h_step_35166 : aux_decl_590) {G : AuxNs3443 n V} {Z : AuxNs6851 n}
    (K : AuxNs400 G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : AuxStruct121 n Z.M) (R : E n × B → V),
      IsOpen D ∧ detDef_3 c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD aux_sym_10448 xs aux_sym_6866 aux_sym_6736 aux_sym_7689 aux_sym_4211 using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (aux_sym_6736 x).contDiffAt ((hD x).mem_nhds h)
  have aux_sym_3679 : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have aux_sym_827 : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (aux_sym_6866 x))
  have aux_sym_3635 : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (auxDef_3953 (c x) (c x x))).differentiableAt.comp s (aux_sym_7689 x _ (aux_sym_6866 x))).congr_of_eventuallyEq
      ((aux_sym_3679 x _ (aux_sym_6866 x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (aux_sym_10448 x) (xs x)).1.trans (congrArg _ (aux_sym_4211 x _ h)))
  have aux_sym_5652 : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (aux_sym_3635 ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((aux_sym_3679 x y h).mono fun t m => (aux_sym_4211 x _ m).symm)
    rw [← aux_decl_365 (cd x _ h) (aux_sym_7689 x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, aux_sym_10448 x, xs x, ((aux_sym_1508 (cd x _ (aux_sym_6866 x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((aux_sym_827 x).mono (aux_sym_5652 x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((h_step_35166 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, aux_sym_10448 x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [aux_sym_6827 (cd x _ (aux_sym_6866 x)) e, (hD x).eventually_mem (aux_sym_6866 x),
        (continuous_fst.tendsto (c x x, s)).eventually (aux_sym_827 x)] with q a b d
      rw [← aux_sym_4211 x _ b, ← aux_sym_4211 x _ d, ← aux_sym_5652 x _ _ d, ← hL] at a
      simpa only [AuxNs3443.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end aux_sym_8336

theorem aux_lem_31388 : AuxStruct228 → complexDerivDef_25 := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' aux_sym_1403 pl Ω h_step_54887 s hs
  refine (aux_sym_8336.aux_sym_229 H.D2 H.aux_sym_1637 K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, aux_sym_6866⟩ := aux_sym_1403.loc x s hs
  obtain ⟨F, aux_sym_5369, aux_sym_4354, aux_sym_10335⟩ := L.top Ω h_step_54887
  obtain ⟨A1, A2⟩ := H.aux_sym_1489 n B D φ L.isOpen L.smooth L.holo
  have aux_sym_10448 := ((H.D1 n Z₀).1 c₀ L.fld_224).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, aux_sym_10448, xs, aux_sym_6866,
    aux_sym_5369.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (aux_sym_4354 q m).smul (aux_sym_8336.aux_sym_5811 G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨aux_sym_6810, h_step_15089⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, h_step_15089⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.aux_sym_5811 t)).1
  have bs := ((H.aux_sym_918 n Z₀ (Z t) (Φ t)).1 (H.aux_sym_9435 n Z₀ B O Z Φ μ 𝓢 aux_sym_1403 t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have aux_sym_8407 : aux_decl_16 (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have aux_sym_6691 : aux_sym_79 c₀ (aux_decl_16 (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ aux_sym_10448 (c₀.map_target aux_sym_6810)).2 _ bs (by
    rw [aux_decl_16, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from aux_sym_6810), aux_sym_8407, aux_sym_6691, (pl t).1 _ cs _ _ tg, (H.AuxNs5476 n V G (Z t) (K t) (Ω t) (aux_sym_1403.top Ω h_step_54887 t t.2)).1,
    ((H.aux_sym_753 n V G (Z t)).2.2.1 _ (L.aux_sym_5811 t) _ tg).2.2.2.2.2.2.2.2, aux_sym_10335 t y m, map_smul] at r1
  exact r1

end aux_sym_7646.aux_sym_8701
