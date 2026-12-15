import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs3086PolyTotDeg
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace CoreArithmeticNs3086
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := mvpoly_poly_tot_deg_le_lem_236 j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem artin_galois_prop_lem_1672 (G : ConvexMeasureNs1070 n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [ConvexMeasureNs1070.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.prop_fld_1386]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.prop_fld_206 (A t) (mvpoly_poly_tot_deg_le_lem_236 j)) _

theorem core_arithmetic_exists_of_log_surj_lem [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : IsConvexMeasureExistsPred98) (h_step_hyp_39832 : IsContCompactNormExistsPred) {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n}
    (K : ArtinGaloisNs80 G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : ComplexAnalyticNs64 n Z.M) (R : E n × B → V),
      IsOpen D ∧ IsDetLtPred c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD matrix_linear_le_lem_2338 xs wittDef_66 ArtinGaloisNs1956 ArtinGaloisNs2232 ArtinGaloisNs1226 using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (ArtinGaloisNs1956 x).contDiffAt ((hD x).mem_nhds h)
  have sum_ne_zero_of_abs_lem : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have mvpoly_poly_val_iff_lem_2 : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (wittDef_66 x))
  have abelian_heights_lt_lem_46 : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (convexMeasureDef_260 (c x) (c x x))).differentiableAt.comp s (ArtinGaloisNs2232 x _ (wittDef_66 x))).congr_of_eventuallyEq
      ((sum_ne_zero_of_abs_lem x _ (wittDef_66 x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (matrix_linear_le_lem_2338 x) (xs x)).1.trans (congrArg _ (ArtinGaloisNs1226 x _ h)))
  have finrank_exists_lem_34 : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (abelian_heights_lt_lem_46 ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((sum_ne_zero_of_abs_lem x y h).mono fun t m => (ArtinGaloisNs1226 x _ m).symm)
    rw [← poly_tot_deg_mem_of_mvpoly_lem (cd x _ h) (ArtinGaloisNs2232 x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, matrix_linear_le_lem_2338 x, xs x, ((deriv_sum_eq_of_coeff_lem (cd x _ (wittDef_66 x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((mvpoly_poly_val_iff_lem_2 x).mono (finrank_exists_lem_34 x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((h_step_hyp_39832 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, matrix_linear_le_lem_2338 x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [norm_le_lem_740 (cd x _ (wittDef_66 x)) e, (hD x).eventually_mem (wittDef_66 x),
        (continuous_fst.tendsto (c x x, s)).eventually (mvpoly_poly_val_iff_lem_2 x)] with q a b d
      rw [← ArtinGaloisNs1226 x _ b, ← ArtinGaloisNs1226 x _ d, ← finrank_exists_lem_34 x _ _ d, ← hL] at a
      simpa only [ConvexMeasureNs1070.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end CoreArithmeticNs3086

theorem core_arithmetic_eq_lem_24252 : CoreArithmeticNs2628 → IsDiffOnDiffMemPred2 := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' mvpolyPolyDef_182 pl Ω h_step_hyp_61992 s hs
  refine (CoreArithmeticNs3086.core_arithmetic_exists_of_log_surj_lem H.D2 H.ConvexMeasureNs358 K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, wittDef_66⟩ := mvpolyPolyDef_182.loc x s hs
  obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176⟩ := L.top Ω h_step_hyp_61992
  obtain ⟨A1, A2⟩ := H.matrix_linear_eq_zero_lem_172 n B D φ L.isOpen L.smooth L.holo
  have matrix_linear_le_lem_2338 := ((H.D1 n Z₀).1 c₀ L.val_fld_474).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, matrix_linear_le_lem_2338, xs, wittDef_66,
    PolynomialRingsNs1186.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (MatrixLinearNs1124 q m).smul (CoreArithmeticNs3086.artin_galois_prop_lem_1672 G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨convex_measure_eq_lem_4552, h_mem_hyp_1224⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, h_mem_hyp_1224⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.artin_galois_prop_lem_1672 t)).1
  have bs := ((H.PolynomialRingsNs244 n Z₀ (Z t) (Φ t)).1 (H.PolynomialRingsNs1990 n Z₀ B O Z Φ μ 𝓢 mvpolyPolyDef_182 t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have mvpoly_poly_eq_lem_1986 : abs_le_of_sum_lem (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have polynomial_rings_eq_lem_4406 : mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ matrix_linear_le_lem_2338 (c₀.map_target convex_measure_eq_lem_4552)).2 _ bs (by
    rw [abs_le_of_sum_lem, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from convex_measure_eq_lem_4552), mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, (pl t).1 _ cs _ _ tg, (H.ConvexMeasureNs1752 n V G (Z t) (K t) (Ω t) (mvpolyPolyDef_182.top Ω h_step_hyp_61992 t t.2)).1,
    ((H.MatrixLinearNs238 n V G (Z t)).2.2.1 _ (L.artin_galois_prop_lem_1672 t) _ tg).2.2.2.2.2.2.2.2, PolynomialRingsNs2176 t y m, map_smul] at r1
  exact r1

end ProjectiveVarieties.CoreArithmeticNs3214
