import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs124CoreArithmeticEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838MatrixLinearLe

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_14960 : CoreArithmeticNs2628 → IsDetDerivExistsPred → IsMatrixLinearEqPred1522 → IsDetExistsPred := by
  intro C op core_arithmetic_eq_lem_3926 n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, core_arithmetic_eq_lem_3926⟩ := core_arithmetic_eq_lem_3926 n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, IsNormAbsLtPred⟩ := C.CoreArithmeticNs2762 n V G Z K
  obtain ⟨-, t2, matrix_linear_le_lem_2088, -⟩ := C.MatrixLinearNs238 n V G Z
  obtain ⟨-, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, -⟩ := C.MatrixLinearNs238 n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, coreArithmeticDef_2204, -, -, artin_galois_eq_lem_4184⟩ := C.G2 n V G
  obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := (C.MatrixLinearNs1214 K.S K.P ((C.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.IsPolynomialRingsExistsPred102 (by simp)
  have matrix_linear_le_lem_2338 : ∀ {Y : MatrixLinearNs2890 n} {c : ComplexAnalyticNs64 n Y.M}, IsDiffMemPred c → IsDetLtPred c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (matrix_linear_le_lem_2338 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (matrix_linear_le_lem_2338 hc) hx).1.symm))
  have h_step_hyp_2702 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, IsMatrixLinearEventuallyPred26 f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.PolynomialRingsNs498 _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have mvpolyPolyDef_976 : ∀ {c c' z}, Pair ψ c c' z → core_arithmetic_eq_lem_236 ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), core_arithmetic_eq_lem_236 ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((matrix_linear_eq_lem_128 (toP c' (core_arithmetic_eq_lem_236 ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') y) (G.convexMeasureDef_672 A c' (core_arithmetic_eq_lem_236 ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (core_arithmetic_eq_lem_3926 c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, IsConvexMeasureExistsPred108 ν) → ContDiffAt ℝ ∞ (fun y => G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 k) c' y G.top) (core_arithmetic_eq_lem_236 ψ c c' (c z)) ∧
      G.matrixLinearDef_544 (fun y => G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 k) c' y G.top) (core_arithmetic_eq_lem_236 ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [mvpolyPolyDef_976 h]
    exact ((core_arithmetic_eq_lem_3926 c c' z h).2.2.2 k p).self_of_nhds
  have polynomialRingsDef_692 : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, IsConvexMeasureExistsPred108 ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.convex_measure_le_lem_2416 k (ψ z)) ∧ K.P.IsPolynomialRingsExistsPred102 s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.convex_measure_le_lem_2416 k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, matrix_linear_le_lem_2338 h.1, h.2.2.1, (ArtinGaloisNs1838.matrix_linear_le_lem_2338 coreArithmeticDef_2204 ((h_step_hyp_2702 _ _ _ h1).restrict_scalars ℝ) ((h_step_hyp_2702 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.convex_measure_le_lem_2416 k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(IsNormAbsLtPred c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((CoreArithmeticNs124.deriv_eq_lem_580 G ((ev h).mono fun y q => q.2 _ (G.convex_measure_le_lem_2416 k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.ConvexMeasureNs1752 n V G Z K _ it).1.trans (funext fun z => ?_), (C.ConvexMeasureNs1752 n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (matrix_det_prod_eq_lem ψ z) G.top
    rw [(artin_galois_eq_lem_4184 _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := polynomialRingsDef_692 (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, IsConvexMeasureExistsPred108 ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : PolynomialRingsNs958 ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.core_arithmetic_iff_lem_206 (w x) * G.convex_measure_le_lem_2416 (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.matrixLinearDef_544 (G.rep (G.over ψ F fun x => G.core_arithmetic_iff_lem_206 (w x) * G.convex_measure_le_lem_2416 (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.sumDef_80 μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← mvpolyPolyDef_976 o] at d
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (op _ W (fun y => convexMeasureDef_260 c' (core_arithmetic_eq_lem_236 ψ c c' y) (w (c.symm y))) W' _ _ _ (core_arithmetic_eq_lem_3926 c c' z o).1 (core_arithmetic_eq_lem_3926 c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.core_arithmetic_iff_lem_206 (w x) * G.convex_measure_le_lem_2416 (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((matrix_linear_eq_lem_128 (toP c' (core_arithmetic_eq_lem_236 ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') y) (G.core_arithmetic_iff_lem_206 (convexMeasureDef_260 c' (core_arithmetic_eq_lem_236 ψ c c' y) (w (c.symm y))) (G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 (l.map Prod.snd)) c' (core_arithmetic_eq_lem_236 ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.core_arithmetic_iff_lem_206 (w (c.symm y))) * G.convex_measure_le_lem_2416 (l.map Prod.snd)) rfl, ((core_arithmetic_le_lem_5742 c' (matrix_linear_le_lem_2338 u'.1) _ q.1).1 _).2.2, (core_arithmetic_le_lem_5916 c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, linear_recurrence_eq_lem_486.congr_of_eventuallyEq e, (CoreArithmeticNs124.deriv_eq_lem_580 G e).trans (linear_recurrence_eq_lem_500.trans ?_)⟩
      rw [show K.ι (K.sumDef_80 μ s) = fun x => G.sumDef_80 (μ x) (K.ι s x) from funext (a1 s), ((t2 c (matrix_linear_le_lem_2338 u.1) _ m).1 fun x => G.sumDef_80 (μ x)).2.1, ((matrix_linear_le_lem_2088 c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (CoreArithmeticNs124.core_arithmetic_eq_lem_9230 G u.2.2.self_of_nhds.2).1, s1, witt_subspace_eq_lem_3180, core_arithmetic_exists_lem_182 _ (G.convex_measure_le_lem_2416 (l.map Prod.snd)) rfl, core_arithmetic_exists_lem_182 _ ((fun x => G.sumDef_80 (ν x)) * G.convex_measure_le_lem_2416 (l.map Prod.snd)) rfl,
        ((core_arithmetic_le_lem_5742 c' (matrix_linear_le_lem_2338 u'.1) _ witt_subspace_eq_lem_336).1 _).2.2, ((core_arithmetic_le_lem_5916 c' u'.1 _ witt_subspace_eq_lem_336).2.2.2.2.2.2.1 ν).1, (CoreArithmeticNs124.core_arithmetic_eq_lem_9230 G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨matrix_linear_le_lem_2338 u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.IsPolynomialRingsExistsPred102 t = K.sumDef_80 μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(IsNormAbsLtPred c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← witt_subspace_eq_lem_2272, ← log_sum_prod_exists_lem _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end ProjectiveVarieties.CoreArithmeticNs3214
