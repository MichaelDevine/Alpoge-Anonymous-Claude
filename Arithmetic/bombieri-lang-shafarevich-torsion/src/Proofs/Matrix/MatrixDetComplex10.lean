import Proofs.Measure.MeasureIntegralMatrix11
import Proofs.Calculus.ComplexDerivNhds
import Proofs.Calculus.ComplexDerivNorm

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_19347 : AuxStruct228 → detComplexDerivDef_8 → detComplexDerivDef_9 → detComplexListDef := by
  intro C op aux_sym_1860 n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, aux_sym_1860⟩ := aux_sym_1860 n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, aux_sym_6407⟩ := C.AuxNs4719 n V G Z K
  obtain ⟨-, t2, aux_sym_9222, -⟩ := C.aux_sym_753 n V G Z
  obtain ⟨-, aux_sym_9368, aux_sym_9616, -⟩ := C.aux_sym_753 n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, aux_sym_8244, -, -, aux_sym_4651⟩ := C.G2 n V G
  obtain ⟨m1, -, aux_sym_1112⟩ := (C.AuxNs3085 K.S K.P ((C.aux_sym_3143 n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.aux_sym_2528 (by simp)
  have aux_sym_10448 : ∀ {Y : AuxNs6851 n} {c : AuxStruct121 n Y.M}, complexDerivDef_28 c → detDef_3 c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (aux_sym_10448 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (aux_sym_10448 hc) hx).1.symm))
  have h_step_2333 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, complexEventuallyNhdsDef_25 f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.aux_sym_2105 _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have aux_sym_7392 : ∀ {c c' z}, Pair ψ c c' z → aux_decl_367 ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), aux_decl_367 ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((aux_sym_211 (toP c' (aux_decl_367 ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (aux_decl_367 ψ c c') y) (G.complexDef_488 A c' (aux_decl_367 ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (aux_sym_1860 c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, auxDef_9328 ν) → ContDiffAt ℝ ∞ (fun y => G.complexDef_488 (G.aux_sym_6364 k) c' y G.top) (aux_decl_367 ψ c c' (c z)) ∧
      G.auxDef_4781 (fun y => G.complexDef_488 (G.aux_sym_6364 k) c' y G.top) (aux_decl_367 ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [aux_sym_7392 h]
    exact ((aux_sym_1860 c c' z h).2.2.2 k p).self_of_nhds
  have aux_sym_6198 : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, auxDef_9328 ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.aux_sym_6364 k (ψ z)) ∧ K.P.aux_sym_2528 s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.aux_sym_6364 k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, aux_sym_10448 h.1, h.2.2.1, (aux_sym_6390.aux_sym_10448 aux_sym_8244 ((h_step_2333 _ _ _ h1).restrict_scalars ℝ) ((h_step_2333 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.aux_sym_6364 k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(aux_sym_6407 c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((AuxNs249.aux_eq_lem_10742 G ((ev h).mono fun y q => q.2 _ (G.aux_sym_6364 k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.AuxNs5476 n V G Z K _ it).1.trans (funext fun z => ?_), (C.AuxNs5476 n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (aux_decl_361 ψ z) G.top
    rw [(aux_sym_4651 _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, aux_sym_7098⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', aux_sym_9858, aux_sym_4813⟩ := aux_sym_6198 (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, auxDef_9328 ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : AuxNs2918 ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.aux_sym_1850 (w x) * G.aux_sym_6364 (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.auxDef_4781 (G.rep (G.over ψ F fun x => G.aux_sym_1850 (w x) * G.aux_sym_6364 (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.aux_sym_1211 μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← aux_sym_7392 o] at d
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (op _ W (fun y => auxDef_3953 c' (aux_decl_367 ψ c c' y) (w (c.symm y))) W' _ _ _ (aux_sym_1860 c c' z o).1 (aux_sym_1860 c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.aux_sym_1850 (w x) * G.aux_sym_6364 (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((aux_sym_211 (toP c' (aux_decl_367 ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (aux_decl_367 ψ c c') y) (G.aux_sym_1850 (auxDef_3953 c' (aux_decl_367 ψ c c' y) (w (c.symm y))) (G.complexDef_488 (G.aux_sym_6364 (l.map Prod.snd)) c' (aux_decl_367 ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.aux_sym_1850 (w (c.symm y))) * G.aux_sym_6364 (l.map Prod.snd)) rfl, ((aux_sym_9368 c' (aux_sym_10448 u'.1) _ q.1).1 _).2.2, (aux_sym_9616 c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, aux_sym_5336.congr_of_eventuallyEq e, (AuxNs249.aux_eq_lem_10742 G e).trans (aux_sym_5555.trans ?_)⟩
      rw [show K.ι (K.aux_sym_1211 μ s) = fun x => G.aux_sym_1211 (μ x) (K.ι s x) from funext (a1 s), ((t2 c (aux_sym_10448 u.1) _ m).1 fun x => G.aux_sym_1211 (μ x)).2.1, ((aux_sym_9222 c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (AuxNs249.aux_eq_lem_5923 G u.2.2.self_of_nhds.2).1, s1, aux_sym_9858, aux_sym_1492 _ (G.aux_sym_6364 (l.map Prod.snd)) rfl, aux_sym_1492 _ ((fun x => G.aux_sym_1211 (ν x)) * G.aux_sym_6364 (l.map Prod.snd)) rfl,
        ((aux_sym_9368 c' (aux_sym_10448 u'.1) _ aux_sym_1323).1 _).2.2, ((aux_sym_9616 c' u'.1 _ aux_sym_1323).2.2.2.2.2.2.1 ν).1, (AuxNs249.aux_eq_lem_5923 G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨aux_sym_10448 u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.aux_sym_2528 t = K.aux_sym_1211 μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(aux_sym_6407 c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', aux_sym_9858, aux_sym_4813, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← aux_sym_7098, ← aux_sym_1112 _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end aux_sym_7646.aux_sym_8701
