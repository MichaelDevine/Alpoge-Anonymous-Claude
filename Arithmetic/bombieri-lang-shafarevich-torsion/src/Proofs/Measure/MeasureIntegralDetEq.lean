import Proofs.Measure.MeasurableMeasureIntegral20
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs5621
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n}

theorem aux_decl_190 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.aux_sym_6275 f y = G.aux_sym_6275 g y := by
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11, h.fderiv_eq]

theorem aux_decl_271 (y : E n) : G.aux_sym_6275 (fun _ => 0) y = 0 := by
  simp [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11]

variable [FiniteDimensional ℂ V] (C : AuxStruct12) (K : AuxNs400 G Z) {c : AuxStruct121 n Z.M} (sc : detDef_3 c) {A : Set (E n)} (a : A ⊆ c.target)
include C sc a

theorem aux_decl_367 (s s' : K.S) {F g : E n → V} (z : ∀ x ∉ c.source, K.ι s' x = 0) (r : ∀ y ∈ c.target, G.rep (K.ι s') c y = g y) (aux_sym_6713 : ∀ y ∉ A, g y = 0)
    (hF : ∀ y ∈ A, G.rep (K.ι s) c y = F y) : K.P.Q s s' = ∫ y, G.q (F y) (g y) := by
  have e1 : ∫ x in c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x m => by rw [z x m, map_zero, zero_div]
  have e2 := ((C.aux_sym_8836 n V G Z).1 _ _ ((K.range _).1 ⟨s, rfl⟩) ((K.range _).1 ⟨s', rfl⟩)).2 K.μ K.aux_sym_10069 c sc _ Set.Subset.rfl c.open_source.measurableSet
  have aux_sym_7858 : ∫ y in c.target, G.q (F y) (g y) = ∫ y, G.q (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y m => by rw [aux_sym_6713 y fun w => m (a w), map_zero]
  rw [c.image_source_eq_target] at e2
  refine ((C.AuxNs4719 n V G Z K).2.2.2.2.2.2.2.1 s s').trans (e1.symm.trans (e2.trans (Eq.trans (setIntegral_congr_fun c.open_target.measurableSet fun y m => ?_) aux_sym_7858)))
  change G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = G.q (F y) (g y)
  by_cases w : y ∈ A
  · rw [r y m, hF y w]
  · rw [r y m, aux_sym_6713 y w, map_zero, map_zero]

theorem aux_sym_62 (u v : K.S) {f : E n → V} (t : AuxNs147 A f) (e : K.ι v = G.ext c f) : K.P.Q (K.d u) v = -K.P.Q u (K.d v) := by
  have R := C.D2 n V G Z
  have aux_sym_5652 := (R.2.2.1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sc
  have aux_sym_9299 := (R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 c sc
  obtain ⟨-, x1, aux_sym_9368⟩ := R.2.2.2 c A f sc a t
  rw [← e] at x1 aux_sym_9368
  obtain ⟨A₁, k, i, l⟩ := exists_compact_between t.1 c.open_target a
  obtain ⟨A', f', t', e'⟩ := (C.aux_sym_8961.2 n V A₁ c.target (G.rep (K.ι u) c) k c.open_target l fun y m => (aux_sym_5652 y m).1.contDiffWithinAt).1
  rw [aux_decl_367 C K sc a (K.d u) v (F := G.aux_sym_6275 f') (g := f) (fun x m => by rw [e]; exact Set.indicator_of_notMem m _) x1 t.2.2 fun y m => by
      rw [K.d_eq, (aux_sym_5652 y (a m)).2]
      exact aux_decl_190 (mem_of_superset (mem_interior_iff_mem_nhds.1 (i m)) fun z w => (e' z w).symm),
    aux_decl_367 C K sc a u (K.d v) (F := f') (g := G.aux_sym_6275 f) (fun x m => by rw [K.d_eq, aux_sym_9368]; exact Set.indicator_of_notMem m _) (fun y m => by
      rw [K.d_eq, (aux_sym_9299 y m).2]
      exact aux_decl_190 (mem_of_superset (c.open_target.mem_nhds m) x1)) (fun y m => (aux_decl_190 (mem_of_superset (t.1.isClosed.isOpen_compl.mem_nhds m) t.2.2)).trans (aux_decl_271 y))
      fun y m => (e' y (interior_subset (i m))).symm]
  exact C.aux_sym_2639 n V G A' A f' f t' t

end AuxNs5621

theorem aux_lem_4369 : AuxStruct12 → auxDef_4382 := by
  intro C n V _ _ _ G Z K u v
  have R := C.D2 n V G Z
  obtain ⟨m, x, A, χ, P, -⟩ := C.aux_sym_8961.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ) fun x => ⟨Z.aux_sym_5811 x, mem_chart_source _ x, univ_mem⟩
  generalize (fun l => chartAt (E n) (x l)) = c at P
  have sc : ∀ l, detDef_3 (c l) := fun l => ((C.D1 n Z).1 _ (P.aux_sym_5811 l)).1
  have t : ∀ l, AuxNs147 (A l) fun y => χ l y ^ 2 • G.rep (K.ι v) (c l) y := fun l =>
    (C.aux_sym_8961.2 n V (A l) (c l).target (G.rep (K.ι v) (c l)) (P.test l).1 (c l).open_target (P.sub l) fun y w =>
      ((R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 _ (sc l) y w).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) (fun y => χ l y ^ 2)
        ⟨(P.test l).1, (P.test l).2.1.pow 2, fun y w => by simp only [(P.test l).2.2 y w, zero_pow two_ne_zero]⟩
  choose s hs using fun l => (K.range _).2 (R.2.2.2 (c l) (A l) _ (sc l) (P.sub l) (t l)).1
  have e : v = ∑ l, s l := K.inj (funext fun z => by
    rw [map_sum, Finset.sum_apply, ← one_smul ℝ (K.ι v z), ← P.sum z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, AuxNs3443.ext]
    by_cases w : z ∈ (c l).source
    · rw [Set.indicator_of_mem w, Set.indicator_of_mem w, ContinuousLinearMap.map_smul_of_tower, ← ((R.1 _ z).2 _ (sc l) w).1]
    · rw [Set.indicator_of_notMem w, Set.indicator_of_notMem w, zero_smul])
  have h := fun l => AuxNs5621.aux_sym_62 C K (sc l) (P.sub l) u (s l) (t l) (hs l)
  have q : ∀ (a : K.S) (b : Fin m → K.S), K.P.Q a (∑ l, b l) = ∑ l, K.P.Q a (b l) := fun a b => by simp only [AuxNs1780.Q, map_sum, inner_sum]
  clear hs t
  rw [e, map_sum, q, q, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => h l

end aux_sym_7646.aux_sym_8701
