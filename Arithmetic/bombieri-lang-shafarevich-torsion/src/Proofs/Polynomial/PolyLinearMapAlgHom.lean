import Proofs.Measure.MeasurableMeasureIntegral18

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701.AuxNs4719
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n} {K : AuxNs400 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem aux_lem_32395 (h : ∃ X, K.aux_decl_536 X a) : K.aux_decl_536 (K.aux_decl_385 a) a := by
  rw [AuxNs400.aux_decl_385, dif_pos h]
  exact h.choose_spec
theorem aux_lem_361 (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) : K.aux_decl_536 (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem aux_sym_60 (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) : K.aux_decl_536 (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.aux_decl_536 X a) : K.aux_decl_536 (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) : K.aux_decl_536 (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem aux_sym_2745 (c : ℂ) : K.aux_decl_536 (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem aux_sym_5461 (f : Polynomial ℂ) (h : K.aux_decl_536 X a) : K.aux_decl_536 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem aux_sym_473 (h : K.aux_decl_536 X a) : K.aux_decl_536 (aux_sym_178 n X) fun x => aux_sym_178 n (a x) := by
  simpa only [map_sum, map_smul, aux_sym_178, aux_sym_297] using aux_sym_5461 (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (aux_sym_118 n) k) h

theorem mk (h : ∀ s, eventuallyNhdsNormDef (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.aux_decl_536 X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem aux_sym_1588 {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (aux_sym_6713 : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (aux_sym_6713 u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : AuxStruct121 n Z.M → E n → F} (R' : AuxStruct121 n Z.M → E n → F) (hs : ∀ x : Z.M, detDef_3 (chartAt (E n) x))
    (h : ∀ c, detDef_3 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem aux_sym_387 {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem aux_sym_828 {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem aux_sym_5744 (c : AuxStruct121 n Z.M) (y : E n) : G.complexDef_488 (a + b) c y = G.complexDef_488 a c y + G.complexDef_488 b c y := by simp only [AuxNs3443.complexDef_488, Pi.add_apply, mul_add, add_mul]
theorem aux_eq_lem_16047 (r : ℂ) (c : AuxStruct121 n Z.M) (y : E n) : G.complexDef_488 (r • a) c y = r • G.complexDef_488 a c y := by simp only [AuxNs3443.complexDef_488, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem aux_sym_115 (w : ∀ j, aux_sym_7418 G.N (G.a j) 1 ∧ aux_sym_7418 G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.aux_sym_6275 f y) - G.aux_sym_6275 g y = G.sumDef_89 f y - G.auxDef_4781 f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, aux_sym_874 j g y = G.N (aux_sym_874 j f y) ∧ aux_decl_11 j g y = G.N (aux_decl_11 j f y) := fun j => by simp [aux_sym_874, aux_decl_11, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem aux_sym_8482 (c : AuxStruct121 n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.aux_sym_2528 s)) c y = q ∧ G.rep (K.ι (K.P.aux_sym_310 s)) c y = p := by
  have e1 : K.P.aux_sym_2528 s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.aux_sym_310 s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, AuxNs3443.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end aux_sym_7646.aux_sym_8701.AuxNs4719
