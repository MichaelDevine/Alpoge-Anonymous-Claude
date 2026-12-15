import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2584Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights E
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_le_lem_2314)

section CMFieldProperties
variable {ι V : Type} {e : ℝ}

def coreArithmeticDef_2758 (e : ℝ) (r : WittSubspaceNs74 ι V) : WittSubspaceNs74 ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (absDef_202 e)⟩ }

theorem core_arithmetic_le_lem_3964 (o : V) (r : WittSubspaceNs74 ι V) : (coreArithmeticDef_2758 e r).K o = (r.K o).map (absDef_202 e) := by
  unfold WittSubspaceNs74.K ArtinGaloisJoinNs.map
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_lem_9694, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem core_arithmetic_le_lem_216 {θ k : ℝ} (he : 0 ≤ e) (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem core_arithmetic_eq_lem_13884 {k : ℕ} {A : Set V} (he : 0 ≤ e) (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / 4) (hk : 1 ≤ k) {x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)}
    (h : x.CoreArithmeticNs186 fun a => a.ConvexMeasureSitesNs2 k ∧ a.ArtinGaloisNs846 A) (h' : x.CoreArithmeticNs186 (absDef_424 (2 * e))) :
    (x.map (absDef_202 e)).CoreArithmeticNs186 fun a => a.ConvexMeasureSitesNs2 k ∧ a.ArtinGaloisNs846 A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, core_arithmetic_le_lem_216 he matrix_linear_eq_zero_lem_1192 h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMFieldProperties

@[reducible] def IsCoreArithmeticLePred212 (e : ℝ) (T : WittSubspaceNs848) : WittSubspaceNs848 := { T with rules := T.rules.map (coreArithmeticDef_2758 e) }

variable {T : WittSubspaceNs848} {polynomial_rings_prop_lem_952 : T.V → ℝ} {e : ℝ}

theorem card_eq_lem_666 (wf : T.MatrixLinearNs126) (he : 0 ≤ e) (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / 4) (sp : IsCoreArithmeticLePred260 T polynomial_rings_prop_lem_952 e) : (IsCoreArithmeticLePred212 e T).MatrixLinearNs126 := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg absDef_456 (core_arithmetic_le_lem_3964 T.o r)).trans (abs_le_lem_2314 _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, core_arithmetic_le_lem_216 he matrix_linear_eq_zero_lem_1192 s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [core_arithmetic_le_lem_3964]
      exact core_arithmetic_eq_lem_13884 he matrix_linear_eq_zero_lem_1192 wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem core_arithmetic_prop_lem_1648 {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : CoprimeLogStruct T Q J q y a) :
    CoprimeLogStruct (IsCoreArithmeticLePred212 e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.norm_lt_of_prime_lem r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.norm_lt_of_prime_lem r hr).1 f hf

theorem core_arithmetic_eq_lem_3106 {len : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (ArtinGaloisJoinNs.map (absDef_202 e) x) (ArtinGaloisJoinNs.map (absDef_202 e) x'))
    (h : IsCoreArithmeticLePred464 (IsCoreArithmeticLePred212 e T) (fun v => (1 - e) * polynomial_rings_prop_lem_952 v - e) len dp 0 η) :
    IsCoreArithmeticLePred464 T polynomial_rings_prop_lem_952 (fun x x' => F * len (x.map (absDef_202 e)) (x'.map (absDef_202 e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [core_arithmetic_le_lem_3964] at h₀
  have h₁ : ((coreArithmeticDef_2758 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((coreArithmeticDef_2758 e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r).map (absDef_202 e)) f.P +
      len ((combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r).map (absDef_202 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r).map (absDef_202 e)) (f.P.map (absDef_202 e)) +
        F * len ((combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r).map (absDef_202 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) (r.K T.o)
  change F * ((((coreArithmeticDef_2758 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r).map (absDef_202 e)) ((r.K T.o).map (absDef_202 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem witt_subspace_le_lem_1042 : IsCoreArithmeticEqPred2650 := by
  intro hD L hL T polynomial_rings_prop_lem_952 c E wf hτ hc hE sp J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  obtain ⟨s, coreArithmeticDef_2880, h_step_hyp_6876, convexMeasureDef_132, sF, witt_subspace_eq_of_mvpoly_poly_lem_350⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have MatrixLinearNs1284 : 4 ≤ coreArithmeticDef_2604 c T.n E := by
    have pos : 0 < coreArithmeticDef_2604 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold coreArithmeticDef_2104 at matrix_eq_zero_lem_168 ⊢
  generalize coreArithmeticDef_2604 c T.n E = F at *
  have CoreArithmeticNs2568 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) CoreArithmeticNs2568
  generalize (1 : ℝ) / E = e at *
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_le_hyp_10682 : (4 : ℝ) ≤ F := by exact_mod_cast MatrixLinearNs1284
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_lt_hyp_1158 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have ArtinGaloisNs1316 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg _).trans matrix_eq_zero_lem_168
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ := hL (IsCoreArithmeticLePred212 e T) (fun v => (1 - e) * polynomial_rings_prop_lem_952 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨card_eq_lem_666 wf he matrix_linear_eq_zero_lem_1192 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coreArithmeticDef_2880.trans ArtinGaloisNs1316, h_step_hyp_6876, convexMeasureDef_132,
      sF.trans (mul_le_mul_of_nonneg_right ArtinGaloisNs1316 s.convex_measure_le_lem_744.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact core_arithmetic_le_lem_216 he matrix_linear_eq_zero_lem_1192 (sp r hr).1 (sp r hr).2.1)
    matrix_eq_zero_lem_168 M hM (h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by linarith) ConvexMeasureNs1902))
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_not_hyp_164, ex, un, h_mem_hyp_2170, h_step_hyp_48762, rules⟩ := hy y a (core_arithmetic_prop_lem_1648 hV)
  have σ1 : 1 ≤ σ := by linarith
  have MatrixLinearNs996 := s.convex_measure_le_lem_744
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_mem_hyp_2170) MatrixLinearNs996.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) convexMeasureDef_132
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_not_hyp_164, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_mem_hyp_2170).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_hyp_48762)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_hyp_48762
  · have law := witt_subspace_eq_of_mvpoly_poly_lem_350 p W ζ σ X y' T.k wf.card.2.2 ex un h_mem_hyp_2170 h_step_hyp_48762
    refine ⟨_, law, core_arithmetic_eq_lem_3106 he matrix_linear_eq_zero_lem_1192 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) linear_recurrence_eq_lem_476, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end Arithmetic2.EffectiveAbcEngine
