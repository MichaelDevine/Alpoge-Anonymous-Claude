import Proofs.MvPolynomial.MvpolyMatrixDetIff4
import Proofs.Matrix.MatrixDetRingHom34
import Proofs.MvPolynomial.MvpolyMatrixComplex61

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_360
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.Z.AuxNs34
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {s : ℕ} {w : aux_sym_8737 s}

lemma exists_of_complex_lem_9 {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), AuxNs2654 η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma complex_analytic_of_deriv_lem_5 {ι : Type} {f : ι → aux_sym_8737 s → ℂ} {u : ι → ℝ} {r : ℝ} (aux_sym_6612 : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  aux_sym_2281.IntegralMatrixNs.complex_analytic_of_deriv_lem_3 aux_sym_6612 (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => aux_sym_2281.IntegralMatrixNs.aux_sym_215 (d i) hx j) isOpen_ball fun i _ ht => b i _ (aux_sym_2281.IntegralMatrixNs.aux_sym_2698 hx ht)
lemma eventually_nhds_le_of_complex_lem_5 {κ : Type} [Fintype κ] {β : aux_sym_8737 s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, AuxNs251 (aux_sym_8325 s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖aux_sym_1254 (aux_sym_8325 s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (complex_analytic_lem_41 analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : AuxStruct54} {M M' : ℕ} {γ δ : aux_sym_5527 D.n} {x p : aux_sym_3583 D.n ℝ}
lemma aux_sym_10111 (h : M' ∣ M) (g : γ ∈ D.aux_sym_5807 M) : γ ∈ D.aux_sym_5807 M' := aux_lem_26490 g fun i j => (Int.natCast_dvd_natCast.2 h).trans (aux_sym_8451 g i j)
lemma aux_decl_195 {a : aux_sym_5527 D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.aux_sym_5807 M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.aux_sym_5807 M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.aux_sym_5807 M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.aux_sym_5807 (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (aux_sym_8451 g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.aux_sym_5807 (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have aux_sym_7858 : ∑' γ : D.aux_sym_5807 (M' * (B + 1)), (D.aux_sym_5807 M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (aux_sym_10111 (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans aux_sym_7858), norm_neg] at this
  exact this.false

variable (c : AuxStruct68 D) {z z' : aux_sym_8737 s → aux_sym_8737 c.N}
def aux_decl_833 (γ : aux_sym_5527 D.n) (z : aux_sym_8737 s → aux_sym_8737 c.N) (w : aux_sym_8737 s) : aux_sym_8737 c.N := c.cd (aux_sym_47 γ (c.pt (z w)))
open Classical in
def aux_sym_8752 (W : Set (aux_sym_3583 D.n ℝ)) (F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ) (z : aux_sym_8737 s → aux_sym_8737 c.N) (w : aux_sym_8737 s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma aux_mem_lem_2605 {v : aux_sym_8737 c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma aux_eq_lem_9066 (g : γ ∈ D.aux_sym_5807 M) (h : z w ∈ c.Ω) : aux_decl_833 c γ z w ∈ c.Ω ∧ c.pt (aux_decl_833 c γ z w) = aux_sym_47 γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (aux_sym_3705 g (aux_mem_lem_2605 h))).1, (c.bij.2 _ (aux_sym_3705 g (aux_mem_lem_2605 h))).2.1⟩
lemma complex_analytic_lem_15 (g : γ ∈ D.aux_sym_5807 M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (aux_decl_833 c γ z) w :=
  (c.aux_sym_5811 γ (aux_sym_9554.aux_decl_416 g) _ h).comp a
lemma aux_lem_361 (aux_sym_7063 : AuxNs3713) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, aux_sym_138 θ c₀ (c.pt (z' w')) = aux_sym_138 θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := aux_sym_7063 D M κ θ 𝒯 M0 aux_sym_7414 b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' aux_sym_5336 aux_sym_5555 aux_sym_3657
  rw [← aux_sym_3657, aux_sym_5336, aux_sym_5555]
variable {W : Set (aux_sym_3583 D.n ℝ)} {F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ}
lemma eq_of_nhds_lem_2 (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : aux_sym_8752 c W F z w = aux_sym_8752 c W F z' w := by
  rw [aux_sym_8752, aux_sym_8752, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma sum_eq_of_eventually_nhds_lem (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.aux_sym_5807 M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] aux_decl_833 c δ z) : ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c W F (aux_decl_833 c γ z') w = ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c W F (aux_decl_833 c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.aux_sym_5807 M)).tsum_eq fun γ => aux_sym_8752 c W F (aux_decl_833 c γ z) w]
  refine tsum_congr fun γ => eq_of_nhds_lem_2 hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (aux_eq_lem_9066 g k.1).2, ← aux_sym_10665.P.aux_sym_10662]; rfl
lemma complex_deriv_of_analytic_lem_6 {U : aux_sym_5898 D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (aux_sym_8752 c (D.aux_sym_179 U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.aux_sym_179 U p
  · obtain ⟨w₁, aux_sym_5336, aux_sym_5555⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.aux_sym_179 U p := fun w' hw => ⟨aux_mem_lem_2605 (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.aux_sym_5420.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected aux_sym_5336
          (aux_sym_5555.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.AuxNs171} {a : ℕ} {𝒜 : Fin a → aux_sym_5046 D.n ℚ} {c₀ : Fin (C.r M)} {β : aux_sym_8737 s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def aux_sym_10258 (w : aux_sym_8737 s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ aux_sym_36 C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma aux_eq_lem_12292 {α : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D α) (g : δ ∈ D.aux_sym_5807 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    aux_sym_138 (C.θ 3) i (aux_sym_192 D (aux_sym_5088 δ * α) x) j = aux_sym_138 (C.θ 3) i (aux_sym_192 D α x) j := by
  rw [aux_lem_29333, aux_eq_lem_7574]
  exact aux_lem_26092 (aux_lem_1605 (aux_sym_5404 C) g (aux_sym_5080 h m)) i j
variable (L : AuxNs5727 M 𝒜)
include L
lemma aux_decl_259 (C : D.AuxNs171) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (aux_sym_162 L)).1
lemma aux_sym_369 (i : Fin a) : D.AuxNs199 D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma aux_eq_lem_16039 (g : γ ∈ D.aux_sym_5807 M) (m : x ∈ D.X) : aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) = aux_sym_36 C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact aux_lem_26092 (aux_lem_1605 (aux_decl_259 L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← aux_eq_lem_7574]
  exact (congrArg (aux_sym_138 (C.θ 3) j · j') ((aux_lem_29333 _ _ x).symm.trans (congrArg (aux_sym_192 D · x) e))).trans (aux_eq_lem_12292 (aux_sym_369 L i) d m j j')
lemma aux_sym_10258.aux_sym_192 (h : aux_sym_10258 c z 𝒜 c₀ β w) (g : γ ∈ D.aux_sym_5807 M) : aux_sym_10258 c (aux_decl_833 c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(aux_eq_lem_9066 g k.2.1).2, aux_eq_lem_16039 L g (aux_mem_lem_2605 k.2.1)]
  exact ⟨complex_analytic_lem_15 g k.2.1 k.1, (aux_eq_lem_9066 g k.2.1).1, (aux_lem_28682 (aux_lem_1605 (aux_decl_259 L C) g (aux_mem_lem_2605 k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma aux_sym_10258.aux_lem_361 (aux_sym_7063 : AuxNs3713) (h : aux_sym_10258 c z 𝒜 c₀ β w) (h' : aux_sym_10258 c z' 𝒜 c₀ β w) : ∃ γ ∈ D.aux_sym_5807 M, z' =ᶠ[𝓝 w] aux_decl_833 c γ z := by
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := h.self_of_nhds
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((aux_decl_259 L C).sep _ (aux_mem_lem_2605 a2) _ (aux_mem_lem_2605 aux_sym_6691)).1 (aux_sym_4935 a3 aux_sym_5404 fun j => congrFun (aux_sym_9087.trans aux_sym_6438.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.aux_sym_192 L g).self_of_nhds
  exact ⟨γ, g, aux_sym_360.aux_lem_361 aux_sym_7063 L.1 (aux_sym_162 L) (aux_decl_259 L C) d1 aux_sym_8407 d2 d3 ((c.bij.1 _ aux_sym_6691).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.aux_sym_192 L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (aux_sym_7063 : AuxNs3713) (aux_sym_5807 : AuxNs4880) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : aux_sym_4509 (aux_sym_36 C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : aux_sym_36 C M 𝒜 c₀ x = β w) :
    ∃ z, aux_sym_10258 c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_7063 D M _ _ _ L.1 (aux_sym_162 L) (aux_decl_259 L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = aux_sym_138 (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := aux_sym_5336.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ aux_sym_5555.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ aux_sym_3657 :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089
  obtain ⟨x', m', n', e⟩ := (aux_sym_5807 D C M a 𝒜 c₀ L p hp p0).1 _ aux_sym_5404.1 ⟨T, hT, aux_sym_7089⟩
  have r := (aux_sym_9087 ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have aux_sym_6544 : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((aux_decl_259 L C).sep _ m' _ (aux_mem_lem_2605 aux_sym_6691)).1 (aux_sym_4935 n' aux_sym_6544 (congrFun r))
  exact ⟨aux_sym_8407, aux_sym_6691, aux_sym_6544, ((congrArg _ e2).trans (aux_eq_lem_16039 L g m')).trans e⟩

end aux_sym_6671.Z.aux_sym_360
