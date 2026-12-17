import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.MvpolyPolyNs21

noncomputable section

open Filter Topology

abbrev aux_sym_1603 (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma analytic_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma complex_analytic_of_linear_map_lem_3 {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using analytic_lem_2 B.toLinearMap x

lemma complex_analytic_lem_92 {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma complex_analytic_of_linear_map_lem_7 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : aux_sym_1603 r p N) :
    AnalyticAt ℂ (fun w : aux_sym_1603 r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : aux_sym_1603 r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (complex_analytic_lem_92 i _).comp ((complex_analytic_of_linear_map_lem_3 A _).comp h1)

lemma eq_of_complex_lem_87 {N : ℕ} (t : Fin N → ℂ) : aux_sym_6659 0 t = t := by
  funext i
  simp [aux_sym_6659]

abbrev auxDef_8039 (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def aux_sym_5005 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : aux_sym_1603 r p N) :
    Option (auxDef_8039 r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def linearMapComplexOptionDef_2 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (auxDef_8039 r p N k) → ℂ) :
    aux_sym_1603 r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma eq_of_linear_map_complex_lem_3 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : aux_sym_1603 r p N) : aux_sym_5005 A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma eq_of_linear_map_complex_lem_17 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : aux_sym_1603 r p N) : linearMapComplexOptionDef_2 A k (aux_sym_5005 A k hk w) = (w.1, w.2.1, A.symm (aux_sym_6659 k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [aux_sym_5005, aux_sym_6659, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma complex_of_linear_map_lem_2 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    linearMapComplexOptionDef_2 (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (aux_sym_7117 N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (aux_sym_7117 N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, aux_sym_7117]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, aux_sym_7117]

lemma eq_zero_of_linear_map_complex_lem_3 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    aux_sym_5005 A k hk (0 : aux_sym_1603 r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [aux_sym_5005]

lemma eq_zero_of_linear_map_complex_lem_11 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    linearMapComplexOptionDef_2 (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma complex_analytic_of_linear_map_lem_6 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : aux_sym_1603 r p N) : AnalyticAt ℂ (aux_sym_5005 A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => aux_sym_5005 A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => aux_sym_5005 A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : aux_sym_1603 r p N => A w.2.2 ⟨k, hk⟩) x
    exact complex_analytic_of_linear_map_lem_7 A _ x
  · show AnalyticAt ℂ (fun w : aux_sym_1603 r p N => w.1 a) x
    exact (complex_analytic_lem_92 a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : aux_sym_1603 r p N => w.2.1 b) x
    exact (complex_analytic_lem_92 b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : aux_sym_1603 r p N => A w.2.2 i.1) x
    exact complex_analytic_of_linear_map_lem_7 A _ x

lemma complex_analytic_of_linear_map_lem_10 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (auxDef_8039 r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => linearMapComplexOptionDef_2 (r := r) (p := p) A k v) v0 := by
  simp only [linearMapComplexOptionDef_2]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => complex_analytic_lem_92 _ _
  · exact AnalyticAt.pi fun b => complex_analytic_lem_92 _ _
  · refine (complex_analytic_of_linear_map_lem_3 A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact complex_analytic_lem_92 _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact complex_analytic_lem_92 _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma complex_analytic_exists_of_linear_map_lem (hW : complexAnalyticNhdsDef_2) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : aux_sym_1603 r p N → ℂ) (hP : AnalyticAt ℂ P 0) (h_step_28935 : aux_sym_2032 A k P)
    (h_step_39849 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (aux_sym_7117 N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : aux_sym_1603 r p N → ℂ, AnalyticAt ℂ g 0 → aux_sym_2032 A k g →
      ∃ (h : aux_sym_1603 r p N → ℂ) (R : Fin μ → aux_sym_1603 r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ aux_sym_2032 A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have h_step_26621 : analyticOrderAt
      (fun u : ℂ => (P ∘ linearMapComplexOptionDef_2 A k) (fun o : Option (auxDef_8039 r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply h_step_39849
    filter_upwards [h] with u hu
    simpa [complex_of_linear_map_lem_2] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp h_step_26621
  refine ⟨μ, fun g hg hgd => ?_⟩
  have h_step_31418 : AnalyticAt ℂ (P ∘ linearMapComplexOptionDef_2 A k) 0 := hP.comp_of_eq (complex_analytic_of_linear_map_lem_10 A k 0) (eq_zero_of_linear_map_complex_lem_11 A k)
  have h_step_48195 : AnalyticAt ℂ (g ∘ linearMapComplexOptionDef_2 A k) 0 := hg.comp_of_eq (complex_analytic_of_linear_map_lem_10 A k 0) (eq_zero_of_linear_map_complex_lem_11 A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (auxDef_8039 r p N k) (P ∘ linearMapComplexOptionDef_2 A k) μ h_step_31418 hμ.symm (g ∘ linearMapComplexOptionDef_2 A k) h_step_48195
  have aux_sym_9572 : Tendsto (aux_sym_5005 A k hk) (𝓝 (0 : aux_sym_1603 r p N)) (𝓝 0) := by
    have := (complex_analytic_of_linear_map_lem_6 A k hk (0 : aux_sym_1603 r p N)).continuousAt.tendsto
    rwa [eq_zero_of_linear_map_complex_lem_3] at this
  have heq1 := heq.comp_tendsto aux_sym_9572
  have hs : AnalyticAt ℂ (fun w : aux_sym_1603 r p N => fun y => aux_sym_5005 A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (complex_analytic_lem_92 (some y) _).comp (complex_analytic_of_linear_map_lem_6 A k hk 0)
  refine ⟨h ∘ aux_sym_5005 A k hk, fun i w => R i (fun y => aux_sym_5005 A k hk w (some y)),
    hh.comp_of_eq (complex_analytic_of_linear_map_lem_6 A k hk 0) (eq_zero_of_linear_map_complex_lem_3 A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [eq_zero_of_linear_map_complex_lem_3])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => aux_sym_5005 A k hk w (some y)) =
      R i (fun y => aux_sym_5005 A k hk (w.1, w.2.1, A.symm (aux_sym_6659 (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (aux_sym_6659 (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [aux_sym_6659]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, h_step_28935] with w h1 h2 h3
    simp only [Function.comp_apply, eq_of_linear_map_complex_lem_17, eq_of_linear_map_complex_lem_3] at h1
    rw [h2, h1, ← h3]
    rfl

def aux_sym_3264 {r p N s : ℕ} (P : Fin s → aux_sym_1603 r p N → ℂ) (g : aux_sym_1603 r p N → ℂ) : Prop :=
  ∃ H : Fin s → aux_sym_1603 r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma aux_sym_3264.congr {r p N s : ℕ} {P : Fin s → aux_sym_1603 r p N → ℂ} {g g' : aux_sym_1603 r p N → ℂ}
    (h : aux_sym_3264 P g) (e : g =ᶠ[𝓝 0] g') : aux_sym_3264 P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma aux_sym_3264.aux_sym_256 {r p N s : ℕ} {P : Fin s → aux_sym_1603 r p N → ℂ} : aux_sym_3264 P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma aux_sym_3264.add {r p N s : ℕ} {P : Fin s → aux_sym_1603 r p N → ℂ} {g1 g2 : aux_sym_1603 r p N → ℂ}
    (h1 : aux_sym_3264 P g1) (h2 : aux_sym_3264 P g2) : aux_sym_3264 P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, h_step_6656, e1⟩ := h1
  obtain ⟨H2, h_step_43708, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (h_step_6656 j).fun_add (h_step_43708 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma aux_sym_3264.aux_lem_454 {r p N s : ℕ} {P : Fin s → aux_sym_1603 r p N → ℂ} {a g : aux_sym_1603 r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : aux_sym_3264 P g) : aux_sym_3264 P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma aux_sym_3264.gen {r p N s : ℕ} (P : Fin s → aux_sym_1603 r p N → ℂ) (aux_sym_3336 : Fin s) : aux_sym_3264 P (P aux_sym_3336) :=
  ⟨fun j _ => if j = aux_sym_3336 then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma aux_sym_3264.aux_sym_39 {r p N s : ℕ} {P : Fin s → aux_sym_1603 r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → aux_sym_1603 r p N → ℂ) (h : ∀ i, aux_sym_3264 P (g i)) : aux_sym_3264 P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, aux_sym_3264 P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (aux_sym_3264.aux_sym_256 : aux_sym_3264 P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma aux_lem_2677 (hW : complexAnalyticNhdsDef_2) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → aux_sym_1603 r p N → ℂ) (hT : linearMapComplexAnalyticDef_3 A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → aux_sym_1603 r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : aux_sym_1603 r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → aux_sym_1603 r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ aux_sym_2032 A k (φ γ)) ∧
        aux_sym_3264 P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [eq_of_complex_lem_87]
    · exact aux_sym_3264.aux_sym_256.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro aux_sym_1427
    have h_step_21857 : k < s := by omega
    have h_step_47642 : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, aux_sym_2720⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := complex_analytic_exists_of_linear_map_lem hW A k h_step_47642 (P ⟨k, h_step_21857⟩) (hT.2 ⟨k, h_step_21857⟩).1
      (hT.2 ⟨k, h_step_21857⟩).2.1 (hT.2 ⟨k, h_step_21857⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((complex_analytic_of_linear_map_lem_7 A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := aux_sym_2720 Φ hΦ
    choose hq R h_step_28411 hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : aux_sym_3264 P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (i : ℕ))) := by
      refine aux_sym_3264.aux_sym_39 _ fun γ => aux_sym_3264.aux_lem_454 (hM γ) ?_
      refine (aux_sym_3264.aux_lem_454 (h_step_28411 γ) (aux_sym_3264.gen P ⟨k, h_step_21857⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, h_step_47642⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem aux_lem_32228 (hW : complexAnalyticNhdsDef_2) : linearMapComplexAnalyticDef_6 := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, aux_sym_2720⟩ := aux_lem_2677 hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := aux_sym_2720 Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma mvpoly_complex_of_norm_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma matrix_complex_of_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun aux_sym_1303 : Fin n × Fin n => F aux_sym_1303.1 aux_sym_1303.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun aux_sym_1303 : Fin n × Fin n => F aux_sym_1303.1 aux_sym_1303.2 w) i).symm
  have h_step_55675 : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun aux_sym_1303 : Fin n × Fin n => F aux_sym_1303.1 aux_sym_1303.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [h_step_55675]
  exact mvpoly_complex_of_norm_lem_2 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun aux_sym_1303 w => F aux_sym_1303.1 aux_sym_1303.2 w) x
    (fun aux_sym_1303 => hF aux_sym_1303.1 aux_sym_1303.2)

open Matrix in
theorem aux_lem_13954 (h4 : linearMapComplexAnalyticDef_6) : linearMapComplexAnalyticDef_7 := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, aux_sym_2720⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := aux_sym_2720 (fun _ => 1) analyticAt_const
  choose φ H hφ hH h_step_15933 using fun γ => aux_sym_2720 (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨matrix_complex_of_norm_lem φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have aux_sym_3246 : ∀ᶠ w in 𝓝 (0 : aux_sym_1603 r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (aux_sym_6659 s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact aux_sym_3246.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr h_step_15933] with w hw1 h_step_43837 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, h_step_43837 γ]
      simp [hP]
    have aux_sym_6395 : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have aux_sym_398 : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact aux_sym_6395
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at aux_sym_398
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact aux_sym_398

theorem aux_lem_11614 (hW : complexAnalyticNhdsDef_2) : linearMapComplexAnalyticDef_7 := aux_lem_13954 (aux_lem_32228 hW)

end

end aux_sym_2662.F.MvpolyPolyNs21
