import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.LinearRecurrenceNs42

noncomputable section

open Filter Topology

abbrev tensorLiouvilleDef_40 (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma linear_recurrence_prop_lem_114 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma linear_recurrence_eq_lem_264 {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using linear_recurrence_prop_lem_114 B.toLinearMap x

lemma linear_recurrence_eq_lem_622 {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma linear_recurrence_eq_lem_702 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : tensorLiouvilleDef_40 r p N) :
    AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (linear_recurrence_eq_lem_622 i _).comp ((linear_recurrence_eq_lem_264 A _).comp h1)

lemma linear_recurrence_eq_lem_74 {N : ℕ} (t : Fin N → ℂ) : IsCoreArithmeticLtPred56 0 t = t := by
  funext i
  simp [IsCoreArithmeticLtPred56]

abbrev LinearRecurrenceStruct16 (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def linearRecurrenceDef_110 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : tensorLiouvilleDef_40 r p N) :
    Option (LinearRecurrenceStruct16 r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def linearRecurrenceDef_140 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (LinearRecurrenceStruct16 r p N k) → ℂ) :
    tensorLiouvilleDef_40 r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma linear_recurrence_eq_lem_214 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : tensorLiouvilleDef_40 r p N) : linearRecurrenceDef_110 A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma linear_recurrence_eq_lem_704 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : tensorLiouvilleDef_40 r p N) : linearRecurrenceDef_140 A k (linearRecurrenceDef_110 A k hk w) = (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [linearRecurrenceDef_110, IsCoreArithmeticLtPred56, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma linear_recurrence_prop_lem_184 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    linearRecurrenceDef_140 (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (coreArithmeticDef_1900 N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (coreArithmeticDef_1900 N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, coreArithmeticDef_1900]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, coreArithmeticDef_1900]

lemma linear_recurrence_eq_zero_lem_8 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    linearRecurrenceDef_110 A k hk (0 : tensorLiouvilleDef_40 r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [linearRecurrenceDef_110]

lemma linear_recurrence_prop_lem_148 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    linearRecurrenceDef_140 (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma linear_recurrence_prop_lem_86 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : tensorLiouvilleDef_40 r p N) : AnalyticAt ℂ (linearRecurrenceDef_110 A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => linearRecurrenceDef_110 A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => linearRecurrenceDef_110 A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => A w.2.2 ⟨k, hk⟩) x
    exact linear_recurrence_eq_lem_702 A _ x
  · show AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => w.1 a) x
    exact (linear_recurrence_eq_lem_622 a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => w.2.1 b) x
    exact (linear_recurrence_eq_lem_622 b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => A w.2.2 i.1) x
    exact linear_recurrence_eq_lem_702 A _ x

lemma linear_recurrence_eq_lem_884 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (LinearRecurrenceStruct16 r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => linearRecurrenceDef_140 (r := r) (p := p) A k v) v0 := by
  simp only [linearRecurrenceDef_140]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => linear_recurrence_eq_lem_622 _ _
  · exact AnalyticAt.pi fun b => linear_recurrence_eq_lem_622 _ _
  · refine (linear_recurrence_eq_lem_264 A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact linear_recurrence_eq_lem_622 _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact linear_recurrence_eq_lem_622 _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma linear_recurrence_exists_lem_124 (hW : AnalyticOrderSumStruct) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : tensorLiouvilleDef_40 r p N → ℂ) (hP : AnalyticAt ℂ P 0) (h_eq_hyp_4996 : CoreArithmeticNs818 A k P)
    (h_step_hyp_45128 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (coreArithmeticDef_1900 N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : tensorLiouvilleDef_40 r p N → ℂ, AnalyticAt ℂ g 0 → CoreArithmeticNs818 A k g →
      ∃ (h : tensorLiouvilleDef_40 r p N → ℂ) (R : Fin μ → tensorLiouvilleDef_40 r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ CoreArithmeticNs818 A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have h_step_hyp_30152 : analyticOrderAt
      (fun u : ℂ => (P ∘ linearRecurrenceDef_140 A k) (fun o : Option (LinearRecurrenceStruct16 r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply h_step_hyp_45128
    filter_upwards [h] with u hu
    simpa [linear_recurrence_prop_lem_184] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp h_step_hyp_30152
  refine ⟨μ, fun g hg hgd => ?_⟩
  have h_step_hyp_35616 : AnalyticAt ℂ (P ∘ linearRecurrenceDef_140 A k) 0 := hP.comp_of_eq (linear_recurrence_eq_lem_884 A k 0) (linear_recurrence_prop_lem_148 A k)
  have h_le_hyp_13370 : AnalyticAt ℂ (g ∘ linearRecurrenceDef_140 A k) 0 := hg.comp_of_eq (linear_recurrence_eq_lem_884 A k 0) (linear_recurrence_prop_lem_148 A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (LinearRecurrenceStruct16 r p N k) (P ∘ linearRecurrenceDef_140 A k) μ h_step_hyp_35616 hμ.symm (g ∘ linearRecurrenceDef_140 A k) h_le_hyp_13370
  have val_fld_5822 : Tendsto (linearRecurrenceDef_110 A k hk) (𝓝 (0 : tensorLiouvilleDef_40 r p N)) (𝓝 0) := by
    have := (linear_recurrence_prop_lem_86 A k hk (0 : tensorLiouvilleDef_40 r p N)).continuousAt.tendsto
    rwa [linear_recurrence_eq_zero_lem_8] at this
  have heq1 := heq.comp_tendsto val_fld_5822
  have hs : AnalyticAt ℂ (fun w : tensorLiouvilleDef_40 r p N => fun y => linearRecurrenceDef_110 A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (linear_recurrence_eq_lem_622 (some y) _).comp (linear_recurrence_prop_lem_86 A k hk 0)
  refine ⟨h ∘ linearRecurrenceDef_110 A k hk, fun i w => R i (fun y => linearRecurrenceDef_110 A k hk w (some y)),
    hh.comp_of_eq (linear_recurrence_prop_lem_86 A k hk 0) (linear_recurrence_eq_zero_lem_8 A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [linear_recurrence_eq_zero_lem_8])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => linearRecurrenceDef_110 A k hk w (some y)) =
      R i (fun y => linearRecurrenceDef_110 A k hk (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (IsCoreArithmeticLtPred56 (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [IsCoreArithmeticLtPred56]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, h_eq_hyp_4996] with w h1 h2 h3
    simp only [Function.comp_apply, linear_recurrence_eq_lem_704, linear_recurrence_eq_lem_214] at h1
    rw [h2, h1, ← h3]
    rfl

def LinearRecurrenceNs54 {r p N s : ℕ} (P : Fin s → tensorLiouvilleDef_40 r p N → ℂ) (g : tensorLiouvilleDef_40 r p N → ℂ) : Prop :=
  ∃ H : Fin s → tensorLiouvilleDef_40 r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma LinearRecurrenceNs54.congr {r p N s : ℕ} {P : Fin s → tensorLiouvilleDef_40 r p N → ℂ} {g g' : tensorLiouvilleDef_40 r p N → ℂ}
    (h : LinearRecurrenceNs54 P g) (e : g =ᶠ[𝓝 0] g') : LinearRecurrenceNs54 P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma LinearRecurrenceNs54.mvpoly_poly_eq_lem_20 {r p N s : ℕ} {P : Fin s → tensorLiouvilleDef_40 r p N → ℂ} : LinearRecurrenceNs54 P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma LinearRecurrenceNs54.add {r p N s : ℕ} {P : Fin s → tensorLiouvilleDef_40 r p N → ℂ} {g1 g2 : tensorLiouvilleDef_40 r p N → ℂ}
    (h1 : LinearRecurrenceNs54 P g1) (h2 : LinearRecurrenceNs54 P g2) : LinearRecurrenceNs54 P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, h_le_hyp_1782, e1⟩ := h1
  obtain ⟨H2, h_step_hyp_49376, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (h_le_hyp_1782 j).fun_add (h_step_hyp_49376 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma LinearRecurrenceNs54.polynomial_rings_eq_lem_82 {r p N s : ℕ} {P : Fin s → tensorLiouvilleDef_40 r p N → ℂ} {a g : tensorLiouvilleDef_40 r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : LinearRecurrenceNs54 P g) : LinearRecurrenceNs54 P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma LinearRecurrenceNs54.gen {r p N s : ℕ} (P : Fin s → tensorLiouvilleDef_40 r p N → ℂ) (ideal_zmod_eventually_lem : Fin s) : LinearRecurrenceNs54 P (P ideal_zmod_eventually_lem) :=
  ⟨fun j _ => if j = ideal_zmod_eventually_lem then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma LinearRecurrenceNs54.core_arithmetic_prop_lem_8 {r p N s : ℕ} {P : Fin s → tensorLiouvilleDef_40 r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → tensorLiouvilleDef_40 r p N → ℂ) (h : ∀ i, LinearRecurrenceNs54 P (g i)) : LinearRecurrenceNs54 P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, LinearRecurrenceNs54 P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (LinearRecurrenceNs54.mvpoly_poly_eq_lem_20 : LinearRecurrenceNs54 P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma sum_eq_lem_228 (hW : AnalyticOrderSumStruct) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → tensorLiouvilleDef_40 r p N → ℂ) (hT : IsComplexAnalyticPropPred2 A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → tensorLiouvilleDef_40 r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : tensorLiouvilleDef_40 r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → tensorLiouvilleDef_40 r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ CoreArithmeticNs818 A k (φ γ)) ∧
        LinearRecurrenceNs54 P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [linear_recurrence_eq_lem_74]
    · exact LinearRecurrenceNs54.mvpoly_poly_eq_lem_20.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro matrix_linear_exists_of_surj_lem
    have h_lt_hyp_872 : k < s := by omega
    have h_le_hyp_13218 : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, mvpoly_poly_submodule_exists_lem_6⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := linear_recurrence_exists_lem_124 hW A k h_le_hyp_13218 (P ⟨k, h_lt_hyp_872⟩) (hT.2 ⟨k, h_lt_hyp_872⟩).1
      (hT.2 ⟨k, h_lt_hyp_872⟩).2.1 (hT.2 ⟨k, h_lt_hyp_872⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((linear_recurrence_eq_lem_702 A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := mvpoly_poly_submodule_exists_lem_6 Φ hΦ
    choose hq R h_ideal_hyp_76 hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : LinearRecurrenceNs54 P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (i : ℕ))) := by
      refine LinearRecurrenceNs54.core_arithmetic_prop_lem_8 _ fun γ => LinearRecurrenceNs54.polynomial_rings_eq_lem_82 (hM γ) ?_
      refine (LinearRecurrenceNs54.polynomial_rings_eq_lem_82 (h_ideal_hyp_76 γ) (LinearRecurrenceNs54.gen P ⟨k, h_lt_hyp_872⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, h_le_hyp_13218⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem linear_recurrence_eq_lem_984 (hW : AnalyticOrderSumStruct) : IsComplexAnalyticExistsPred66 := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, mvpoly_poly_submodule_exists_lem_6⟩ := sum_eq_lem_228 hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := mvpoly_poly_submodule_exists_lem_6 Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma mvpoly_poly_eq_lem_972 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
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

lemma matrix_coeff_eq_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun matrixLinearDef_184 : Fin n × Fin n => F matrixLinearDef_184.1 matrixLinearDef_184.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun matrixLinearDef_184 : Fin n × Fin n => F matrixLinearDef_184.1 matrixLinearDef_184.2 w) i).symm
  have h_eq_hyp_9734 : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun matrixLinearDef_184 : Fin n × Fin n => F matrixLinearDef_184.1 matrixLinearDef_184.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [h_eq_hyp_9734]
  exact mvpoly_poly_eq_lem_972 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun matrixLinearDef_184 w => F matrixLinearDef_184.1 matrixLinearDef_184.2 w) x
    (fun matrixLinearDef_184 => hF matrixLinearDef_184.1 matrixLinearDef_184.2)

open Matrix in
theorem linear_recurrence_eq_lem_426 (h4 : IsComplexAnalyticExistsPred66) : IsSumEventuallyPred14 := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, mvpoly_poly_submodule_exists_lem_6⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := mvpoly_poly_submodule_exists_lem_6 (fun _ => 1) analyticAt_const
  choose φ H hφ hH h_le_hyp_4356 using fun γ => mvpoly_poly_submodule_exists_lem_6 (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨matrix_coeff_eq_lem_6 φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have core_arithmetic_eq_lem_7230 : ∀ᶠ w in 𝓝 (0 : tensorLiouvilleDef_40 r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact core_arithmetic_eq_lem_7230.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr h_le_hyp_4356] with w hw1 h_mem_hyp_3364 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, h_mem_hyp_3364 γ]
      simp [hP]
    have diff_det_eq_of_matrix_lem_6 : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact diff_det_eq_of_matrix_lem_6
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

theorem linear_recurrence_eq_lem_354 (hW : AnalyticOrderSumStruct) : IsSumEventuallyPred14 := linear_recurrence_eq_lem_426 (linear_recurrence_eq_lem_984 hW)

end

end TensorLiouvilleNs66.F.LinearRecurrenceNs42
