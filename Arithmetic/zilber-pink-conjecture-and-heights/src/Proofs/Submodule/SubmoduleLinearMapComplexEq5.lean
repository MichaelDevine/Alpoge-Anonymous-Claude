import Proofs.MvPolynomial.MvpolyRingHomSubringEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.aux_sym_8064
open Filter Topology Metric Nat
section
variable {α κ ι L : Type} [Fintype κ] [AddCommGroup L] [Module ℂ L]
theorem aux_decl_290 {ν : List α → ℂ} {l l' : List α} (e : l.Perm l')
    (h : ∀ u a b w, u.length + w.length + 2 = l.length → ν (u ++ a :: b :: w) = ν (u ++ b :: a :: w)) : ν l = ν l' := by
  induction e generalizing ν with
  | nil => rfl
  | cons x _ ih => exact ih (ν := fun l => ν (x :: l)) fun u a b w c => h (x :: u) a b w (by simp only [List.length_cons]; omega)
  | swap a b l => exact h [] _ _ _ (by simp)
  | trans e _ i j => exact (i h).trans (j (e.length_eq ▸ h))
def aux_sym_8248 (m : κ → ι → ℂ) : List ι → (List κ → ℂ) → ℂ
  | [], a => a []
  | i :: w, a => ∑ l, m l i * aux_sym_8248 m w fun u => a (l :: u)
theorem aux_le_lem_3308 {m : κ → ι → ℂ} {M R : ℝ} (hm : ∀ i, ∑ l, ‖m l i‖ ≤ M) (M0 : 0 ≤ M) (aux_sym_7579 : 0 ≤ R) (w : List ι) {a : List κ → ℂ}
    (h : ∀ u, u.length = w.length → ‖a u‖ ≤ R) : ‖aux_sym_8248 m w a‖ ≤ M ^ w.length * R := by
  induction w generalizing a with
  | nil => simpa [aux_sym_8248] using h [] rfl
  | cons i w ih =>
    refine (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le le_rfl (ih fun u e => h (l :: u) (congrArg succ e))).trans ?_
    rw [← Finset.sum_mul, List.length_cons, _root_.pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm i) (by positivity)
theorem tendsto_nhds_of_complex_lem {𝓕 : Filter α} {m : α → κ → ι → ℂ} {m₀} (hm : ∀ l i, Tendsto (m · l i) 𝓕 (𝓝 (m₀ l i))) (w : List ι)
    {a : α → List κ → ℂ} {a₀} (h : ∀ u, Tendsto (a · u) 𝓕 (𝓝 (a₀ u))) :
    Tendsto (fun s => aux_sym_8248 (m s) w (a s)) 𝓕 (𝓝 (aux_sym_8248 m₀ w a₀)) := by
  induction w generalizing a a₀ with
  | nil => exact h []
  | cons i w ih => exact tendsto_finset_sum _ fun l _ => (hm l i).mul (ih fun u => h (l :: u))
def aux_sym_9034 (ν : List L → ℂ) : Prop := ∀ u w, IsLinearMap ℂ fun x => ν (u ++ x :: w)
theorem aux_eq_lem_5002 {m : κ → ι → ℂ} {a : κ → L} {β : ι → L} (e : ∀ i, β i = ∑ l, m l i • a l) (w : List ι) {ν : List L → ℂ}
    (h : aux_sym_9034 ν) : ν (w.map β) = aux_sym_8248 m w fun u => ν (u.map a) := by
  induction w generalizing ν with
  | nil => rfl
  | cons i w ih =>
    refine (congrArg ((h [] (w.map β)).mk' _) (e i)).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (ih (ν := fun u => ν (a l :: u)) fun u => h (a l :: u))
structure aux_sym_6047 (aux_sym_1028 : L → L → L) (I : Set L) (e : L) (k : ℂ) (ν : List L → ℂ) : Prop where
  lin : aux_sym_9034 ν
  aux_sym_2220 : ∀ u a b w, ν (u ++ a :: b :: w) - ν (u ++ b :: a :: w) = -ν (u ++ aux_sym_1028 a b :: w)
  iso : ∀ x ∈ I, ∀ w, ν (x :: w) = 0
  aux_sym_538 : ∀ w, ν (w ++ [e]) = k * ν w
variable {aux_sym_1028 : L → L → L} {I : Set L} {e : L} {k : ℂ} {ν ν' : List L → ℂ} {β : ι → L}
theorem aux_sym_6047.ext (h : aux_sym_6047 aux_sym_1028 I e k ν) (h' : aux_sym_6047 aux_sym_1028 I e k ν') (sp : ∀ x, x ∈ Submodule.span ℂ (insert e (I ∪ Set.range β)))
    (z : ∀ w : List ι, ν (w.map β) = ν' (w.map β)) (w : List L) : ν w = ν' w := by
  induction n : w.length generalizing w with
  | zero => exact List.length_eq_zero_iff.1 n ▸ z []
  | succ m ih =>
    have pm : ∀ {l l' : List L}, l.Perm l' → l.length = m + 1 → ν l' = ν' l' → ν l = ν' l := fun e c d => sub_eq_zero.1
      ((aux_decl_290 (ν := fun l => ν l - ν' l) e fun u a b w c' => by
        linear_combination h.aux_sym_2220 u a b w - h'.aux_sym_2220 u a b w - ih (u ++ aux_sym_1028 a b :: w) (by simp; omega)).trans (sub_eq_zero.2 d))
    suffices ∀ w (u : List ι), u.length + w.length = m + 1 → ν (u.map β ++ w) = ν' (u.map β ++ w) from
      this w [] ((zero_add _).trans n)
    intro w
    induction w with
    | nil => exact fun u _ => by simpa using z u
    | cons x w j =>
      intro u c
      rw [List.length_cons] at c
      refine LinearMap.eqOn_span (f := (h.lin _ w).mk' _) (g := (h'.lin _ w).mk' _) ?_ (sp x)
      rintro x (rfl | m | ⟨i, rfl⟩)
      · exact pm (List.perm_middle.trans (List.perm_append_singleton _ _).symm) (by simpa) (by
          rw [h.aux_sym_538, h'.aux_sym_538, ih _ (by simp; omega)])
      · exact pm List.perm_middle (by simpa) ((h.iso x m _).trans (h'.iso x m _).symm)
      · simpa using j (u ++ [i]) (by simp; omega)
theorem aux_sym_6047.sym (h : aux_sym_6047 aux_sym_1028 I e k ν) (z : ∀ i j, aux_sym_1028 (β i) (β j) = 0) {l l' : List ι} (p : l.Perm l') :
    ν (l.map β) = ν (l'.map β) := aux_decl_290 (ν := fun l => ν (l.map β)) p fun u a b w _ => by
  simp only [List.map_append, List.map_cons]
  rw [← sub_eq_zero, h.aux_sym_2220, z, (h.lin _ _).map_zero, neg_zero]
end

section
variable {E E' ι ι' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {V : ι → E → E} {p : E} {F G : E → ℂ} (v : ∀ x, AnalyticAt ℂ (V x) p)
include v
theorem nhds_of_complex_analytic_lem (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) (w : List ι) : aux_sym_7230 V w (F + G) =ᶠ[𝓝 p] aux_sym_7230 V w F + aux_sym_7230 V w G := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact (nhds_lem ih).trans (aux_lem_16951 (complex_analytic_of_list_lem_2 v a w) (complex_analytic_of_list_lem_2 v b w))
omit v in
theorem of_complex_lem_500 (c : ℂ) (w : List ι) : aux_sym_7230 V w (c • F) = c • aux_sym_7230 V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (congrArg (aux_sym_3308 V x) ih).trans (funext fun q => by rw [aux_sym_3308, fderiv_const_smul_field]; rfl)
theorem pull {W : ι' → E' → E'} {β : ι' → ι} {Φ : E' → E} {q : E'} (e : Φ q = p) (A : E' →L[ℂ] E) (d : ∀ q, HasFDerivAt Φ A q)
    (h : ∀ i q, A (W i q) = V (β i) (Φ q)) (a : AnalyticAt ℂ F p) (w : List ι') :
    aux_sym_7230 W w (F ∘ Φ) =ᶠ[𝓝 q] aux_sym_7230 V (w.map β) F ∘ Φ := by
  subst e
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine (nhds_lem ih).trans (((d q).continuousAt.eventually (complex_analytic_of_list_lem_2 v a (w.map β)).eventually_analyticAt).mono fun x b => ?_)
    rw [aux_sym_3308, (b.differentiableAt.hasFDerivAt.comp x (d x)).fderiv, ContinuousLinearMap.comp_apply, h]; rfl
end

variable {N n : ℕ} {c : List (Fin N) → ℂ} {C : ℝ}
def aux_sym_176 (I : Fin n → Fin N) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin N → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap fun i => .proj (I i)
def aux_sym_5695 (c : List (Fin N) → ℂ) : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ := fun n => ∑ I, (c (List.ofFn I) / n !) • aux_sym_176 I
abbrev aux_decl_138 : Fin N → (Fin N → ℂ) → Fin N → ℂ := fun i _ => Pi.single i 1
def aux_sym_5701 (C : ℝ) (c : List (Fin N) → ℂ) : Prop := ∀ w, ‖c w‖ ≤ C ^ (w.length + 1) * w.length !
theorem norm_le_lem_164 (h : aux_sym_5701 C c) (n : ℕ) : ‖aux_sym_5695 c n‖ ≤ N ^ n * C ^ (n + 1) := by
  refine (norm_sum_le_of_le _ (n := fun _ => C ^ (n + 1)) fun I _ => (norm_smul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_)).trans
      ?_)).trans_eq (by simp)
  · rw [one_mul]
    exact (norm_prod _ fun i => m i (I i)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (m i) (I i))
  · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa only [List.length_ofFn] using h (List.ofFn I)
theorem list_eq_lem_2 (J : Fin n → Fin N) : (aux_sym_5695 c n fun i => Pi.single (J i) 1) = c (List.ofFn J) / n ! := by
  rw [aux_sym_5695, ContinuousMultilinearMap.sum_apply, Finset.sum_eq_single J (fun I _ e => ?_) (by simp)]
  · simp [aux_sym_176]
  · obtain ⟨i, e⟩ := Function.ne_iff.1 e
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne e _))
theorem complex_list_eq_of_analytic_lem {ψ : (Fin N → ℂ) → ℂ} (J : Fin n → Fin N) {q} (a : AnalyticAt ℂ ψ q) :
    aux_sym_7230 aux_decl_138 (List.ofFn J) ψ q = iteratedFDeriv ℂ n ψ q fun i => Pi.single (J i) 1 := by
  induction n generalizing q with
  | zero => simp [aux_sym_7230]
  | succ n ih =>
    rw [List.ofFn_succ, iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
      (AnalyticOnNhd.iteratedFDeriv (s := {q}) (fun _ e => e ▸ a) n q rfl).differentiableAt]
    exact (nhds_lem (a.eventually_analyticAt.mono fun x b => ih (fun i => J i.succ) b)).eq_of_nhds
theorem complex_tendsto_eq_lem (C0 : 0 ≤ C) (v : Fin N → ℂ) : ∃ r > 0, ∃ S : (List (Fin N) → ℂ) → (Fin N → ℂ) → ℂ, (∀ c, aux_sym_5701 C c →
    AnalyticOnNhd ℂ (S c) (ball v r) ∧ ((∀ l l', l.Perm l' → c l = c l') → ∀ w, aux_sym_7230 aux_decl_138 w (S c) v = c w)) ∧
    ∀ (α : Type) (𝓕 : Filter α) (c : α → List (Fin N) → ℂ) c₀, (∀ᶠ s in 𝓕, aux_sym_5701 C (c s)) → aux_sym_5701 C c₀ →
      (∀ w, Tendsto (c · w) 𝓕 (𝓝 (c₀ w))) → TendstoUniformlyOn (fun s => S (c s)) (S c₀) 𝓕 (ball v r) := by
  obtain ⟨r, aux_sym_6612, hr⟩ : ∃ r : NNReal, 0 < (r : ℝ) ∧ N * C * r ≤ 1 / 2 := ⟨⟨1 / (2 * (N * C + 1)), by positivity⟩,
    show (0 : ℝ) < 1 / _ by positivity, show _ * (1 / _) ≤ _ by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith⟩
  have b : ∀ c : List (Fin N) → ℂ, aux_sym_5701 C c → ∀ n, ‖aux_sym_5695 c n‖ * r ^ n ≤ C * (1 / 2) ^ n := fun c h n =>
    (mul_le_mul_of_nonneg_right (norm_le_lem_164 h n) (by positivity)).trans ((by ring : _ = C * (N * C * r) ^ n).trans_le (by gcongr))
  have s : ∀ c : List (Fin N) → ℂ, aux_sym_5701 C c → HasFPowerSeriesOnBall (fun z => (aux_sym_5695 c).sum (z - v)) (aux_sym_5695 c) v r := fun c h => by
    have := (aux_sym_5695 c).le_radius_of_bound C fun n => (b c h n).trans (mul_le_of_le_one_right C0 (pow_le_one₀ (by norm_num) (by norm_num)))
    have p : (0 : ENNReal) < r := ENNReal.coe_pos.2 aux_sym_6612
    simpa only [zero_add] using (((aux_sym_5695 c).hasFPowerSeriesOnBall (p.trans_le this)).mono p this).comp_sub v
  refine ⟨r, aux_sym_6612, _, fun c h => ⟨by simpa only [Metric.eball_coe] using (s c h).analyticOnNhd, fun y w => ?_⟩,
    fun α 𝓕 c c₀ h h₀ l => Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_⟩
  · rw [← List.ofFn_get w, complex_list_eq_of_analytic_lem _ (s c h).analyticAt, (s c h).iteratedFDeriv_eq_sum_of_completeSpace,
      Finset.sum_congr rfl fun (σ : Equiv.Perm _) _ => (list_eq_lem_2 fun i => w.get (σ i)).trans
        (congrArg (· / _) (y _ _ (σ.ofFn_comp_perm w.get))),
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (cast_ne_zero.2 (factorial_ne_zero _))]
  have g := summable_geometric_two.mul_left (C + C)
  have d := h.mono fun a h n => show ‖‖aux_sym_5695 c₀ n - aux_sym_5695 (c a) n‖ * r ^ n‖ ≤ (C + C) * (1 / 2) ^ n by
    rw [Real.norm_of_nonneg (by positivity), add_mul]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
      ((add_mul _ _ _).trans_le (add_le_add (b _ h₀ n) (b _ h n)))
  have t := tendsto_tsum_of_dominated_convergence g (fun n => ((show Tendsto (fun a => aux_sym_5695 (c a) n) 𝓕 (𝓝 (aux_sym_5695 c₀ n)) from
    tendsto_finset_sum _ fun I _ => ((l (List.ofFn I)).div_const _).smul_const (aux_sym_176 I)).const_sub
      (aux_sym_5695 c₀ n)).norm.mul_const ((r : ℝ) ^ n)) d
  simp only [sub_self, norm_zero, zero_mul, tsum_zero] at t
  filter_upwards [h, d, t.eventually_lt_const ε0] with a h d t z m
  have m' : z ∈ Metric.eball v r := by rwa [Metric.eball_coe]
  refine (dist_eq_norm _ _).trans_lt (((((s _ h₀).hasSum_sub m').sub ((s _ h).hasSum_sub m')).norm_le_of_bounded
    (g.of_norm_bounded d).hasSum fun n => ((aux_sym_5695 c₀ n - aux_sym_5695 (c a) n).le_opNorm _).trans ?_).trans_lt t)
  rw [Fin.prod_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 m).le n) (norm_nonneg _)

end aux_sym_6671.aux_sym_2962.aux_sym_8064
