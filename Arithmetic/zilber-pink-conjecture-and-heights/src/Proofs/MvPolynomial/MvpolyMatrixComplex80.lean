import Proofs.MvPolynomial.MvpolyMatrixLinearMap14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.AuxNs1064
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.N.MatrixDetNs5 aux_sym_6671.N.MatrixTraceNs9 Metric MvPolynomial
open aux_sym_9078.AuxNs20 (aux_sym_8398 AuxNs297 AuxNs2290 aux_sym_378 Germ mvpolyComplexAnalyticDef_3)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260 aux_sym_231)
variable {D : AuxStruct54}

def AuxNs451 (V : Set (aux_sym_3583 D.n ℝ)) (p : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℤ) : Prop := ∃ (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
  D.AuxNs4853 y ∧ aux_sym_9078.aux_sym_8435 (aux_sym_9078.aux_sym_6188 w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ aux_sym_9078.mvpolyComplexDistDef_12 1 (aux_sym_9078.aux_sym_6188 w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)
def aux_sym_10496 (V : Set (aux_sym_3583 D.n ℝ)) (T : ℝ) (p : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℤ) : Prop :=
  p ∈ V ∧ D.AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def aux_sym_8373 (a : D.AuxNs3719) (B : ℝ) (s : Set (aux_sym_3583 D.n ℝ)) : Set (aux_sym_3583 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def aux_sym_283 (g : aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ := Classical.epsilon fun y => complexDef_122 D g x y
theorem aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem le_of_complex_norm_lem_16 (a : D.AuxNs3719) {k M : ℕ} {v : aux_sym_5046 D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.aux_sym_905 y = D.aux_sym_905 y * v.map (Int.cast : ℤ → ℂ) → ‖aux_sym_378 (aux_sym_7019 a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(aux_sym_7019 a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [aux_eq_lem_5369, aux_eq_lem_15803, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [aux_sym_378, Pi.single_apply] using this

variable (aux_sym_1524 : auxDef_11238) {x₀ y₁ : aux_sym_3583 D.n ℝ} (h₀ : x₀ ∈ D.X)
include aux_sym_1524 h₀
theorem aux_sym_10726 {g : aux_sym_5046 D.n ℂ} (u : AuxNs120 D g) (t : complexDef_122 D g x₀ y₁) : aux_sym_283 g x₀ = y₁ :=
  (((aux_sym_1524 D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => complexDef_122 D g x₀ y) ⟨_, t⟩)
theorem aux_decl_411 {v : aux_sym_5046 D.n ℤ} (h : D.AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.aux_sym_905 x₀ = D.aux_sym_905 x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((aux_sym_1524 D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [aux_eq_lem_5369]
  exact this

theorem aux_sym_8474 (aux_sym_1032 : auxDef_13518) {g : ℂ → aux_sym_5046 D.n ℂ} (aux_sym_5420 : aux_sym_5904 (subalgebraComplexAnalyticDef_2 0) g) (aux_sym_4870 : ∀ s, AuxNs120 D (g s)) (t : complexDef_122 D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (aux_sym_283 (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, complexDef_122 D (g s) x₀ (aux_sym_283 (g s) x₀) := by
  obtain ⟨Φ, aux_sym_1240, -, aux_sym_3847⟩ := aux_sym_1032 D _ aux_sym_3129 y₁ t.1
  have i := aux_sym_231 (aux_sym_4870 0)
  have h_step_44612 : AnalyticAt ℂ (F := aux_sym_6047 D.n) (fun s => g s * aux_sym_260 (g 0)) 0 := (aux_sym_5420.mul (aux_sym_5904.const _)).aux_sym_5420
  have T : Tendsto (fun s => g s * aux_sym_260 (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact h_step_44612.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, complexDef_122 D (g s) x₀ (aux_sym_283 (g s) x₀) ∧ Φ (g s * aux_sym_260 (g 0)) = D.co D.y₀ (aux_sym_283 (g s) x₀) :=
    (T.eventually (aux_sym_3847 _ univ_mem)).mono fun s e => by
      have u := aux_sym_2164 (aux_sym_4870 s) (aux_lem_273 (aux_sym_4870 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((aux_sym_1524 D).2.2 x₀ h₀).2.2.2 _ _ (aux_sym_4870 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [aux_sym_10726 aux_sym_1524 h₀ (aux_sym_4870 s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(aux_sym_1240.comp_of_eq h_step_44612 i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.AuxNs3719} {k M : ℕ} {ξ : Fin k → aux_sym_3583 D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (aux_sym_3583 D.n ℝ)}
include hξ
theorem aux_sym_76 {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : complexDef_122 D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : aux_sym_3583 D.n ℝ) :
    D.aux_sym_1065 (a.aux_sym_4347 z) y₁ y ↔ complexDef_122 D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [aux_eq_lem_12250 a ξ aux_sym_1524]
  exact (((aux_sym_1524 D).2.2 x₀ h₀).2.2.2 _ _ (aux_lem_22736 a aux_sym_1524 h₀ hξ p) t).2.1 _ _ (of_complex_lem_183 a aux_sym_1524 z)

theorem aux_sym_81 (aux_sym_1032 : auxDef_13518) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : aux_sym_5046 D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : complexDef_122 D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (complexDef_122 D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, complexDef_122 D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.AuxNs5301 (aux_decl_68 d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : AuxNs451 V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, aux_sym_10106, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_8474 aux_sym_1524 h₀ aux_sym_1032 (g := fun s => G a ξ (P M r (ζ s)))
    (of_subalgebra_complex_lem_10 a ξ (of_subalgebra_complex_lem_9 M r (complex_analytic_iff_lem_4.2 h2)).1 (of_subalgebra_complex_lem_9 M r (complex_analytic_iff_lem_4.2 h2)).2) (fun s => aux_lem_22736 a aux_sym_1524 h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := aux_lem_27236 (aux_sym_8407.eventually_analyticAt.and (h1.eventually_analyticAt.and (aux_sym_6691.and
    ((h2.continuousAt.eventually hQ).and (aux_sym_10106.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : aux_sym_283 (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact aux_sym_10726 aux_sym_1524 h₀ (aux_lem_22736 a aux_sym_1524 h₀ hξ _) t
  refine ⟨fun t => aux_sym_283 (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => aux_decl_68 (d (ρ * t)), ⟨aux_sym_5811 fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    aux_sym_5811 (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : aux_sym_283 (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change aux_decl_68 (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem aux_decl_255 {v : aux_sym_5046 D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : aux_sym_378 (aux_sym_7019 a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.aux_sym_4347 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [eq_of_complex_lem_381, map_smul, aux_eq_lem_15803, map_smul, ← aux_eq_lem_15803]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (complex_lem_342 a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.aux_sym_4347 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [aux_eq_lem_14879 M r ζ fun i => (eq_of_complex_lem_603 a v s i).symm.trans (congrFun h _), aux_eq_lem_12250 a ξ aux_sym_1524, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (of_complex_lem_183 a aux_sym_1524 _).1, mul_assoc]

variable (aux_sym_1032 : auxDef_13518) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (hV : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V) {η : ℝ}
  (aux_sym_5940 : 0 < η) {Θ : (Fin a.m → ℂ) × aux_sym_3583 D.n ℂ → κ → ℂ}
  (aux_sym_5420 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (aux_sym_9945 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y →
    aux_sym_9078.aux_sym_5591 (Θ (fun j => aux_sym_9078.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include aux_sym_1032 aux_sym_5940 in
theorem aux_sym_18 {W : Set (aux_sym_3583 D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → aux_sym_3583 D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, complexDef_122 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, aux_sym_1240, -, aux_sym_3847⟩ := aux_sym_1032 D _ aux_sym_3129 x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have h_step_14709 : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (aux_sym_1240.comp_of_eq (aux_lem_6033 a ξ 0) (aux_sym_478 a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, complexDef_122 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((tendsto_nhds_lem_18 a ξ).comp i.continuousAt).eventually (aux_sym_3847 W hW)).mono fun u e => e (aux_lem_22736 a aux_sym_1524 h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from aux_sym_478 a ξ] at t
  rw [(((aux_sym_1524 D).2.2 x₀ h₀).2.2.2 _ _ aux_lem_2885 (aux_lem_778 h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (h_step_14709.eventually_analyticAt.and
    ((h_step_14709.continuousAt.eventually_mem (ball_mem_nhds _ aux_sym_5940)).and ev))⟩

include aux_sym_1032 hM hV aux_sym_5940 aux_sym_5420 aux_sym_9945
theorem aux_sym_7565 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (aux_sym_8398 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → complexDef_122 D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (aux_sym_8398 ζ) = 0) := by
  obtain ⟨ψ, r₁, aux_sym_6612, hψ⟩ := aux_sym_18 aux_sym_1524 h₀ hξ aux_sym_1032 aux_sym_5940 (a := a) aux_sym_9945
  obtain ⟨n, Q, hQ⟩ := aux_sym_2835 hV
  clear aux_sym_9945 hV aux_sym_1032
  refine ⟨min r₁ η, lt_min aux_sym_6612 aux_sym_5940, fun r aux_sym_6612 r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => aux_sym_6360 (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨aux_sym_1323, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, aux_sym_8398, sub_add_cancel]⟩
      rw [aux_sym_8398, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at aux_sym_1323 hu
    have l := fun i => complex_analytic_eq_of_norm_lem_2 (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := complex_analytic_iff_lem_4.2 analyticAt_id
    have e' : (fun i => aux_sym_6360 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => aux_sym_6360 (q (Fin.natAdd a.m i))) q :=
      complex_analytic_iff_lem_4.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      complex_analytic_iff_lem_4.1 fun j => analyticAt_const.mul (c _)
    refine aux_sym_9078.AuxNs20.aux_sym_3368 _ q (complex_analytic_iff_lem_4.2 ((aux_sym_5420 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (aux_sym_8407.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans aux_sym_1323)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at aux_sym_6691
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((aux_sym_76 aux_sym_1524 h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * aux_sym_8398 ζ (Fin.castAdd k j)) =
        fun j => aux_sym_9078.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [aux_sym_9078.ex, aux_sym_8398, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (aux_sym_67 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => aux_sym_6360 (aux_sym_8398 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, aux_sym_8398, sub_add_cancel] using (complex_analytic_eq_of_norm_lem_2 (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem aux_decl_367 (h0 : mvpolyComplexAnalyticDef_3) (sl : complexDef_172) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, AuxNs5826 ε (aux_sym_10496 V) (AuxNs451 V) (aux_sym_8373 a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, complexDef_122 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, complexDef_122 D (G a ξ p) x₀ x → complexDef_122 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, aux_sym_6612, hr⟩ := aux_sym_7565 aux_sym_1524 h₀ hξ aux_sym_1032 hM hV aux_sym_5940 aux_sym_5420 aux_sym_9945
  obtain ⟨r, aux_sym_6612, r1⟩ := exists_between (lt_min aux_sym_6612 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, aux_sym_5369, aux_sym_4354⟩ := hr r aux_sym_6612 r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := complex_norm_le_lem_166 a (k := k) M hM B
  clear hr aux_sym_9945 aux_sym_5420 hV sl
  have aux_sym_4870 := aux_lem_22736 a aux_sym_1524 h₀ hξ
  simp only [fun p => (inv_eq_right_inv (aux_sym_231 (aux_sym_4870 p))).symm] at hR
  have aux_sym_4428 : ∀ {ζ y} d, complexDef_122 D (G a ξ (P M r ζ)) x₀ y → (AuxNs297 R d ζ ↔ D.AuxNs5301 (aux_decl_68 d) y) := fun d t =>
    (hR d _).trans ((((aux_sym_1524 D).2.2 x₀ h₀).2.2.2 _ _ (aux_sym_4870 _) t).2.2 _).symm
  have hE : ∀ ζ, AuxNs2290 F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (aux_sym_8398 ζ) = 0 := fun ζ => by simp [AuxNs2290]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, complexDef_122 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ complexDef_122 D (G a ξ (P M r ζ)) x₀ (aux_sym_283 (G a ξ (P M r ζ)) x₀) ∧
      ‖aux_sym_283 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e aux_sym_6612 r1.2.2.le ht).1 j).1, (aux_sym_3679 hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e aux_sym_6612 r1.2.2.le ht).1) (fun q hq => aux_sym_5369 q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 aux_sym_6612), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => aux_sym_283 (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := aux_surjective_lem_36 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (aux_sym_76 aux_sym_1524 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := aux_sym_10726 aux_sym_1524 h₀ (aux_sym_4870 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have aux_sym_8706 : ∀ (v : aux_sym_5046 D.n ℤ) ζ, AuxNs297 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.AuxNs5301 ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have aux_sym_5119 : ∀ {ζ y} (v : aux_sym_5046 D.n ℤ), complexDef_122 D (G a ξ (P M r ζ)) x₀ y →
      (AuxNs297 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) y) := fun v => aux_sym_4428 _
  have key : ∀ v : aux_sym_5046 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(aux_sym_7019 a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, aux_sym_378 (aux_sym_7019 a v) s = 0 → AuxNs297 R (fun e => (v e.1 e.2 : ℂ)) ζ → AuxNs297 R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', AuxNs297 R (fun e => (v e.1 e.2 : ℂ)) p → ‖aux_sym_378 (aux_sym_7019 a v) p‖ ≤ c * T := fun v b => by
    refine ⟨le_of_complex_norm_lem_16 a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [aux_sym_8706, aux_decl_255 aux_sym_1524 h₀ hξ hs ζ, ← aux_sym_8706]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e aux_sym_6612 r1.2.2.le ht).2.1 (box hM e aux_sym_6612 r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (aux_decl_411 aux_sym_1524 w.1 ((aux_sym_5119 v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (aux_sym_283 (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((aux_sym_4354 _ _ (box hM e aux_sym_6612 r1.2.2.le ht).2.2.2 (aux_sym_3679 hM e).2 w).1 (hS2 p hp).1),
        (aux_sym_5119 (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (continuous_lem_70 M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', aux_sym_81 aux_sym_1524 h₀ hξ aux_sym_1032
    (Q := fun d ζ => AuxNs2290 F (fun i j => if i = j then 1 else 0) ζ ∧ AuxNs297 R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => aux_injective_lem_392 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((aux_sym_76 aux_sym_1524 h₀ hξ w' _ x).1 ((aux_sym_76 aux_sym_1524 h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(aux_sym_4354 _ _ (box hM e' aux_sym_6612 r1.2.2.le ht).2.2.2 (aux_sym_3679 hM e').2 w').2 ((hE ζ).1 q.1), (aux_sym_4428 _ w').1 q.2⟩⟩) hG⟩

omit aux_sym_1524 h₀ aux_sym_1032 hM hV aux_sym_5940 aux_sym_5420 aux_sym_9945
theorem aux_decl_297 : aux_decl_763 := fun h0 _ aux_sym_1524 aux_sym_1032 sl aux_sym_2926 aux_sym_9945 D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := aux_sym_2926 D a
  obtain ⟨C, hC⟩ := a.aux_sym_1588.1.induction_on (p := fun s => AuxNs5826 ε (aux_sym_10496 V) (AuxNs451 V) (aux_sym_8373 a B s))
    (AuxNs5826.aux_sym_256 fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.aux_lem_9 h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.aux_lem_9 k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, aux_sym_5940, Θ, aux_sym_5420, m⟩ := aux_sym_9945 D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := aux_decl_367 aux_sym_1524 (a.aux_sym_1588.2 hx) aux_sym_1032 hM hV aux_sym_5940 aux_sym_5420 m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.aux_sym_1588.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end aux_sym_6671.N.AuxNs1064
