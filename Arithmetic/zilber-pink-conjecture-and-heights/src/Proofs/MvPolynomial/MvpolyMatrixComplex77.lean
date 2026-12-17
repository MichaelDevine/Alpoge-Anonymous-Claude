import Proofs.MvPolynomial.MvpolyMatrixDetLe40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_360
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.Z.AuxNs34
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
variable {s : ℕ} {w : aux_sym_8737 s} {D : AuxStruct54} {c : AuxStruct68 D} {C : D.AuxNs171} {k : ℕ}

variable (D) in
def aux_sym_3493 (Ψ : aux_sym_3583 D.n ℝ → ℝ) (e : ℕ) (u : D.aux_sym_5807 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.aux_sym_5807 3, Ψ (aux_sym_47 γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.aux_sym_5807 3, ∀ γ : D.aux_sym_5807 3, Ψ (aux_sym_47 γ.1 y) ≤ u (γ * δ)
lemma aux_sym_4182 (cn : auxDef_10560) (mult : auxDef_11439) (aux_sym_5457 : auxDef_1268) (aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, aux_sym_3493 D (fun y => C₀ * aux_sym_3475 (C.θ 3) (C.𝒯 3) k n y * aux_decl_156 D y ^ e) e u := by
  obtain ⟨e, u, aux_sym_6786, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := aux_sym_5457 D _ _ _ k (aux_sym_5404 C) aux_sym_4243 (e + n)
  have aux_sym_6713 : ∀ y, 0 ≤ aux_decl_156 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((aux_sym_6713 _).trans (hu _ aux_sym_10665.P.aux_sym_4150 γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (aux_le_lem_7549 n)) (aux_sym_6713 y), aux_sym_6786.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have aux_sym_9003 := aux_sym_10665.P.aux_sym_95 (aux_sym_47 δ y)
  have aux_sym_6212 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k := le_add_of_nonneg_right (by unfold aux_sym_10665.aux_decl_156; positivity)
  have aux_sym_8407 : aux_sym_3475 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖aux_sym_47 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [aux_sym_3475, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ aux_sym_9003 (e.le_add_right n)) (pow_le_pow_right₀ aux_sym_6212 (n.le_add_left e))
      (by positivity) (by positivity)) aux_sym_9554.aux_le_lem_10455
  have aux_sym_6691 := (le_mul_of_one_le_right (aux_le_lem_7549 n) (one_le_pow₀ aux_sym_9003)).trans aux_sym_8407
  simp only [fun γ : D.aux_sym_5807 3 => aux_eq_lem_9506 cn (aux_sym_5404 C) aux_sym_4243 γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_6691 C0) (hu y m γ) (aux_sym_6713 _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.aux_sym_5807 3)⁻¹, fun γ => ?_⟩
  have := hu _ (aux_sym_3705 d m) (γ * (⟨δ, d⟩ : D.aux_sym_5807 3)⁻¹)
  rw [← aux_sym_10665.P.aux_sym_10662, show (γ * (⟨δ, d⟩ : D.aux_sym_5807 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (aux_le_lem_7549 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_8407 C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : aux_sym_8737 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ} {Ψ : aux_sym_3583 D.n ℝ → ℝ}
  {u : D.aux_sym_5807 3 → ℝ} {p : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {z : aux_sym_8737 s → aux_sym_8737 c.N} (K : aux_sym_10787 (C.θ 3) i c₁ (D.aux_sym_179 U p) F q m e' Ψ) (J : aux_sym_3493 D Ψ e u)
  (L : AuxNs5727 M 𝒜) (aux_sym_2105 : 𝒜 0 = 1) (aux_sym_5928 : ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L aux_sym_2105 aux_sym_5928 p1
lemma aux_decl_969 (h : aux_sym_4509 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : aux_sym_10258 c z 𝒜 c₀ β w) :
    ∃ v : D.aux_sym_5807 M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.aux_sym_5807 M, ‖aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, aux_sym_6384⟩ := eventually_nhds_le_of_complex_lem_5 h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have aux_sym_6786 : Summable fun γ : D.aux_sym_5807 M => u ⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.aux_sym_5807 M => (⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩ : D.aux_sym_5807 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have aux_sym_2926 : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.aux_sym_5420.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (aux_sym_6786.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [aux_sym_6384, l.eventually_nhds, h.2, aux_sym_2926] with w' aux_sym_6384 l y r γ
  have := aux_sym_386 K J.1 L aux_sym_2105 aux_sym_5928 l (A := aux_sym_8325 s) analyticAt_const x1 (fun j _ => aux_sym_6384 j) c₁ γ.2
  have o := aeval_eq_zero_of_mvpoly_lem_35 y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show aux_sym_36 C M 𝒜 c₀ p _ = _ from congrFun (aux_eq_lem_5447 aux_sym_2105 c₁ p) c₁, aux_sym_138, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (aux_sym_8325 s w') = 1 from Matrix.ext fun a b => by simp [aux_sym_8325, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (aux_mem_lem_2605 l.self_of_nhds.2.1)).1 ⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma aux_sym_3187 (aux_sym_7063 : AuxNs3713) (aux_sym_5807 : AuxNs4880) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, aux_sym_10325 c (C.θ 3) c₁ p I z →
      ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ z) (aux_sym_138 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    mvpolyDetComplexDef_2 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (aux_decl_259 L C).model.aux_sym_4076 p hp
  obtain ⟨Ξ, h_step_53136⟩ : ∃ Ξ : (aux_sym_8737 s → _) → aux_sym_8737 s → ℂ, ∀ β w z, aux_sym_10258 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ z) w :=
    ⟨fun β w => ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ (Classical.epsilon fun z => aux_sym_10258 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.aux_lem_361 L aux_sym_7063 (Classical.epsilon_spec (p := fun z => aux_sym_10258 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        sum_eq_of_eventually_nhds_lem f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (aux_sym_5807 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L aux_sym_7063 aux_sym_5807 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_step_53136 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_step_53136 β w z l).symm, ?_, fun A x aux_sym_5130 x1 aux_sym_6384 j => ?_⟩
    · obtain ⟨v, aux_sym_8367, aux_sym_6589⟩ := aux_decl_969 K J L aux_sym_2105 aux_sym_5928 p1 h l
      obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 (aux_sym_6589.and l)
      exact (complex_analytic_of_deriv_lem_5 aux_sym_6612 aux_sym_8367 (fun γ => complex_deriv_of_analytic_lem_6 f2 fun w' k => ⟨complex_analytic_lem_15 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (aux_eq_lem_9066 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_step_53136 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (aux_mem_lem_2605 l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.aux_sym_5807 M => (⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩ : D.aux_sym_5807 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_step_53136 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (aux_sym_386 K J.1 L aux_sym_2105 aux_sym_5928 l aux_sym_5130 x1 aux_sym_6384 j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := aux_lem_15551 (c := c) aux_sym_7063 aux_sym_5807 L aux_sym_2105 hp p0 h e
  rw [h_step_53136 β _ z l, e1]
  exact nz z b

omit K J L aux_sym_2105 aux_sym_5928 p1
theorem aux_lem_21445 : auxDef_1196 := by
  intro aux_sym_2774 aux_sym_7368 sec aux_sym_6753 aux_sym_5355 cn _ _ _ mult aux_sym_7148 tb aux_sym_5457 aux_sym_7230 aux_sym_7063 aux_sym_5929 aux_sym_7976 aux_sym_5807 D C p hp c₁ p1
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨k, -, hk⟩ := (aux_sym_5404 C).full
  have aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := exists_of_complex_lem_9 (aux_sym_138 (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ}, AuxNs5727 M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      AuxNs2654 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, aux_sym_4509 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (aux_sym_138 (C.θ 3) c₁ p ∘ I) ∧ aux_sym_10258 c z 𝒜 c₀ β (aux_sym_138 (C.θ 3) c₁ p ∘ I) ∧ aux_sym_10325 c (C.θ 3) c₁ p I z := fun {M a 𝒜} L aux_sym_2105 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((aux_decl_259 L C).model.ne p hp)
    have b : AuxNs2654 (aux_sym_36 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [AuxNs2654, show (aux_sym_36 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (aux_eq_lem_5447 aux_sym_2105 c₁ p)]
      exact ⟨bas.1, fun j => ((aux_sym_5807 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, aux_sym_1305, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ aux_lem_25322 aux_sym_1305
    obtain ⟨e, z, l, r⟩ := aux_lem_15551 (c := c) aux_sym_7063 aux_sym_5807 L aux_sym_2105 hp p0 h (v.self_of_nhds aux_lem_25322).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := aux_sym_7976 D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, aux_sym_1028⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have aux_sym_7081 : z (aux_sym_138 (C.θ 3) c₁ p ∘ I) ∈ c.Ω := aux_sym_1028.2.1 ▸ v1
  obtain ⟨U, aux_sym_9307, h_step_28469, den⟩ := aux_sym_5929 D 3 _ _ _ three_pos dvd_rfl (aux_sym_5404 C) c s _ I z c₁ p hp bas aux_sym_1028.1 aux_sym_1028.2.1 p1 aux_sym_1028.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p aux_sym_9307
  obtain ⟨i, ρ', σ, P, aux_sym_6643⟩ := aux_sym_7368 s c.N ρ (fun a w => D.aux_sym_9256 (g a) (c.pt (z w))) z _
    (fun a => complex_analytic_lem_110 aux_sym_5355 (aux_sym_10665.P.mem_of_complex_lem_2 cn _) aux_sym_1028.1 aux_sym_7081) aux_sym_1028.1 (complex_deriv_injective_lem_2 aux_sym_5355 (aux_sym_5404 C) hp p1 aux_sym_1028) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (aux_sym_5404 C).model.aux_sym_4076 p hp
  obtain ⟨e, hj⟩ := aux_sym_4182 cn mult aux_sym_5457 aux_sym_4243
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := aux_sym_1352 (c₁ := c₁) aux_sym_2774 aux_sym_5355 cn aux_sym_7148 aux_sym_7230 (aux_sym_5404 C) aux_sym_4243 hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, aux_sym_2105, L, aux_sym_5928⟩ := aux_sym_7976 D q q0
  have f1 := eq_of_nhds_lem_9 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have aux_sym_1626 := fun z' (b : aux_sym_10325 c (C.θ 3) c₁ p I z') γ => eq_of_nhds_lem_2 (W := D.aux_sym_179 U p) f1
    ((nhds_lem_11 sec aux_sym_7063 (aux_sym_5404 C) hp p1 bas aux_sym_1028 b).fun_comp fun v => c.cd (aux_sym_47 γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := aux_decl_195 (a := fun γ => aux_sym_8752 c (D.aux_sym_179 U p) (aux_sym_9571 (C.θ 3) g P σ T c₁ n) (aux_decl_833 c γ z) (aux_sym_138 (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) aux_sym_2105
    obtain ⟨v, aux_sym_8367, aux_sym_6589⟩ := aux_decl_969 K J (L _ m0 dvd_rfl) aux_sym_2105 aux_sym_5928 p1 h l
    exact aux_sym_8367.of_norm_bounded fun γ => (congrArg norm (aux_sym_1626 z' b γ).symm).trans_le (aux_sym_6589.self_of_nhds γ)) (by
    rw [eq_of_nhds_lem_2 (z := aux_decl_833 c 1 z) (z' := z) f1 ((aux_sym_1028.1.continuousAt.eventually (c.op.1.mem_nhds aux_sym_7081)).mono fun w h =>
      (congrArg c.cd (aux_sym_10665.P.aux_sym_324 _)).trans (c.bij.1 _ h).2), aux_sym_8752, if_pos h_step_28469, aux_sym_9571, aux_sym_1028.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n aux_sym_6643))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) aux_sym_2105
  exact ⟨M, a, s, 𝒜, c₀, I, aux_sym_2105, L M M0 d, p0, b, aux_sym_3187 K J (L M M0 d) aux_sym_2105 aux_sym_5928 p1 aux_sym_7063 aux_sym_5807 hp p0 f1 (complex_analytic_lem_139 aux_sym_5355 cn (aux_sym_5404 C) n)
    fun z' b' => (tsum_congr fun γ : D.aux_sym_5807 M => aux_sym_1626 z' b' γ).trans_ne nz⟩

end aux_sym_6671.Z.aux_sym_360
