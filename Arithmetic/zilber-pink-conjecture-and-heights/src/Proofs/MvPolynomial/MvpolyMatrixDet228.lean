import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyMatrixComplex77
import Proofs.Matrix.MatrixDetLinearMap18
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z.aux_sym_360
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.Z.aux_sym_360 Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.Z.AuxNs34
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
variable {s : ℕ} {w : aux_sym_8737 s} {D : AuxStruct54} {c : AuxStruct68 D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → aux_sym_5046 D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : aux_sym_3583 D.n ℝ} {W : Set (aux_sym_3583 D.n ℝ)}
lemma aux_sym_1352 (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : auxDef_10560) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (h : aux_sym_8737 s → ℂ) (f : AuxNs133 s i → aux_sym_8737 s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → aux_decl_357 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (AuxNs133 s i) * aux_decl_357 (aux_sym_8325 s) f p)
    (tb : ∀ y ∈ W, ∃ t, aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, AuxNs251 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖aux_decl_357 A (aux_sym_6674 c g P σ z) w‖ ^ 2 ≤ C * aux_decl_156 D y * x ^ e)
    (hj : ∀ t, aux_sym_4497 D t → ∃ (α : aux_sym_5046 D.n ℚ) (i₀ : κ), aux_sym_8996 D q α ∧ (∀ j, ‖aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (v : aux_sym_8737 s → aux_sym_8737 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, AuxNs251 A i (fun w' => aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, AuxNs251 A i (fun w' => v w' j - c.cd p j) w x') ∧
          complexNormFinsetDef_15 D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    aux_sym_10787 θ i c₁ W (aux_sym_9571 θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * aux_sym_3475 θ 𝒯 k (1 + 2 * T.card) y * aux_decl_156 D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, aux_sym_8744, -⟩ := (cn D).2.2.2.2
  have aux_sym_7148 := aux_sym_4567.aux_sym_7148
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x aux_sym_5130 x1 aux_sym_6384 j => ?_⟩
  obtain ⟨x', h_step_49086, h_step_20245, aux_sym_2926⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x aux_sym_5130 ((aux_sym_7148 D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (aux_sym_6384 j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (aux_mem_lem_2605 h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w aux_sym_5130 analyticAt_const (complex_analytic_lem_9 (g := g) (P := P) (σ := σ) aux_sym_5355 cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (aux_mem_lem_2605 h))) T.card
  have := aux_lem_358 (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * aux_sym_138 θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [aux_sym_138, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq aux_sym_9554.aux_eq_lem_9860.symm))
    (aux_sym_8744 _ (aux_mem_lem_2605 h)).1.le (aux_sym_8744 _ (aux_mem_lem_2605 h)).2.1 aux_sym_9554.aux_le_lem_10455 (zero_le_one.trans x1) (zero_le_one.trans h_step_49086)
    (tb z w A x' a aux_sym_5130 (c.bij.1 _ h).2.symm v h_step_49086 h_step_20245) aux_sym_2926
  refine (Eq.trans_le ?_ this).trans_eq (by unfold aux_sym_3475; change _ * (complexNormFinsetDef_15 D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show aux_decl_357 A (aux_sym_6674 c g P σ z) w = _ from e1, aux_sym_9571, mul_pow, ← pow_mul]
  congr 1; ring

lemma of_complex_norm_lem_25 {F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : aux_sym_3583 D.n ℝ → ℝ} (K : aux_sym_10787 θ i c₁ W F q m e Ψ) {ν : aux_sym_3583 D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    aux_sym_10787 θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, aux_sym_2926⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x aux_sym_5130 x1 aux_sym_6384 l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (aux_mem_lem_2605 o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [aux_sym_138, n, div_zero, mul_zero, norm_zero]; positivity
  have aux_sym_8407 := mul_le_mul_of_nonneg_right (aux_sym_2926 A x aux_sym_5130 x1 aux_sym_6384 c₁) (norm_nonneg (ν (c.pt (z w))))
  have aux_sym_6691 := mul_le_mul_of_nonneg_right (aux_sym_2926 A x aux_sym_5130 x1 aux_sym_6384 l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at aux_sym_8407 aux_sym_6691
  rw [aux_sym_138, div_self n, mul_one] at aux_sym_8407
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (aux_sym_8407.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) aux_sym_6691
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma aux_sym_267 (pow : auxDef_12860) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (aux_sym_6713 : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (aux_sym_6786 : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have aux_sym_2926 : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (aux_sym_6713 γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (aux_sym_6713 1)).trans_le (le_ciSup aux_sym_2926 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (aux_sym_6713 γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup aux_sym_2926 γ).trans (by linarith)) (aux_sym_6713 _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 aux_sym_6786.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, aux_sym_3336, aux_sym_7167, aux_sym_4350⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (aux_sym_6713 _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_3336.ne'
  exact ⟨δ, j, aux_sym_7167, aux_sym_4350⟩
variable {C : D.AuxNs171}
lemma aux_sym_4182 (cn : auxDef_10560) (aux_sym_5457 : auxDef_1268) (aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.aux_sym_5807 3 → ℝ} (aux_sym_6786 : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.aux_sym_5807 3, aux_decl_156 D (aux_sym_47 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, aux_sym_3493 D (fun y => C₀ * aux_sym_3475 (C.θ 3) (C.𝒯 3) k n y * aux_decl_156 D y ^ e) e u := by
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

lemma sum_le_lem_68 {Ψ : aux_sym_3583 D.n ℝ → ℝ} {e : ℕ} {u : D.aux_sym_5807 3 → ℝ} (J : aux_sym_3493 D Ψ e u) (δ : D.aux_sym_5807 3) {V : ℝ} (v : 0 ≤ V) :
    (aux_sym_3493 D (fun y => V * Ψ (aux_sym_47 δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (aux_sym_47 δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← aux_sym_10665.P.aux_sym_10662]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ} {Ψ : aux_sym_3583 D.n ℝ → ℝ}
  {u : D.aux_sym_5807 3 → ℝ} {p : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} (K : aux_sym_10787 (C.θ 3) i c₁ (D.aux_sym_179 U p) F q m e' Ψ) (J : aux_sym_3493 D Ψ e u)
  (L : AuxNs5727 M 𝒜) (aux_sym_2105 : 𝒜 0 = 1) (aux_sym_5928 : ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L aux_sym_2105 aux_sym_5928 p1
lemma aux_sym_3187 {R : ℕ} (hR : m + i + e' ≤ R) (aux_sym_7063 : AuxNs3713) (aux_sym_5807 : AuxNs4880) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, aux_sym_10325 c (C.θ 3) c₁ p I z →
      ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ z) (aux_sym_138 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    mvpolyDetComplexDef R (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (aux_decl_259 L C).model.aux_sym_4076 p hp
  obtain ⟨Ξ, h_step_53136⟩ : ∃ Ξ : (aux_sym_8737 s → _) → aux_sym_8737 s → ℂ, ∀ β w z, aux_sym_10258 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ z) w :=
    ⟨fun β w => ∑' γ : D.aux_sym_5807 M, aux_sym_8752 c (D.aux_sym_179 U p) F (aux_decl_833 c γ (Classical.epsilon fun z => aux_sym_10258 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.aux_lem_361 L aux_sym_7063 (Classical.epsilon_spec (p := fun z => aux_sym_10258 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        sum_eq_of_eventually_nhds_lem f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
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

end
end aux_sym_4729.Z.aux_sym_360
