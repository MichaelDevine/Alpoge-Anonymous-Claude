import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists3
import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_360
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.Z.AuxNs34
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
variable {s : ℕ} {w : aux_sym_8737 s} {D : AuxStruct54} {c : AuxStruct68 D} {z : aux_sym_8737 s → aux_sym_8737 c.N} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → aux_sym_5046 D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : aux_sym_3583 D.n ℝ} {W : Set (aux_sym_3583 D.n ℝ)}

lemma aux_lem_358 {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (aux_sym_4502 : x ≤ E * a ^ τ) (aux_sym_6713 : 0 ≤ g)
    (g1 : g ≤ 1) (aux_sym_5432 : 0 ≤ E) (aux_sym_2679 : 0 ≤ X) (aux_sym_8729 : 0 ≤ X') (aux_sym_8407 : V ^ 2 ≤ C * g * X' ^ e)
    (aux_sym_6691 : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (aux_sym_8407.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) aux_sym_6713 g1, mul_nonneg (pow_nonneg aux_sym_6713 k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg aux_sym_6713 k) a0]
  have h3 := aux_sym_6691.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg aux_sym_2679 e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def aux_sym_9571 (n : ℕ) (z : aux_sym_8737 s → aux_sym_8737 c.N) (w : aux_sym_8737 s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * aux_decl_357 (aux_sym_8325 s) (aux_sym_6674 c g P σ z) w ^ n
variable (θ 𝒯 k) in
def aux_sym_3475 (n : ℕ) (y : aux_sym_3583 D.n ℝ) : ℝ := complexNormFinsetDef_15 D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * aux_decl_156 D y ^ k) ^ n
lemma aux_le_lem_7549 (n : ℕ) : 0 ≤ aux_sym_3475 θ 𝒯 k n y := mul_nonneg aux_sym_9554.aux_le_lem_10455 (by unfold aux_sym_10665.aux_decl_156; positivity)
lemma aux_eq_lem_9506 (cn : auxDef_10560) (b : D.Base 3 θ 𝒯) (aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => θ y i) {γ} (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) (n : ℕ) :
    aux_sym_3475 θ 𝒯 k n (aux_sym_47 γ y) = aux_sym_3475 θ 𝒯 k n y := by
  rw [aux_sym_3475, aux_sym_3475, aux_sym_4567.eq_of_complex_finset_lem b m h, aux_sym_9554.aux_lem_12720 aux_sym_4243 h m, ← (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_9554.aux_decl_416 h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma eq_of_nhds_lem_9 (n : ℕ) (z z' : aux_sym_8737 s → aux_sym_8737 c.N) (w : aux_sym_8737 s) (e : z =ᶠ[𝓝 w] z') : aux_sym_9571 θ g P σ T c₁ n z w = aux_sym_9571 θ g P σ T c₁ n z' w := by
  rw [aux_sym_9571, aux_sym_9571, e.self_of_nhds, aux_eq_lem_1532 fun μ => e.mono fun w' h => ?_]
  unfold aux_sym_6674
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma complex_analytic_lem_110 (aux_sym_5355 : aux_sym_298.auxDef_229) {f : aux_sym_3583 D.n ℝ → ℂ} (h : f ∈ D.aux_sym_4913) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (aux_sym_5355 D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma complex_analytic_lem_9 (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : auxDef_10560) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : AuxNs133 s i) : AnalyticAt ℂ (aux_sym_6674 c g P σ z μ) w := by
  unfold aux_sym_6674
  cases σ μ
  exacts [complex_analytic_lem_110 aux_sym_5355 (aux_sym_10665.P.mem_of_complex_lem_2 cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma complex_analytic_lem_139 (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : auxDef_10560) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : aux_sym_8737 s → aux_sym_8737 c.N) (w : aux_sym_8737 s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (aux_sym_9571 θ g P σ T c₁ n z) w :=
  ((complex_analytic_lem_110 aux_sym_5355 (b.aux_sym_5811 c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => complex_analytic_lem_110 aux_sym_5355 (b.aux_sym_5811 j) a m).pow 2)).mul
    ((complex_analytic_lem_82 analyticAt_const (complex_analytic_lem_9 aux_sym_5355 cn a m)).pow n)
variable (θ i c₁ W) in
def aux_sym_10787 (F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ) (q m e : ℕ) (Ψ : aux_sym_3583 D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, aux_sym_8996 D q α ∧ (∀ j, ‖aux_sym_138 θ i₀ (aux_sym_192 D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, AuxNs251 A i (fun w' => aux_sym_138 θ i₀ (aux_sym_192 D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * aux_sym_138 θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma aux_sym_1352 (aux_sym_2774 : complexDef_154) (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : auxDef_10560) (aux_sym_7148 : detComplexAnalyticDef_4) (aux_sym_7230 : aux_sym_8091) (b : D.Base 3 θ 𝒯) (aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, AuxNs251 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖aux_decl_357 A (aux_sym_6674 c g P σ z) w‖ ^ 2 ≤ C * aux_decl_156 D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      aux_sym_10787 θ i c₁ W (aux_sym_9571 θ g P σ T c₁ n) q m e' fun y => C₀ * aux_sym_3475 θ 𝒯 k (1 + 2 * T.card) y * aux_decl_156 D y ^ e₀ := by
  obtain ⟨m, hm⟩ := aux_sym_2774 s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := aux_sym_7230 D κ θ 𝒯 k b aux_sym_4243 c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, aux_sym_8744, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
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

variable {C : D.AuxNs171} {M a : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} {c₀ : Fin (C.r M)}
  {β : aux_sym_8737 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma aux_eq_lem_5447 (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : aux_sym_3583 D.n ℝ) :
    (aux_sym_36 C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = aux_sym_138 (C.θ 3) c₁ y :=
  congrArg (aux_sym_138 (C.θ 3) c₁) ((congrArg (aux_sym_192 D · y) h).trans (aux_sym_1759 y))
lemma aux_sym_386 {c₁ : Fin (C.r 3)} {F : (aux_sym_8737 s → aux_sym_8737 c.N) → aux_sym_8737 s → ℂ} {q m e : ℕ} {Ψ : aux_sym_3583 D.n ℝ → ℝ} (K : aux_sym_10787 (C.θ 3) i c₁ W F q m e Ψ)
    (h_step_18000 : ∀ y, 0 ≤ Ψ y) (L : AuxNs5727 M 𝒜) (aux_sym_2105 : 𝒜 0 = 1) (aux_sym_5928 : ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i)
    (h : aux_sym_10258 c z 𝒜 c₀ β w) {A} {x : ℝ} (aux_sym_5130 : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (aux_sym_6384 : ∀ j, ‖β w j‖ ≤ 1 → AuxNs251 A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.aux_sym_5807 M) :
    ‖(of (A w)).det ^ m * aux_sym_8752 c W F (aux_decl_833 c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (aux_sym_47 γ (c.pt (z w))) := by
  rw [← (aux_eq_lem_9066 hγ h.self_of_nhds.2.1).2]
  replace h := h.aux_sym_192 L hγ
  generalize aux_decl_833 c γ z = z at h ⊢
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := h.self_of_nhds
  unfold aux_sym_8752
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, aux_sym_2926⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := aux_sym_5928 α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (aux_eq_lem_12292 (aux_sym_369 L l) d (aux_mem_lem_2605 k.2.1) i₀ j).symm
    rw [← aux_sym_6438, show aux_sym_36 C M 𝒜 c₀ _ _ = _ from congrFun (aux_eq_lem_5447 aux_sym_2105 c₁ _) j]
    exact aux_sym_2926 A x aux_sym_5130 x1 (fun j => (aux_sym_6384 _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (h_step_18000 _)
variable (c c₁ θ p) in
def aux_sym_10325 (I : Fin s → κ) (z : aux_sym_8737 s → aux_sym_8737 c.N) : Prop := AnalyticAt ℂ z (aux_sym_138 θ c₁ p ∘ I) ∧ z (aux_sym_138 θ c₁ p ∘ I) = c.cd p ∧
  aux_sym_4509 (aux_sym_138 θ c₁ p) I (fun w => aux_sym_138 θ c₁ (c.pt (z w))) (aux_sym_138 θ c₁ p ∘ I)
lemma nhds_lem_11 (sec : auxDef_4329) (aux_sym_7063 : AuxNs3713) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : AuxNs2654 (aux_sym_138 θ c₁ p) I)
    {z' : aux_sym_8737 s → aux_sym_8737 c.N} (h : aux_sym_10325 c θ c₁ p I z) (h' : aux_sym_10325 c θ c₁ p I z') : z' =ᶠ[𝓝 (aux_sym_138 θ c₁ p ∘ I)] z := by
  obtain ⟨f, aux_sym_1305, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ aux_lem_25322 aux_sym_1305
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact aux_lem_361 aux_sym_7063 three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.aux_lem_361 (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.aux_lem_361 (by simpa only [h.2.1, p2] using u)).symm)
lemma complex_deriv_injective_lem_2 (aux_sym_5355 : aux_sym_298.auxDef_229) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : aux_sym_10325 c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (aux_sym_138 θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => aux_sym_138 θ c₁ (c.pt v) ∘ I) (z (aux_sym_138 θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (complex_analytic_lem_110 aux_sym_5355 (b.aux_sym_5811 _) analyticAt_id p1).div (complex_analytic_lem_110 aux_sym_5355 (b.aux_sym_5811 _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => aux_sym_138 θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma aux_lem_15551 (aux_sym_7063 : AuxNs3713) (aux_sym_5807 : AuxNs4880) (L : AuxNs5727 M 𝒜) (aux_sym_2105 : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : aux_sym_4509 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = aux_sym_36 C M 𝒜 c₀ p) :
    w = aux_sym_138 (C.θ 3) c₁ p ∘ I ∧ ∃ z, aux_sym_10258 c z 𝒜 c₀ β w ∧ aux_sym_10325 c (C.θ 3) c₁ p I z := by
  obtain rfl : w = aux_sym_138 (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← aux_eq_lem_5447 (c₀ := c₀) aux_sym_2105]; rfl
  obtain ⟨T, hT, t0⟩ := (aux_decl_259 L C).model.aux_sym_4076 p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L aux_sym_7063 aux_sym_5807 hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := aux_sym_4509.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [aux_eq_lem_5447 aux_sym_2105] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, aux_eq_lem_5447 aux_sym_2105])⟩

end aux_sym_6671.Z.aux_sym_360
