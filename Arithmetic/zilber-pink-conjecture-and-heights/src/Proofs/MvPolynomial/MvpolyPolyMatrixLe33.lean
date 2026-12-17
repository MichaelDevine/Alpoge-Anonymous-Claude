import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ}

theorem aux_sym_638 {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (aux_sym_6643 : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.AuxNs6544.aux_sym_196 _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ aux_sym_6643.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) aux_sym_6643.ne') (by positivity)
theorem aux_sym_8744 {ι : Type} (s : Finset ι) {a : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.aux_sym_4913) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : aux_sym_3583 D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (aux_sym_95 y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem aux_sym_10745 (aux_sym_9317 : auxDef_9049) (cn : auxDef_10560) (c : aux_sym_298.AuxStruct68 D) (ir : D.auxDef_5201 D.X) (L : Γ ≤ D.aux_sym_5807 3) {κ : Type} {s : aux_sym_3583 D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.aux_sym_4913) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (aux_sym_6643 : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : aux_sym_3583 D.n ℝ → ℂ} (f : aux_sym_4509 D Γ 1 (k + a) φ) (q : aux_sym_4509 D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, aux_sym_4509 D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => aux_sym_911 (aux_sym_10006 D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := aux_sym_8744 (Finset.range R.natDegree) cm
  rw [aux_iff_lem_1079] at f q
  obtain ⟨ψ, a1, a2⟩ := aux_sym_9317 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((aux_sym_8271 c).1 f.1.1) ((aux_sym_8271 c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v aux_sym_6589 => by
      have := (c.aux_sym_5420.1 v aux_sym_6589).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds aux_sym_6589] with x x1 aux_sym_9368
      have aux_sym_9616 := (c.bij.1 x aux_sym_9368).1
      rw [e _ aux_sym_9616]
      exact (aux_sym_638 m aux_sym_6643 (h _ aux_sym_9616)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ aux_sym_9616).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, aux_sym_8753⟩ : ∃ u, D.aux_sym_8435 u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (aux_sym_8271 c).2 (a1.congr fun v aux_sym_6589 =>
    congrArg ψ (c.bij.1 v aux_sym_6589).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.aux_sym_8435 (u ^ n) := fun n => n.rec (one_mem (aux_sym_10006 D)).1 fun n i => of_complex_lem_79 i u1
  have aux_sym_10939 : u ∈ D.aux_sym_4913 := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (of_complex_lem_818 (fun i => of_complex_lem_79 (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [aux_sym_8753 y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := aux_sym_638 (P := 1) (t := u y) (x := s y) m aux_sym_6643 (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, aux_iff_lem_1079.2 ⟨aux_sym_10939, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((aux_sym_10006 D).sub_mem (aux_mem_lem_2071 c (aux_decl_416 (L g)) aux_sym_10939)
    ((aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn (aux_sym_364 D γ)) k) aux_sym_10939)).1 fun y x => ?_).resolve_left p0 y x)⟩, aux_sym_8753⟩
  have := f.2 γ g y x
  rw [aux_sym_8753 y x, aux_sym_8753 _ (aux_sym_9938 (aux_decl_416 (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (aux_sym_8275 cn (aux_decl_416 (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev aux_sym_8736 := {p : Fin 2 × aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ // aux_sym_10258 D B (t p.1) p.2.1 ∧ p.2.2 ∈ aux_sym_4831 D (aux_sym_1372 p.2.1)}
def aux_sym_1168 (f : aux_sym_4940 D) : aux_sym_8736 D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def aux_sym_8154 : aux_sym_3833 D →ₐ[ℂ] aux_sym_8736 D t B → ℂ := Pi.algHom ℂ _ fun p => aux_sym_5536 ⟨_, p.2.2.1⟩
def aux_sym_4230 (k : ℕ) : Submodule ℂ (aux_sym_8736 D t B → ℂ) where
  carrier := aux_sym_1168 D t B '' {f | aux_sym_5356 D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨of_complex_lem_553 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨complex_lem_89, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨of_complex_lem_653 (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem mem_of_complex_lem_37 {a b : ℕ} {x y : aux_sym_8736 D t B → ℂ} (p : x ∈ aux_sym_4230 D Γ y₀ t η B T a) (q : y ∈ aux_sym_4230 D Γ y₀ t η B T b) :
    x * y ∈ aux_sym_4230 D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨of_complex_lem_638 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem aux_mem_lem_1453 (L : Γ ≤ D.aux_sym_5807 3) {x : aux_sym_3833 D} (p : x ∈ aux_sym_8258 D Γ k) : aux_sym_8154 D t B x ∈ aux_sym_4230 D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := aux_eq_lem_439 L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨of_complex_lem_660 a.1 l, fun γ h => eq_of_subgroup_complex_lem_7 a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem aux_lem_10572 {f : aux_sym_4940 D} (h : aux_sym_5356 D y₀ t η Γ B T k f) {i l} (m : aux_sym_10258 D B (t i) l) (n : (aux_sym_4831 D (aux_sym_1372 l)).Nonempty) : aux_sym_4509 D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (aux_eq_lem_12538 γ).1, mul_one] at this⟩
end

theorem aux_sym_229 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6407 : auxDef_13518) (aux_sym_7924 : auxDef_6114) (fs : matrixComplexNormDef_4) (aux_sym_9439 : auxDef_10271) (aux_sym_4091 : auxDef_2806) (low : expLogDef_13) (aux_sym_2027 : complexSumDef_59)
    (aux_sym_9317 : auxDef_9049) : auxDef_9209 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := aux_sym_6407 D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := aux_sym_7924 n, aux_sym_9439 D₀ C.aux_sym_10990.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_step_17870, _, -, h5⟩ := aux_sym_4091 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, aux_sym_2027 η aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : aux_sym_5800 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_step_17870)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : aux_sym_5800 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, aux_sym_838⟩ : aux_sym_5800 fun W => aux_sym_5581 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_17870)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * aux_sym_5581 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_17870)) (W ^ a₁) W := by unfold aux_sym_5581; pb
  obtain ⟨a₄, aux_sym_2364⟩ : aux_sym_5800 fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_step_17870 + 1) := by pb
  beta_reduce at p1 p2 aux_sym_838 aux_sym_2364
  refine ⟨a₄ + h_step_17870, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have aux_sym_7370 : 2 ≤ S := by omega
  have aux_sym_1323 := (aux_sym_2364 S aux_sym_7370).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_step_17870))
  have aux_sym_1492 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_step_17870 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (aux_sym_1323.trans hB))
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have ir := aux_sym_4779 aux_sym_10256 D
  haveI := aux_sym_94 ir
  obtain ⟨w, r, aux_sym_6643, aux_sym_3055, z, aux_sym_7014, aux_sym_619⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace aux_sym_3055 : w ≤ (S + 3) ^ c₁ := aux_sym_3055.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) (h : ∀ i, aux_sym_4509 D Γ 1 w (σ · i)), AuxStruct77 (aux_sym_8258 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl aux_sym_6643 aux_sym_7014 aux_sym_619
    refine ⟨fun x => A *ᵥ z x, fun i => aux_iff_lem_1079.2 ⟨aux_sym_5526 Finset.univ fun j => (aux_sym_10006 D).smul_mem (aux_sym_7014 j).1 (A i j), fun γ q y m => ?_⟩,
      aux_sym_1573 L.1 aux_sym_6643 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • z y from funext fun j => (aux_sym_7014 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := aux_eq_lem_9672 s
  have en := he ▸ aux_le_lem_2449.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have aux_sym_5270 : ∀ x c, x ≤ S → c ≤ c₄ + h_step_17870 → x ^ c ≤ w * S ^ (c₄ + h_step_17870) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ aux_sym_6643))
  obtain ⟨u₀, ⟨u1, y₁, aux_sym_2778, y2⟩, -, aux_sym_10939⟩ := h4 D ι X t s hn b E B _ (aux_sym_5270 _ _ (by omega) (by omega))
  replace u1 : aux_sym_4509 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : AuxStruct153 (aux_sym_8258 D Γ) (aux_sym_4230 D Γ (aux_sym_816 ι y₀) t η B (B ^ (a₄ + h_step_17870))) (aux_sym_8154 D t B) (mk u1) (w * S ^ (c₄ + h_step_17870)) (S ^ a₃) := {
    mul := mem_of_complex_lem_37
    res := aux_mem_lem_1453 L.1
    mem := ⟨aux_mem_lem_710 u1, fun z => y2 (congrArg (aux_sym_5536 ⟨y₁, aux_sym_2778⟩) z)⟩
    aux_sym_4091 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := aux_eq_lem_439 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (aux_sym_1492 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    aux_sym_2027 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_step_17870) + (w * S ^ (c₄ + h_step_17870) + j))).1
      obtain ⟨z, aux_sym_7014, -⟩ := lin_indep_complex_eq_lem_4 L.1 (Module.finBasis ℂ (aux_sym_8258 D Γ (w * S ^ (c₄ + h_step_17870) + (w * S ^ (c₄ + h_step_17870) + j))))
      choose g' g1 g2 using m
      have aux_sym_2926 : ∀ x, ∃ (C : ℝ) (g'' : aux_sym_4940 D), C ≠ 0 ∧ (aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ h_step_17870) _ g'' ∧ auxDef_5024 D t B _ g'' 1) ∧
          aux_sym_1168 D t B g'' = (C : ℂ) • (aux_sym_8154 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : aux_sym_10258 D B (t p.1) p.2) =>
          (aux_sym_10939 Γ Y j _ 0 _ _ L m (aux_lem_10572 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have aux_sym_4982 := of_subgroup_complex_lem_22 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨of_subgroup_lem_17 (of_subgroup_complex_lem_4 aux_sym_4982 complex_of_subgroup_lem ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (aux_sym_1492 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [norm_eq_of_complex_lem_25, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← aux_eq_lem_3502 cn (L.1 v1) a.1 ((aux_sym_4982.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (aux_mem_lem_43 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' aux_sym_8407 aux_sym_6691 aux_sym_5404 using aux_sym_2926
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := aux_sym_5270 1 0 (by omega) (by omega); omega)
        (aux_sym_5270 _ _ (by omega) (by omega)) (aux_sym_1492 _ _ (by omega) (by omega)) aux_sym_7014 aux_sym_6691
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (aux_sym_8407 x)))
      simp only [mul_smul, ← aux_sym_5404, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830⟩ := mvpoly_poly_ne_zero_lem_7 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S aux_sym_7370))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul aux_sym_3055 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 aux_sym_3055))))).trans (p2 S aux_sym_7370)
      have : k ≤ S := by omega
      unfold aux_sym_5581
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (aux_sym_838 S aux_sym_7370))
  obtain ⟨φ, f2, rfl⟩ := aux_eq_lem_439 L.1 aux_sym_8663
  obtain ⟨p, aux_sym_2616, aux_sym_7858⟩ := aux_eq_lem_439 L.1 (G.ev r2)
  have p0 : mk aux_sym_2616 ≠ 0 := fun z => aux_sym_1252 (G.ind _ _ r2 (aux_sym_7858.trans z))
  obtain ⟨u, aux_sym_9157, aux_sym_755⟩ := aux_sym_10745 aux_sym_9317 cn c ir L.1 (fun i => (aux_iff_lem_1079.1 (hσ i)).1) aux_sym_9842 aux_sym_6643 f2 aux_sym_2616
    (fun y m => (congrArg (aux_sym_5536 ⟨y, m⟩) aux_sym_7858).symm.trans (RingHom.congr_fun (aeval_eval_eq_of_complex_lem_2 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (aux_sym_5536 ⟨y, m⟩).toRingHom aux_sym_6830
      rwa [Polynomial.hom_eval₂, aeval_eval_eq_of_complex_lem_2, map_zero, map_pow] at this
  obtain ⟨v, aux_sym_3991, aux_sym_6595⟩ := aux_eq_lem_439 L.1 (G.mul H.mem.1 (aux_mem_lem_710 aux_sym_2616))
  refine ⟨u, _, v, aux_sym_9157, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans aux_sym_1323)),
    ⟨aux_sym_3991, by_contra fun z => mul_ne_zero H.mem.2 p0 (aux_sym_6595.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have aux_sym_8197 : u₀ y * p y = v y := congrArg (aux_sym_5536 ⟨y, a.1⟩) aux_sym_6595
  have h_step_33036 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (aux_sym_7858 ▸ aux_sym_1726) ⟨(i, l, y), m, a⟩
  rw [← aux_sym_8197]
  linear_combination -h_step_33036 - u₀ y * aux_sym_755 y a.1
end aux_sym_6671.aux_sym_6529.AuxNs5161
