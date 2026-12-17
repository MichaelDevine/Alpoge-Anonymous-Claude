import Proofs.MvPolynomial.MvpolyMatrixFinrank21
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.Matrix.MatrixEq12

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1202
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 Matrix Filter Topology MvPolynomial
open W (aux_sym_816 matrixDef_334 aux_sym_1372)
open aux_sym_10278 (aux_sym_4509 AuxNs5727)
open aux_sym_10665.P (aux_sym_10006)
open aux_sym_2902 (aux_sym_3395 aux_eq_lem_11509)
variable {D : AuxStruct54} {β β' : aux_sym_5046 D.n ℚ} {d d' M : ℕ}

theorem aux_sym_713 (h : ∀ i j, (β i j).den ∣ d) : ∃ A : aux_sym_5046 D.n ℤ, aux_sym_3395 A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem aux_sym_4629 (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (aux_sym_4062 β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.aux_sym_5807 (M * (d * d'))) :
    ∃ δ ∈ D.aux_sym_5807 M, aux_sym_7426 ℝ δ * aux_sym_4062 β = aux_sym_4062 β * aux_sym_7426 ℝ γ := by
  obtain ⟨A, a⟩ := aux_sym_713 a
  obtain ⟨B, b⟩ := aux_sym_713 b
  have o : ∀ (c : ℕ) (Z : aux_sym_5046 D.n ℤ), aux_sym_3395 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • aux_sym_3395 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.aux_sym_5807 (M * (d * d')), ∃ G : aux_sym_5046 D.n ℤ, aux_sym_2711 M G 1 ∧ aux_sym_3395 G = β * aux_sym_5088 γ * β' := fun γ g => by
    choose Z z using (((aux_lem_8125 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : aux_sym_5088 γ = aux_sym_3395 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg aux_sym_3395 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, aux_eq_lem_7136, aux_eq_lem_7136, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : aux_sym_3395 G * β = β * aux_sym_5088 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := aux_lem_3805 (by
    rw [aux_eq_lem_7136, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have aux_sym_1524 := (((aux_lem_8125 D _).1 γ).1 g).1
  have s' : aux_sym_7426 ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : aux_sym_5527 D.n) * aux_sym_4062 β = aux_sym_4062 β * aux_sym_7426 ℝ γ := by
    have q : ∀ γ : aux_sym_5527 D.n, aux_sym_7426 ℝ γ = aux_sym_4062 (aux_sym_5088 γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← aux_eq_lem_15563, ← aux_eq_lem_15563]; exact congrArg aux_sym_4062 s
  refine ⟨_, ((aux_lem_8125 D M).1 _).2 ⟨⟨fun x => aux_lem_3805 ?_, ?_⟩, c⟩, s'⟩
  · rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12811, aux_eq_lem_12811, aux_eq_lem_11509, f]
    exact aux_lem_4545 (aux_lem_33335 h i i') (aux_lem_4545 ((aux_lem_8125 D M).2 γ aux_sym_1524).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ aux_sym_1524.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem aux_mem_lem_2530 {g : aux_sym_5046 D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913) (a : D.aux_sym_8435 fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.aux_sym_4913 := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem aux_sym_8119 (aux_sym_6806 : aux_sym_10278.aux_sym_8323) (tr : aux_sym_10278.aux_sym_10769) (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (N : ℕ) (h : D.AuxNs199 D α) (a : matrixDef_334 N α) (b : matrixDef_334 N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.AuxStruct153 M k f →
      (D.AuxStruct153 (M * q) k fun y => j y ^ k * f (aux_sym_816 α y)) ∧ ∃ g, D.AuxStruct153 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aux_sym_816 α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', h_step_42966, h_step_15848, b⟩ := b
  obtain ⟨α', i, i'⟩ := aux_lem_26548 h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, aux_sym_4062 α' *ᵥ aux_sym_4062 α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← aux_eq_lem_15563, i', aux_eq_lem_4667, one_mulVec]
  obtain ⟨aux_sym_8152, -, -, ho, j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := tr D D (aux_sym_4062 α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (matrix_subset_lem h).1.1)).trans
    (Fintype.card_fin _), rfl, aux_eq_lem_6556 h.2.2, h.2.2.2 _ aux_sym_10665.P.aux_sym_4150⟩
  have h_step_46155 : (aux_sym_4062 α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← aux_sym_8152.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have aux_sym_3336 : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((aux_sym_6806 D y m).2.2.1 y m).2.1 (by rw [(aux_sym_6806 D y m).2.1, ← (aux_sym_725 y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.aux_sym_5807 L, aux_sym_7426 ℝ δ * aux_sym_4062 α = aux_sym_4062 α * aux_sym_7426 ℝ γ → ∀ y ∈ D.X, aux_sym_47 δ (aux_sym_4062 α *ᵥ y) = aux_sym_4062 α *ᵥ aux_sym_47 γ y ∧
      D.aux_sym_9256 (aux_sym_7426 ℂ δ) (aux_sym_4062 α *ᵥ y) * j y = j (aux_sym_47 γ y) * D.aux_sym_9256 (aux_sym_7426 ℂ γ) y := fun γ δ m e y hy => by
    have u := (((aux_lem_8125 D _).1 δ).1 m).1
    have := (aux_sym_5151 _ _ e).2.2 ⟨aux_sym_10665.P.aux_lem_10244 u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [aux_sym_10278.aux_sym_10170, aux_sym_7426, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 h_step_42966, (Nat.mul_le_mul d1 h_step_15848).trans_eq (sq N).symm, fun y m => inv_ne_zero (aux_sym_3336 y m),
    fun M k f m => ⟨⟨(aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem aux_sym_4350 k) (aux_mem_lem_2530 aux_sym_8152.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (aux_sym_4062 α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := aux_sym_4629 h.2.2.1 aux_sym_8152.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := aux_sym_3336 _ (((((aux_lem_8125 D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (aux_sym_4062 α *ᵥ _) = _ * (_ * f (aux_sym_4062 α *ᵥ _))
    rw [← e1, m.2 δ g' _ (aux_sym_8152.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (aux_sym_3336 y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem aux_sym_7167 k) m.1
    exact aux_mem_lem_2530 (fun y hy => h_step_46155.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := aux_sym_8152.surjOn hx
    obtain ⟨γ, g', e⟩ := aux_sym_4629 (aux_lem_33335 h.2.2.1 i i') h_step_46155 i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (aux_sym_4062 α * _), ← aux_eq_lem_4667, ← i', aux_eq_lem_15563, mul_assoc, ← mul_assoc (aux_sym_7426 ℝ γ), e, ← mul_assoc, ← mul_assoc, ← aux_eq_lem_15563, i, aux_eq_lem_4667,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (aux_sym_4062 α' *ᵥ aux_sym_4062 α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (aux_sym_3336 y hy))]

theorem aux_sym_10565 (hc : Lie.aux_sym_8163) (D : AuxStruct54) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.aux_sym_5807 3, p.2 = aux_sym_47 γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : aux_sym_5527 D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : aux_sym_5527 D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - aux_sym_47 γ y ≠ 0 =>
    (show ContinuousAt (fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => p.2 - aux_sym_7426 ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((aux_lem_8125 D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem aux_sym_1359 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem aux_sym_10882 {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem aux_lem_18181 (bs : auxDef_369) (aux_sym_4494 : aux_sym_6529.matrixComplexNormDef_4) (D : AuxStruct54) (k : ℕ) (κ : Type) [Fintype κ] (u : aux_sym_3583 D.n ℝ → κ → ℂ) (aux_sym_5270 : 0 < k)
    (h : ∀ j f, D.AuxStruct153 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, aux_sym_6643, aux_sym_4002⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (aux_sym_4002 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 aux_sym_5270)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 aux_sym_5270)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, aux_sym_6643.ne', aux_sym_5270.ne'] using (t y hy).antisymm (by simp [z, aux_sym_6643.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := aux_sym_4494 D 3 w r θ three_pos dvd_rfl aux_sym_6643 (fun i => mul_one w ▸ (aux_sym_4002 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (aux_sym_4002 k f).1 m; ⟨_, fun y hy => e y hy ▸ aux_sym_1359 p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.aux_sym_4831 D (aux_sym_1372 1) := fun y m => ⟨m, by rw [show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec]⟩
  have m := (aux_sym_10006 D).pow_mem (show f ∈ D.aux_sym_4913 from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, aux_sym_838⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, aux_sym_9577, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, aux_sym_5432, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    aux_sym_10882 (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact aux_sym_1359 (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using aux_sym_838 y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ aux_sym_6643.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) aux_sym_6643.ne')

end aux_sym_4729.aux_sym_6445.AuxNs1202
