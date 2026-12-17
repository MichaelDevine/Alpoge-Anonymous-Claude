import Proofs.Matrix.MatrixExpFinsetLe3
import Proofs.Matrix.MatrixDetSubmoduleEq35
import Proofs.Measure.MeasureMatrixDetMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.E
open Matrix Complex aux_sym_6671.L Metric Finset
open W (auxDef_194 auxDef_2239 aux_sym_1372 AuxNs5263 aux_sym_10481 aux_sym_4831 aux_sym_2804)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806)
variable {D₁ D : AuxStruct54} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : aux_sym_5046 D₁.n ℝ} {j : ℕ}
theorem matrix_eq_lem_26 {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (matrix_injective_lem_19 g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem aux_sym_4537 {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (aux_sym_6612 : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self aux_sym_6612⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ aux_sym_6612.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self aux_sym_6612))⟩
theorem aux_lem_3428 (s : auxDef_194 D) {ω : aux_sym_5046 D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ aux_sym_8218 v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ aux_sym_8218 y = 0) =>
    show ω *ᵥ aux_sym_8218 _ = 0 by
      rw [show aux_sym_8218 (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (aux_sym_8218 x) *ᵥ aux_sym_8218 y from funext fun i => by simp [aux_sym_8218, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ aux_sym_8218 (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show aux_sym_8218 (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [aux_sym_8218, o], mulVec_single_one] at k
  exact congrFun k a
theorem aux_sym_8472 (gp : auxDef_144) (hI : AuxNs262 D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ aux_sym_4831 D₁ t) :
    ∃ h, aux_sym_10481 D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ aux_sym_4831 D₁ t, h *ᵥ x ∈ aux_sym_4831 D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : aux_sym_10481 D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem aux_eq_lem_10821 (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem eq_of_matrix_lem_527 (Q : aux_sym_5046 D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem aux_eq_lem_4121 : gᵀ * aux_sym_9261 D.L ℝ * g = aux_sym_9261 D₁.L ℝ := aux_lem_10768 fun u v => by
  rw [← eq_of_matrix_lem_273, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_10821 a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem aux_eq_lem_12638 (x) : gᵀ * D.aux_sym_6532 (g *ᵥ x) * g = D₁.aux_sym_6532 x := by
  rw [AuxStruct54.aux_sym_6532, AuxStruct54.aux_sym_6532, ← aux_eq_lem_4121 a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem aux_decl_282 (s : auxDef_194 D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D))
    {S : Set (aux_sym_5046 D.n ℤ)} (hS : (Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' S) : Set (aux_sym_5046 D.n ℚ)) = auxDef_2239 D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, aux_sym_8639 D y (ω.map Int.cast *ᵥ v) ≤ H * aux_sym_8639 D y v) (k : ∀ v w, (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w) ^ 2 ≤ aux_sym_8639 D y v * aux_sym_8639 D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, aux_sym_6386 (D.aux_sym_6532 y) (Bᵀ l) < 1 ∧ ∀ w, aux_sym_6386 (D.aux_sym_6532 y) w ≤ H * aux_sym_6386 (D.aux_sym_6532 y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * aux_sym_9261 D₁.L ℝ * B' = 0 ∧ (∃ A : aux_sym_5046 (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = aux_sym_8218 (aux_sym_7755 (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← aux_eq_lem_4121 a i i', eq_of_matrix_lem_527 i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (aux_le_lem_6556 D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (aux_sym_9261 D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show aux_sym_8218 (aux_sym_7755 (Bᵀ l)) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 (aux_sym_7755 (Bᵀ l')) = (Bᵀ l ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [aux_sym_8218, aux_sym_7755, dotProduct, mulVec, aux_sym_9261]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [aux_sym_6386, aux_eq_lem_7753]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, aux_sym_7836.aux_sym_3395] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := aux_lem_3428 s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, aux_eq_lem_10821 a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := aux_sym_7755 (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (matrix_injective_lem_19 _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem aux_sym_115 : auxDef_8866 := fun tr aux_sym_2468 gp nu aux_sym_6458 aux_sym_9945 aux_sym_2728 aux_sym_7755 D₁ t P aux_sym_5026 tt ty hW P0 PP pc => by
  have hI : AuxNs262 D₁ t D₁.y₀ := ⟨aux_sym_5026, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, aux_sym_6458⟩ := aux_sym_6458 D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := aux_sym_6458 D₁ le_rfl t _ hI
  obtain ⟨r, s, h_step_565, aux_sym_6612, r1, s0, aux_sym_5940, aux_sym_1771⟩ := aux_sym_2728 D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, h_step_17050, h_step_25330, aux_sym_5940⟩ : ∃ η ≤ h_step_565, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min aux_sym_5940 one_pos⟩
  obtain ⟨c₃, aux_sym_7755⟩ := aux_sym_7755 D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => aux_sym_5846 aux_sym_9945 n s0 aux_sym_5940 h_step_25330 T1
  choose m hm using fun n => aux_sym_7446 aux_sym_9945 n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos aux_sym_5940))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f h_step_31792 aux_sym_4077 w dt aux_sym_5270 hf b x h_step_22784 aux_sym_5344 => ?_⟩
  rw [aux_sym_4077.2.1] at ha hc
  obtain ⟨-, S, hS, aux_sym_10448⟩ := aux_sym_7755 D X aux_sym_4077.2.1.ge h_step_31792 dt
  have aux_sym_5471 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have aux_sym_10825 := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have aux_sym_3776 := (tr D₁ D g aux_sym_4077).1.1
  have pd := fun y (u : y ∈ aux_sym_4831 D₁ t) => aux_lem_12569 D (aux_sym_3776 u.1)
  let α := fun y => aux_decl_274 s (K D.n * (X + 2) ^ c₃) (D.aux_sym_6532 (g *ᵥ y))
  have h_step_17806 : ∀ y ∈ aux_sym_4831 D₁ t, 1 ≤ α y := fun y u => aux_le_lem_9495 aux_sym_9945 (pd y u) aux_sym_10825
  have aux_sym_6886 : ∀ x ∈ D.X, ∀ y ∈ D.X, aux_decl_452 D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.aux_sym_6532 y - D.aux_sym_6532 x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((aux_lem_12569 D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (aux_lem_12569 D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D aux_sym_4077.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (aux_le_lem_6556 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have h_step_48783 : ∀ D' g, aux_sym_10481 D₁ D' g → ∀ a ∈ ball 0 1, aux_decl_452 D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ aux_decl_452 D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g aux_sym_4077 a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [aux_decl_452, aux_decl_452, ← mulVec_sub, ← mulVec_sub, (tr _ _ g aux_sym_4077).2.1, (tr _ _ g aux_sym_4077).2.1, ← ch.aux_sym_1139.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.aux_sym_8435 f → (∀ y ∈ aux_sym_4831 D₁ t, aux_sym_2804 D₁ k f y ≤ 1) → 0 < aux_sym_2804 D₁ k f x → ∃ y ∈ aux_sym_4831 D₁ t, AuxNs5263 D ((X + 2) ^ c) (g *ᵥ y) ∧
      aux_sym_2804 D₁ k f x / α x ^ (C * (k + 1)) ≤ aux_sym_2804 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ aux_sym_2804 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine aux_sym_9406 (Φ := fun y => aux_sym_2804 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (h_step_17806 y u))).trans
      (b y u)) (fun y u aux_sym_4826 => ?_) h_step_22784 (div_pos p (pow_pos (one_pos.trans_le (h_step_17806 x h_step_22784)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, aux_sym_2058, h_step_19516, rfl, aux_sym_4184, aux_sym_10434⟩ := aux_sym_8472 gp hI pc u
    have h_step_2610 : aux_sym_10481 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 h_step_19516)).trans aux_sym_4077.1, aux_sym_4077.2.1, fun x => by
      rw [Matrix.mul_assoc, aux_sym_2058.2.2.1, ← Matrix.mul_assoc, aux_sym_4077.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ aux_sym_3776 u.1⟩
    obtain ⟨g', i, i'⟩ := matrix_eq_lem_26 aux_sym_4077.2.1 h_step_2610.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := h_step_19516.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← aux_sym_4184, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => aux_sym_10434 _ (ch.pt a v).1
    have aux_sym_3297 : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), aux_sym_1573 (D₁.aux_sym_6532 x) (g' * B) = aux_sym_1573 (D.aux_sym_6532 (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [aux_sym_1573, ← aux_eq_lem_12638 h_step_2610 i i', eq_of_matrix_lem_527 i, mulVec_mulVec, aux_sym_1573]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => aux_sym_4826 ⟨aux_sym_3776 u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le aux_sym_5471 a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (aux_le_lem_6556 D (aux_sym_3776 u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := aux_decl_282 (j := j) (B := B) h_step_2610 i i' h_step_31792 P0 pc w' hS (aux_sym_3776 u.1) (fun ω o => aux_sym_10448 ω o _ (aux_sym_3776 u.1))
        (fun v w => ((nu D aux_sym_4077.2.1.ge _ (aux_sym_3776 u.1) _ (aux_sym_3776 u.1)).2.2.2.2.2.2.2 v w).2) r l
      aux_sym_1771 ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (h_step_17806 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := aux_sym_6886 _ (aux_sym_3776 u.1) _ (aux_sym_3776 u.1) (by simp [aux_decl_452, aux_sym_8639])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [aux_sym_6612.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos aux_sym_5940 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have aux_sym_5811 : ∀ F, D₁.aux_sym_8435 F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, aux_sym_9003, aux_sym_6212⟩ := ((aux_sym_2468 D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h aux_sym_2058).2.2.2.1 F).1 o)
      exact (aux_sym_9003.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (aux_sym_6212 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have aux_sym_3336 := fun x v => ((aux_sym_2468 D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => complex_norm_eq_lem_56 D₁ k f x _ (aux_sym_3336 x v) (norm_pos_iff.2 (aux_sym_3336 _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := aux_sym_4537 (((aux_sym_5811 f hf).fun_mul ((aux_sym_5811 _ (of_complex_lem_568 D₁ (aux_sym_6806 D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(aux_decl_156 D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) aux_sym_6612 r1
    obtain ⟨p, l'⟩ := aux_sym_4865 (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := h_step_48783 D _ h_step_2610 _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), aux_sym_6886 _ (aux_sym_3776 (fx _ (ms p ζ e)).1) _ (aux_sym_3776 u.1) (by simpa only [mulVec_mulVec] using o.1),
          aux_sym_6886 _ (aux_sym_3776 u.1) _ (aux_sym_3776 (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [aux_sym_3297] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (of_matrix_lem_72 (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show aux_sym_7793 D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (aux_sym_3336 _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.aux_sym_1139.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨aux_sym_9003, -, aux_sym_6212, -⟩ := nu D₁ le_rfl _ v _ u.1
        have aux_sym_2337 := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (aux_sym_6212.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (aux_le_lem_6556 D₁ u.1 _)) ((add_le_add le_rfl
            (h_step_48783 _ h aux_sym_2058 _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) aux_sym_9003.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) aux_sym_2337 k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ aux_sym_2804 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((aux_sym_2468 D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [aux_sym_2804])
      (by simp [aux_sym_2804])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have aux_sym_8455 := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (h_step_17806 x h_step_22784)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (h_step_17806 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (h_step_17806 x h_step_22784))
      (hm D.n _ Z (X + Z + 2) _ (pd x h_step_22784) aux_sym_10825 (by linarith) aux_sym_8455 (by linarith) aux_sym_5344.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end aux_sym_6671.aux_sym_10278.E
