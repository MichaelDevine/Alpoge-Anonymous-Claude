import Proofs.Matrix.MatrixSubmoduleLinearMapEq64
import Proofs.Matrix.MatrixExpFinsetLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.E
open Matrix Complex aux_sym_6671.L Metric Finset
open W (auxDef_194 auxDef_2239 aux_sym_1372 AuxNs5263 aux_sym_10481 aux_sym_4831 aux_sym_2804)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806)
theorem le_of_submodule_lem_21 (tr : aux_sym_10769) (aux_sym_2468 : aux_sym_8323) (gp : auxDef_144) (aux_sym_9945 : AuxNs2769) (aux_sym_2728 : aux_sym_4729.AuxNs915.auxDef_9143) (D₁ D : AuxStruct54) {t P : aux_sym_5046 D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : AuxNs262 D₁ t D₁.y₀) (hP : aux_sym_4729.AuxNs915.AuxNs176 D₁ P) (ir : aux_sym_4729.AuxNs915.aux_sym_7276 R D₁ D₁.y₀ t P) (aux_sym_6833 : aux_sym_4729.AuxNs915.AuxStruct65 R D₁.n) (aux_sym_6506 : μ ≤ R)
    (hμ : aux_sym_4729.AuxNs915.aux_sym_7326 μ D.n) (aux_sym_2187 : c₃ ≤ R) (aux_sym_7755 : aux_sym_4729.AuxNs915.aux_sym_3535 c₃ D X) (aux_sym_10735 : aux_sym_4729.AuxNs915.X 4 R ≤ c) (h_step_31792 : auxDef_194 D) (aux_sym_4077 : aux_sym_10481 D₁ D g)
    (w : ∀ ω : aux_sym_5046 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)) (aux_sym_5270 : 0 < k) (hf : D₁.aux_sym_8435 f)
    (b : ∀ y ∈ aux_sym_4831 D₁ t, aux_sym_2804 D₁ k f y ≤ 1) {x} (h_step_22784 : x ∈ aux_sym_4831 D₁ t) (aux_sym_5344 : AuxNs5263 D Z (g *ᵥ x)) :
    ∃ y ∈ aux_sym_4831 D₁ t, AuxNs5263 D ((X + 2) ^ c) (g *ᵥ y) ∧ aux_sym_2804 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D₁ k f y := by
  obtain ⟨aux_sym_7579, nR, c₁, l1, c₂, aux_sym_1247, -, aux_sym_3087⟩ := id aux_sym_6833
  obtain ⟨d, aux_sym_4684, -, β, χ, ch⟩ := (aux_sym_3087 D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, aux_sym_6612, r1, s1, s2, h_step_17050, h_step_25330, aux_sym_1771⟩ := aux_sym_2728 D₁ t P R c₂ d β χ aux_sym_6833 hI hP ir aux_sym_1247
    (aux_sym_4684.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (aux_sym_3087 D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, aux_sym_5940, a, C, ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩, hC, hc⟩ := aux_lem_25059 aux_sym_7579 (aux_sym_4077.2.1.ge.trans nR) l1 aux_sym_2187 s1 s2 h_step_17050 aux_sym_10735
  obtain ⟨K, K1, ha, lt⟩ := aux_lem_28275 aux_sym_9945 hμ s0 aux_sym_5940 h_step_25330 T1 u1 (aux_sym_6506.trans aux_sym_8753) aux_sym_10939 u4
  have hm := aux_ne_zero_lem_365 aux_sym_9945 hμ (a := R) (aux_sym_6506.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 aux_sym_8753 aux_sym_10939 u4 aux_sym_3087 aux_sym_6833 ir aux_sym_2728 s1 h_step_17050 aux_sym_10735 hμ aux_sym_6506
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, aux_sym_10448⟩ := aux_sym_7755
  have aux_sym_5471 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have aux_sym_10825 := one_le_mul_of_one_le_of_one_le (K1) H1
  have aux_sym_3776 := (tr D₁ D g aux_sym_4077).1.1
  have pd := fun y (u : y ∈ aux_sym_4831 D₁ t) => aux_lem_12569 D (aux_sym_3776 u.1)
  let α := fun y => aux_decl_274 s (K * (X + 2) ^ c₃) (D.aux_sym_6532 (g *ᵥ y))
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
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => aux_sym_4826 ⟨aux_sym_3776 u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le aux_sym_5471 a))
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
      (hm _ Z (X + Z + 2) _ (pd x h_step_22784) aux_sym_10825 (by linarith) aux_sym_8455 (by linarith) aux_sym_5344.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.aux_sym_4729.AuxNs915.AuxNs6554.aux_sym_115 : aux_sym_4729.AuxNs915.auxDef_8866 := fun tr aux_sym_2468 gp aux_sym_9945 aux_sym_2728 D y l P R c c' Y Z k m f aux_sym_6833 aux_sym_6506 hm aux_sym_2187 aux_sym_7755 h_step_31792 _ hI hP ir aux_sym_10735 aux_sym_5270 hf b x aux_sym_4537 aux_sym_5344 => by
  have hy := hI.2.2.2
  have e := aux_sym_10665.P.aux_eq_lem_1843 hy
  have aux_sym_4077 : aux_sym_10481 (aux_sym_10665.P.aux_sym_8370 hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ aux_sym_4831 (aux_sym_10665.P.aux_sym_8370 hy) l ↔ x ∈ aux_sym_4831 D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, aux_sym_6445, j, -, aux_sym_4350, aux_sym_725, -⟩ := tr _ D 1 aux_sym_4077
  simp only [one_mulVec] at aux_sym_6445 aux_sym_725
  have aux_sym_10648 : ∀ x ∈ (aux_sym_10665.P.aux_sym_8370 hy).X, aux_sym_2804 (aux_sym_10665.P.aux_sym_8370 hy) k (fun x => f x * (j x)⁻¹ ^ k) x = aux_sym_2804 D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((aux_sym_2468 _ x m).2.2.1 x m).2.1 ((aux_sym_2468 _ x m).2.1.trans (by rw [← (aux_sym_725 x m).1, z]; simp))
    rw [aux_sym_2804, aux_sym_2804, ← (aux_sym_725 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := le_of_submodule_lem_21 tr aux_sym_2468 gp aux_sym_9945 aux_sym_2728 (aux_sym_10665.P.aux_sym_8370 hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir aux_sym_6833 aux_sym_6506 hm aux_sym_2187 aux_sym_7755 aux_sym_10735 h_step_31792 aux_sym_4077 (fun ω o => A.aux_sym_8584 fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) aux_sym_5270 (aux_sym_6529.Std.of_complex_lem_897 ((aux_sym_6445 f).1 hf) aux_sym_4350.1 k)
    (fun x m => (aux_sym_10648 x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 aux_sym_4537) ((one_mulVec x).symm ▸ aux_sym_5344)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [aux_sym_10648 _ u.1, aux_sym_10648 _ (e.ge aux_sym_4537.1)] at l⟩

end aux_sym_6671.aux_sym_10278.E
