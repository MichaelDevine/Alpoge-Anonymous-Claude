import Proofs.Matrix.MatrixSubmoduleLinearMapDefs2
import Proofs.Measure.MeasureIntegrableIntegral27
import Proofs.Convex.ConvexMvpolyPoly4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((aux_sym_7755 n - y ∘ .inr) ⬝ᵥ τ *ᵥ (aux_sym_7755 n - y ∘ .inr) / 2 + (aux_sym_7755 n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def auxDef_12410 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) : ℂ := ∑' n, term τ y n
def aux_sym_4076 (m : aux_sym_6975 g → ℤ) : ℂ := ex (aux_sym_7755 (m ∘ .inl) ⬝ᵥ aux_sym_7755 (m ∘ .inr) / 2)
def complexDef_597 (τ : aux_sym_3628 g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (aux_sym_7755 n ⬝ᵥ τ *ᵥ aux_sym_7755 n / 2 + aux_sym_7755 n ⬝ᵥ z)
theorem aux_eq_lem_7111 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℚ) : aux_sym_5344 τ y = auxDef_12410 τ fun i => (y i : ℂ) := by
  unfold aux_sym_5344 auxDef_12410 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, aux_eq_lem_4516, sub_eq_add_neg, neg_div]
theorem aux_eq_lem_13844 (x y : aux_sym_6975 g → ℂ) : aux_sym_165 (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [aux_sym_165, J, dotProduct, mulVec, eq_of_matrix_lem_860, one_apply]
theorem aux_lem_30516 : AuxNs781 (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem aux_eq_lem_14722 : aux_sym_1372 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, eq_of_matrix_lem_579, one_apply]
theorem aux_eq_lem_15892 {κ : Type} [Fintype κ] (a b : κ → ℤ) : aux_sym_7755 a ⬝ᵥ aux_sym_7755 b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, aux_eq_lem_4516]
theorem eq_of_complex_lem_875 {τ : aux_sym_3628 g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem eq_of_complex_lem_205 (τ : aux_sym_3628 g) (m : aux_sym_6975 g → ℤ) (y : aux_sym_6975 g → ℂ) :
    auxDef_12410 τ (y + aux_sym_7755 m) = aux_sym_4076 m * ex (aux_sym_165 (J (Fin g) ℤ) (aux_sym_7755 m) y / 2) * auxDef_12410 τ y := by
  rw [auxDef_12410, auxDef_12410, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + aux_sym_7755 m) ∘ .inl = y ∘ .inl + aux_sym_7755 (m ∘ .inl) := rfl
  have e2 : (y + aux_sym_7755 m) ∘ .inr = y ∘ .inr + aux_sym_7755 (m ∘ .inr) := rfl
  have aux_sym_7858 : (aux_sym_7755 m) ∘ .inl = aux_sym_7755 (m ∘ .inl) := rfl
  have aux_sym_755 : (aux_sym_7755 m) ∘ .inr = aux_sym_7755 (m ∘ .inr) := rfl
  simp only [term, aux_sym_4076, ← aux_lem_32162, Equiv.coe_addRight, e1, e2, aux_sym_7858, aux_sym_755, map_add, add_sub_add_right_eq_sub, aux_eq_lem_13844]
  refine eq_of_complex_lem_13 (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← aux_eq_lem_15892]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (aux_sym_7755 (m ∘ .inl))]
  ring
theorem of_complex_lem_658 {τ : aux_sym_3628 g} (h : τ.IsSymm) (w : Fin g → ℂ) : aux_sym_34 (J (Fin g) ℤ) (auxDef_12410 τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [auxDef_12410, auxDef_12410, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← aux_lem_32162, e1, e2, aux_eq_lem_13844, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize aux_sym_7755 n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    eq_of_complex_lem_875 h w u]
  ring
theorem aux_lem_17448 {τ : aux_sym_3628 g} (h : τ.IsSymm) (y : aux_sym_6975 g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * complexDef_597 τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, complexDef_597, ← aux_lem_32162]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, eq_of_complex_lem_875 h (y ∘ .inr) (aux_sym_7755 n)]
  ring
theorem prod_lem_38 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem sum_le_of_matrix_lem_34 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def aux_sym_4440 (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem aux_lem_31414 {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (aux_sym_4440 (g := g) c R) :=
  prod_lem_38 (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem norm_le_of_complex_sum_lem_3 {τ : aux_sym_3628 g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖complexDef_597 τ z n‖ ≤ aux_sym_4440 c R n := by
  rw [complexDef_597, aux_lem_1349, aux_sym_4440, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (aux_sym_7755 n ⬝ᵥ τ *ᵥ aux_sym_7755 n / 2 + aux_sym_7755 n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, aux_eq_lem_4516]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem norm_of_complex_lem_10 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (z : Fin g → ℂ) : Summable fun n => ‖complexDef_597 τ z n‖ := by
  obtain ⟨c, hc, H⟩ := sum_le_of_matrix_lem_34 h.2
  exact (aux_lem_31414 hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_of_complex_sum_lem_3 H le_rfl)
theorem norm_of_complex_lem_19 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (y : aux_sym_6975 g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [aux_lem_17448 h.1, norm_mul]; exact (norm_of_complex_lem_10 h _).mul_left _
theorem of_complex_deriv_lem_18 {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : aux_sym_10343 f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem sum_lem_260 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_10343 fun z => ∑' n, complexDef_597 τ z n := by
  obtain ⟨c, hc, H⟩ := sum_le_of_matrix_lem_34 h.2
  have ht : ∀ n, aux_sym_10343 fun z => complexDef_597 τ z n := fun n => of_complex_deriv_lem_18 (by unfold complexDef_597 dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (aux_lem_31414 hc _)
      fun n x hx => norm_le_of_complex_sum_lem_3 H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (aux_lem_31414 hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => norm_le_of_complex_sum_lem_3 H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem aux_lem_23408 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_10343 (auxDef_12410 τ) := by
  unfold auxDef_12410
  simp only [aux_lem_17448 h.1, tsum_mul_left]
  refine (of_complex_deriv_lem_18 (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (sum_lem_260 h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → aux_sym_6975 g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem aux_ne_zero_lem_284 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : auxDef_12410 τ ≠ 0 := by
  intro h0
  have := eq_of_complex_norm_lem_3 (norm_of_complex_lem_10 h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (aux_decl_24 t) 0))
    simp [auxDef_12410, term, complexDef_597, aux_lem_32162]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [complexDef_597, aux_eq_lem_5043] at h2
theorem aux_iff_lem_276 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℂ) :
    aux_sym_267 (aux_sym_822 τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, aux_sym_267 (aux_sym_822 τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun aux_sym_6589 => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : aux_sym_267 (aux_sym_822 τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, aux_sym_6589, h1, smul_sub]
  have h3 : aux_sym_267 (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [aux_sym_822, mulVec, dotProduct, eq_of_matrix_lem_385] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (aux_sym_267 (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem aux_sym_3970 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_2482 (J (Fin g) ℤ) aux_sym_4076 (aux_sym_822 τ) (auxDef_12410 τ) := by
  have hH : auxDef_12410 τ ∈ aux_decl_241 (J (Fin g) ℤ) (aux_sym_822 τ) := ⟨aux_lem_23408 h, fun v aux_sym_6589 => by
    obtain ⟨w, rfl⟩ := (aux_iff_lem_276 l1 h v).1 aux_sym_6589; exact of_complex_lem_658 h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (aux_sym_7755 m) (auxDef_12410 τ) = aux_sym_4076 m • auxDef_12410 τ := fun m => iff_of_complex_lem_82.2 (eq_of_complex_lem_205 τ m)
  have A : ∀ f ∈ aux_decl_241 (J (Fin g) ℤ) (aux_sym_822 τ), (∀ m, L (J (Fin g) ℤ) (aux_sym_7755 m) f = aux_sym_4076 m • f) →
      aux_sym_10343 (fun z => f (Sum.elim z 0)) ∧ AuxStruct325 (fun z => f (Sum.elim z 0)) ∧
        (aux_decl_264 (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((aux_iff_lem_276 l1 h _).2 ⟨w, rfl⟩)
    have a1 : aux_sym_10343 (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : AuxStruct325 (fun z => f (Sum.elim z 0)) := fun z m => by
      have := iff_of_complex_lem_82.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : aux_sym_7755 (Sum.elim m 0 : aux_sym_6975 g → ℤ) = Sum.elim (aux_sym_7755 m) 0 := by ext (i | i) <;> simp [aux_eq_lem_4516]
      rw [e, aux_eq_lem_13844] at this
      simpa [← Sum.elim_add_add, aux_sym_4076, aux_eq_lem_5043] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := eq_zero_of_complex_lem_73 a1 a2 (fun n => ⟨ex (aux_sym_7755 n ⬝ᵥ τ *ᵥ aux_sym_7755 n / 2), τ *ᵥ (-aux_sym_7755 n), fun z => by
      have aux_sym_8407 := iff_of_complex_lem_82.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : aux_sym_7755 (Sum.elim 0 n : aux_sym_6975 g → ℤ) = Sum.elim (0 : Fin g → ℂ) (aux_sym_7755 n) := by ext (i | i) <;> simp [aux_eq_lem_4516]
      have aux_sym_6691 := hx (-aux_sym_7755 n) (Sum.elim z (aux_sym_7755 n))
      rw [e, aux_eq_lem_13844] at aux_sym_8407
      rw [aux_eq_lem_13844] at aux_sym_6691
      simp only [← Sum.elim_add_add, aux_sym_4076, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, aux_eq_lem_5043, neg_zero, one_mul, add_neg_cancel] at aux_sym_8407 aux_sym_6691
      rw [add_comm, aux_sym_6691, aux_sym_8407, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ aux_sym_7755 n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨aux_lem_30516, ((l1 g).1 τ h).1, by rw [aux_eq_lem_14722]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, aux_ne_zero_lem_284 h,
    fun f hf hl => ?_⟩
  · rw [aux_sym_4076, ← aux_lem_32162, add_halves, aux_eq_lem_15892, aux_lem_5761]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := A f hf hl
    have h0 := fun h' => aux_ne_zero_lem_284 h (a3 h')
    set c := aux_decl_264 (fun z => f (Sum.elim z 0)) 0 / aux_decl_264 (fun z => auxDef_12410 τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (integrable_of_complex_continuous_lem_8 aux_sym_8407.1 aux_sym_6691 0) ((integrable_of_complex_continuous_lem_8 a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change aux_decl_264 _ 0 - c * aux_decl_264 _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end aux_sym_9078.AuxNs6879
