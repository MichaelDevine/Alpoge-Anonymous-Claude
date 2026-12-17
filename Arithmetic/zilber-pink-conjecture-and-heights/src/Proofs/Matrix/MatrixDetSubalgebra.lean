import Mathlib
import Proofs.Matrix.MatrixDetLinearMap13
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem aux_sym_1601.mono {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) {X X' : ℝ} (h : aux_sym_1601 v X) (hX : X ≤ X') : aux_sym_1601 v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using aux_sym_6589.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def complex_aux (g : ℕ) : Subalgebra ℂ (complexDef_360 g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ aux_sym_7103 g, ∀ X : ℝ, 1 ≤ X → aux_sym_1601 v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v aux_sym_6589 X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v aux_sym_6589 X hX hs) (h' v aux_sym_6589 X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v aux_sym_6589 X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v aux_sym_6589 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v aux_sym_6589 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem AuxNs4783.complex_aux {F : complexDef_360 g → ℂ} (h : AuxNs4783 F) : F ∈ complex_aux g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v aux_sym_6589 X hX hs =>
    (h v aux_sym_6589 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem det_complex_mem_lem_3 (γ : aux_sym_5458 g) : (fun v : complexDef_360 g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ complex_aux g := by
  have hs : AuxNs1096 (complex_aux g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [aux_eq_lem_12467] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := AuxNs1096.det (𝓜 := complex_aux g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (complex_aux g).add_mem (((AuxNs1096.const _).mul hs) i j) (mem_of_complex_lem_184 _)
  exact ⟨C, n, hC, fun v aux_sym_6589 X hX hs => by simpa using h v aux_sym_6589 X hX hs⟩

theorem exp_le_lem_59 (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem aux_lem_7892 {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : aux_sym_3628 g} (h : AuxNs143 c τ) : AuxNs143 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem norm_le_of_complex_finset_lem (aux_sym_4350 : aux_sym_2033) (aux_sym_4079 : complexAnalyticDef_5) (aux_sym_1753 : auxDef_4081) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : complexDef_360 g → ℂ} (hF : AuxNs4783 F)
    (γ : aux_sym_5458 g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ aux_sym_7103 g, AuxNs143 c (sym (auxDef_2809 γ v)) →
      ‖aux_sym_4076 M T (sym v) * F v‖ ≤ C * ‖aux_sym_9136 M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (aux_sym_1753 g).2 c hc
  obtain ⟨aux_sym_2246, h2⟩ := (aux_sym_1753 g).1 γ⁻¹
  obtain ⟨aux_sym_6164, n, aux_sym_2909, h3⟩ := (complex_aux g).mul_mem ((complex_aux g).pow_mem ((complex_aux g).add_mem (complex_aux g).one_mem (det_complex_mem_lem_3 γ)) k)
    hF.complex_aux
  obtain ⟨aux_sym_8862, δ, hδ, h4⟩ := hB.decay
  obtain ⟨aux_sym_11020, h5⟩ := exp_le_lem_59 (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|aux_sym_8862| * (aux_sym_6164 * ((|aux_sym_2246| + 1) * (|C1| + 1) ^ 6) ^ n) * |aux_sym_11020| / δ ^ (k + 4 ^ g), by positivity, fun v aux_sym_6589 hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (aux_sym_4350 g).2.2.2 γ v aux_sym_6589
  obtain ⟨s, hs1, aux_sym_4074⟩ := hs _ aux_sym_6589
  rw [← ((aux_sym_4079 g v).2 γ hd).2.1] at aux_sym_4074
  set t := sumDef_219 (sym (auxDef_2809 γ v)) with ht
  have aux_sym_9449 : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have aux_sym_7014 : aux_sym_1601 (auxDef_2809 γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [aux_eq_lem_569] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have aux_sym_619 := h2 _ hv' _ hX aux_sym_7014
  rw [← hact, inv_mul_cancel, (aux_sym_4350 g).2.2.1 v aux_sym_6589] at aux_sym_619
  have aux_sym_2634 := h3 v aux_sym_6589 ((|aux_sym_2246| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (aux_sym_619.mono aux_sym_6589 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self aux_sym_2246]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have h_step_49251 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have aux_sym_6603 : ‖s‖ ^ k * ‖F v‖ ≤ aux_sym_6164 * ((|aux_sym_2246| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (aux_sym_2634.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|aux_sym_2246| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← h_step_49251, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have h_step_14060 : δ ≤ ‖s‖ * ‖aux_sym_9136 M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [aux_sym_4074, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have h_step_36088 : ‖s‖ ^ 4 ^ g * ‖aux_sym_4076 M T (sym v)‖ ≤ |aux_sym_8862| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, aux_sym_4074, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [aux_sym_4076, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖aux_sym_4076 M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖aux_sym_4076 M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖aux_sym_9136 M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖aux_sym_4076 M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖aux_sym_9136 M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|aux_sym_8862| * Real.exp (-(δ * t))) * (aux_sym_6164 * ((|aux_sym_2246| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖aux_sym_9136 M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |aux_sym_8862| * (aux_sym_6164 * ((|aux_sym_2246| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖aux_sym_9136 M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t aux_sym_9449).trans (le_abs_self _)

theorem aux_lem_25930 : auxDef_11004 := by
  intro a2 aux_sym_4350 aux_sym_4079 aux_sym_1753 g M 𝒯 hL T hT k F hF h_step_25479
  obtain ⟨hstab, -, hfin, aux_sym_8036, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, h_step_23599, -, hB⟩ := hL
  have h_step_48792 : ∀ τ ∈ aux_sym_5808 g, aux_sym_1184 τ ∈ aux_sym_7103 g := fun τ h => by
    show sym _ ∈ aux_sym_5808 g
    rwa [(aux_sym_4350 g).1 τ h]
  have hinv : ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, ∀ s : ℂ, aux_sym_9136 M τ' = s • aux_sym_9136 M τ →
      aux_sym_4076 M T τ' * F (aux_sym_1184 τ') = s ^ (k + 4 ^ g) * (aux_sym_4076 M T τ * F (aux_sym_1184 τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : aux_sym_4076 M T τ' = s ^ 4 ^ g * aux_sym_4076 M T τ := by
      simp only [aux_sym_4076, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : aux_sym_4076 M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => aux_sym_8036 τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : auxDef_2809 γ (aux_sym_1184 τ) = aux_sym_1184 (aux_sym_47 γ.1 τ) := by rw [auxDef_2809, (aux_sym_4350 g).1 τ hτ]
    have h3 := h_step_25479 γ hγ _ (h_step_48792 τ hτ) s (by rwa [h2, (aux_sym_4350 g).1 _ hτ', (aux_sym_4350 g).1 τ hτ]) (by rwa [(aux_sym_4350 g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have h_step_34581 : ∀ T' : Finset (aux_sym_6119 g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => aux_sym_4076 M T' (of τ))
      {τ | of τ ∈ aux_sym_5808 g} := fun T' => by
    classical
    unfold aux_sym_4076
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.aux_sym_5811 a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (h_step_34581 T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => aux_sym_1184 (of τ)) τ
      (hF.1 _ (h_step_48792 _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C aux_sym_9176 hC using norm_le_of_complex_finset_lem aux_sym_4350 aux_sym_4079 aux_sym_1753 hM hc' hB hT k hF
  have : Fintype (aux_sym_5458 g ⧸ aux_sym_472 g M) := Fintype.ofFinite _
  refine ⟨∑ q : aux_sym_5458 g ⧸ aux_sym_472 g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
  have aux_sym_6589 := h_step_48792 τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (aux_sym_4350 g).2.2.2 h.1⁻¹ _ aux_sym_6589
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((aux_sym_4079 g _).2 γ ((aux_sym_4350 g).2.2.2 γ _ aux_sym_6589).1).2.1, (aux_sym_4350 g).1 τ hτ]
    exact aux_lem_7892 hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((aux_sym_472 g M).inv_mem h.2) τ hτ
  have h2 : sym (auxDef_2809 h.1⁻¹ (aux_sym_1184 τ)) = aux_sym_47 (h.1⁻¹).1 τ := by rw [((aux_sym_4079 g _).2 _ hd).2.1, (aux_sym_4350 g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [aux_eq_lem_569] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => C q.out) (fun q _ => aux_sym_9176 _) (Finset.mem_univ _))
    (by positivity))

end aux_sym_9078.aux_sym_5475
