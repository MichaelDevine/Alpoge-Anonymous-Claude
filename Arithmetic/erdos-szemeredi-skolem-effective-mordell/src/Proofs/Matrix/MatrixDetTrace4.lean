import Proofs.Matrix.MatrixDetComplexEq14

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M} {γ : AuxNs4456 (Fin g)}

theorem aux_lem_26947 (b : aux_sym_6119 (Fin g) N) : AuxNs56 N (aux_sym_283 b) (0 : V (Fin g)) := by
  simpa using aux_lem_21876 (0 : V (Fin g)) b

theorem AuxNs4456.norm_eq_of_option_lem (γ : AuxNs4456 (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.auxDef_10582 Ω a j‖ = ‖aux_sym_3864 Ω (γ.map a) j‖ := by
  rw [AuxNs4456.auxDef_10582, norm_mul, γ.aux_sym_9126, one_mul]

theorem norm_of_option_lem_3 (I : Option (Fin g) → aux_sym_6119 (Fin g) N) (b : aux_sym_6119 (Fin g) M) :
    ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖aux_decl_280 Ω fun i => γ.map (a + aux_sym_283 (I i))‖) ^ aux_sym_2368 g * ‖γ.auxDef_10582 Ω (aux_sym_283 b) none‖ := by
  have e : (of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω (a + aux_sym_283 (I i)) j) =
      of fun i j => (ex (sym (aux_sym_283 (I i)) a) * γ.phase (a + aux_sym_283 (I i))) * aux_sym_3864 Ω (γ.map (a + aux_sym_283 (I i))) j := by
    ext i j
    simp only [of_apply, AuxNs4456.auxDef_10582, mul_assoc]
  have p : ‖∏ i, ex (sym (aux_sym_283 (I i)) a) * γ.phase (a + aux_sym_283 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_eq_lem_121, γ.aux_sym_9126, one_mul]
  simp only [aux_sym_104]
  rw [e, det_prod_eq_of_matrix_lem_5, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem AuxNs4456.norm_option_eq_lem (hP : matrixComplexDef_175) (γ : AuxNs4456 (Fin g)) (hN : N ≠ 0) (h_step_54887 : aux_sym_4990 Ω) (a : V (Fin g))
    (I : Option (Fin g) → aux_sym_6119 (Fin g) N) : ∃ J : Option (Fin g) → aux_sym_6119 (Fin g) N,
      ‖aux_decl_280 Ω fun i => γ.map (a + aux_sym_283 (J i))‖ = ‖aux_decl_280 Ω fun i => γ.map a + aux_sym_283 (I i)‖ := by
  choose J aux_sym_5952 using fun i => γ.aux_lem_27891 a hN (I i)
  exact ⟨J, norm_eq_of_option_lem_3 hP h_step_54887 aux_sym_5952⟩

theorem deriv_exists_of_complex_lem {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem AuxNs5445.aux_ne_zero_lem_1167 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (hC : matrixComplexDef_169) (h : AuxNs5445 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_step_54887 : aux_sym_4990 Ω) : aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.option_ne_zero_lem_2 hP hA hN₀ h_step_54887 (γ.map a)
  obtain ⟨J, aux_sym_5952⟩ := γ.norm_option_eq_lem hP hN₀ h_step_54887 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_step_54887 0
  obtain ⟨b, hb⟩ := γ.aux_exists_lem_553 hM h₂ (hq.aux_sym_339 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.complex_norm_eq_lem_9 hP
  intro e
  have e' : ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_of_option_lem_3, aux_sym_5952, γ.norm_eq_of_option_lem, hj Ω h_step_54887, norm_mul, hη, one_mul, (hP g Ω h_step_54887 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem AuxNs5445.aux_le_lem_5584 (hP : matrixComplexDef_175) (hB : auxDef_6611) (h : AuxNs5445 N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : AuxNs1392 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr‖ ≤ ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_18648
  set A : ℝ := δ * ((M ^ g * c) ^ aux_sym_2368 g * (1 / 2)) with h_step_53407
  set K : ℝ := (C * B ^ (Fintype.card (aux_sym_6119 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * aux_sym_2368 g + 1) with h_step_23840
  have h_step_52482 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_step_51935 : 0 < A := by positivity
  have hu : 0 < 4 * t - aux_sym_2368 g * s := by
    simp only [aux_sym_2368, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - aux_sym_2368 g * s), fun Ω h_step_54887 b hb => ?_⟩
  have hS := h.aux_sym_5808 Ω h_step_54887
  obtain ⟨hW, q, hq, hT⟩ := hd Ω h_step_54887
  set T := Ω.trace.im
  have aux_sym_6739 : AuxNs734 (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.fld_801 Ω h_step_54887 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have aux_sym_10077 : ∀ x, ‖γ.auxDef_10582 Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_eq_of_option_lem]
    exact hB g R Ω hR aux_sym_6739 _ _
  have low : A * Real.exp (-(aux_sym_2368 g * s) * T) ≤ δ * ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, aux_sym_5952⟩ := γ.norm_option_eq_lem hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.norm_le_lem_155 hP hM h₂ hN h_step_54887 γ
    have e : A * Real.exp (-(aux_sym_2368 g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ aux_sym_2368 g * (1 / 2)) := by
      rw [show -(aux_sym_2368 g * s) * T = aux_sym_2368 g * (-s * T) by ring, Real.exp_nat_mul, h_step_53407]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_of_option_lem_3, aux_sym_5952]
    gcongr
  have up : ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : AuxNs56 4 (γ.map.symm q) 0 := by
      rw [← γ.fld_2461, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.aux_sym_339 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.fld_2461, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.auxDef_10582 Ω (aux_sym_283 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_eq_of_option_lem, (hP g Ω hS _).1]
      exact hT _ hc₀
    have aux_sym_5108 : ∏ c ∈ Finset.univ.erase c₀, ‖γ.auxDef_10582 Ω (aux_sym_283 (χ c)) none‖ ≤ B ^ (Fintype.card (aux_sym_6119 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => aux_sym_10077 _
    have all : ‖∏ c, γ.auxDef_10582 Ω (aux_sym_283 (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (aux_sym_6119 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small aux_sym_5108 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (aux_sym_6119 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * aux_sym_2368 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_step_23840]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [aux_sym_104]
    rw [norm_mul, norm_pow, norm_pow]
    have := aux_sym_10077 (aux_sym_283 b)
    gcongr
  have key : A * Real.exp ((4 * t - aux_sym_2368 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - aux_sym_2368 g * s) * T = -(aux_sym_2368 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_step_51935]
  have := Real.add_one_le_exp ((4 * t - aux_sym_2368 g * s) * T)
  nlinarith

theorem AuxNs5445.eq_zero_of_complex_deriv_lem_16 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (h_step_54887 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (aux_sym_5944 : Z.IsSymm)
    (aux_sym_3679 : ∀ᶠ t : ℂ in nhds 0, aux_sym_4990 (Ω + t • Z))
    (diff : ∀ b : aux_sym_6119 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => aux_sym_4578 (Ω + t • Z) (aux_sym_283 b)) 0)
    (ne : aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => aux_sym_104 N M a χ (γ.auxDef_10582 (Ω + t • Z)) (.inr (.inr l)))
      (c * aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, aux_sym_8036⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.auxDef_10582 (Ω + t • Z) (aux_sym_283 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.aux_eq_lem_1766 hP hM h₂ (aux_lem_26947 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_3679] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := deriv_exists_of_complex_lem (c := c) (b₀ := b₀)
    (f := fun (b : aux_sym_6119 (Fin g) M) (t : ℂ) => γ.auxDef_10582 (Ω + t • Z) (aux_sym_283 b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 (Ω + t • Z) (a + aux_sym_283 (I i)) j).det) ^
      aux_sym_2368 g)
    (fun b => by simpa only [aux_sym_104, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [aux_sym_104, zero_smul, add_zero, Function.comp, Pi.zero_apply] using aux_sym_8036)
  refine h.complex_fld_17 Ω h_step_54887 c' Z aux_sym_5944 fun b => ?_
  obtain ⟨b', hb'⟩ := γ.aux_exists_lem_553 hM h₂ ((aux_lem_26947 b).aux_sym_339 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.complex_norm_eq_lem_9 hP
  have hu : γ.phase (aux_sym_283 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.aux_sym_9126, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', aux_sym_4990 Ω' → aux_sym_4578 Ω' (aux_sym_283 b) = (γ.phase (aux_sym_283 b') * η)⁻¹ * γ.auxDef_10582 Ω' (aux_sym_283 b') none := fun Ω' h' => by
    rw [AuxNs4456.auxDef_10582, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (aux_sym_283 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => aux_sym_4578 (Ω + t • Z) (aux_sym_283 b)) (by
      filter_upwards [aux_sym_3679] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.aux_sym_5808 Ω h_step_54887), zero_smul, add_zero]
  ring

end AuxNs4304
