import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Proofs.NumberField.NumberFieldMatrixLinearMapEq7

namespace aux_sym_4781.AuxNs5210

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem ne_zero_of_complex_lem_10 (h : AuxNs628 Ω) {k : ℝ} {F : auxDef_5114 n →
    ℂ} (hF : AuxNs4011 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨f, hf, e⟩ := hF
  have aux_sym_1305 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (ne_zero_of_complex_deriv_lem_4 hf aux_sym_1305).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, ne_zero_of_complex_lem_64, hP]

theorem aux_ne_zero_lem_1137 (h : AuxNs628 Ω) (a : auxDef_5114 n) :
    IsOpen {x | matrixComplexDef_110 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.aux_lem_17611.continuous_lem_6.comp (by fun_prop)) continuous_const

theorem aux_ne_zero_lem_807 (h : AuxNs628 Ω) (a : auxDef_5114 n) :
    Dense {x | matrixComplexDef_110 Ω (a + x) ≠ 0} :=
  (ne_zero_of_complex_lem_10 h h.aux_lem_17611
    h.aux_ne_zero_lem_116).preimage (Homeomorph.addLeft a).isOpenMap

theorem AuxNs628.aux_ne_zero_lem_59 (h : AuxNs628 Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : auxDef_5114 n) : auxDef_6720 m Ω a ≠ 0 := by
  intro aux_sym_6589
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, aux_sym_8753⟩ :=
    ((aux_ne_zero_lem_807 h y).inter_of_isOpen_left (aux_ne_zero_lem_807 h (-y))
    (aux_ne_zero_lem_1137 h y)).nonempty
  obtain ⟨e, he⟩ := complex_sum_exists_lem_5 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [aux_sym_6589, ← hy] at this
  have aux_sym_10939 : matrixComplexDef_110 Ω (y + -u) ≠ 0 := by
    rw [← aux_eq_lem_2197, show -(y + -u) = -y + u by abel]
    exact aux_sym_8753
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) aux_sym_10939) aux_sym_10939 this.symm

omit [Fintype n] in
theorem aux_eq_lem_3349 (i : n) :
    aux_sym_1429 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : auxDef_5114 n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [aux_sym_1429]
    · simp [aux_sym_1429, e]
  · simp [aux_sym_1429]

omit [Fintype n] in
theorem aux_eq_lem_9271 (i : n) :
    aux_sym_1429 (0, Pi.single i 1) = ((0, Pi.single i 1) : auxDef_5114 n) := by
  ext j
  · simp [aux_sym_1429]
  · by_cases e : j = i
    · subst e; simp [aux_sym_1429]
    · simp [aux_sym_1429, e]

theorem eq_zero_of_linear_map_lem_4 {N : auxDef_5114 n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (aux_sym_1429 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [aux_eq_lem_3349] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [aux_eq_lem_9271] using hN (0, Pi.single i 1)

theorem norm_eq_lem_19 (r : ℝ) : ‖complexExpDef_7 r‖ = 1 := by
  rw [complexExpDef_7, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eq_of_complex_lem_823 {r : ℝ} (h : complexExpDef_7 ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem complex_eq_lem_66 (h : AuxNs628 Ω) (a w : auxDef_5114 n) (l : (n →
    ℤ) × (n → ℤ)) :
    aux_decl_655 1 a (matrixComplexDef_110 Ω) (w + aux_sym_1429 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complexExpDef_7
      (-(auxDef_850 (aux_sym_1429 l) w : ℝ)) *
      complexExpDef_7 ((2 * auxDef_850 a (aux_sym_1429 l) : ℝ) : ℂ) * aux_decl_655 1 a
        (matrixComplexDef_110 Ω) w := by
  simp only [aux_decl_655, add_right_comm w (aux_sym_1429 l), complex_eq_lem_394 h]
  have e : complexExpDef_7 ((1 : ℝ) * auxDef_850 a (w + aux_sym_1429 l)) * complexExpDef_7
    (-(auxDef_850 (aux_sym_1429 l) (w + a) : ℝ)) =
      complexExpDef_7 (-(auxDef_850 (aux_sym_1429 l) w : ℝ)) * complexExpDef_7
        ((2 * auxDef_850 a (aux_sym_1429 l) : ℝ) : ℂ) * complexExpDef_7
        ((1 : ℝ) * auxDef_850 a w) := by
    rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
    congr 1
    rw [aux_eq_lem_2030, aux_eq_lem_2030, aux_eq_lem_7925 (aux_sym_1429 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * matrixComplexDef_110 Ω (w + a)) * e

omit [DecidableEq n] in
theorem aux_lem_23839 (a : auxDef_5114 n) {x y z w : auxDef_5114 n}
    (hs : x + y + z + w = 0) :
    aux_decl_655 1 a (matrixComplexDef_110 Ω) x * aux_decl_655 1 a (matrixComplexDef_110 Ω) y * aux_decl_655 1 a
      (matrixComplexDef_110 Ω) z * aux_decl_655 1 a (matrixComplexDef_110 Ω) w =
      matrixComplexDef_110 Ω (a + x) * matrixComplexDef_110 Ω (a + y) * matrixComplexDef_110 Ω (a + z) * matrixComplexDef_110 Ω (a + w) := by
  have e : complexExpDef_7 ((1 : ℝ) * auxDef_850 a x) * complexExpDef_7 ((1 : ℝ) * auxDef_850 a y) * complexExpDef_7
    ((1 : ℝ) * auxDef_850 a z) *
      complexExpDef_7 ((1 : ℝ) * auxDef_850 a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← aux_eq_lem_2030, ← aux_eq_lem_2030, ← aux_eq_lem_2030, hs, aux_eq_zero_lem_1142]
    simp [aux_eq_lem_15405]
  simp only [aux_decl_655, add_comm _ a]
  linear_combination (matrixComplexDef_110 Ω (a + x) * matrixComplexDef_110 Ω (a + y) * matrixComplexDef_110 Ω (a + z) * matrixComplexDef_110 Ω
    (a + w)) * e

theorem AuxNs628.eq_of_complex_lem_28 (h : AuxNs628 Ω)
    {a a' : auxDef_5114 n} {c : ℂ} (k : auxDef_6720 2 Ω a = c • auxDef_6720 2 Ω a') :
    ∃ l, a = a' + aux_sym_1429 l := by
  classical
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.aux_ne_zero_lem_59 even_two two_ne_zero a (by simpa using k)
  set F := aux_decl_655 1 a (matrixComplexDef_110 Ω) with hF
  set G := aux_decl_655 1 a' (matrixComplexDef_110 Ω) with hG
  set S : Set (auxDef_5114 n) :=
    {x | matrixComplexDef_110 Ω (a + x) ≠ 0} ∩ {x | matrixComplexDef_110 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (aux_ne_zero_lem_1137 h a).inter (aux_ne_zero_lem_1137 h a')
  have hd : Dense S :=
    (aux_ne_zero_lem_807 h a).inter_of_isOpen_left (aux_ne_zero_lem_807 h a')
    (aux_ne_zero_lem_1137 h a)
  have aux_sym_849 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (ne_zero_of_complex_lem_64 _) (by rw [add_comm]; exact hx.1)
  have aux_sym_4746 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (ne_zero_of_complex_lem_64 _) (by rw [add_comm]; exact hx.2)
  let r : auxDef_5114 n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (aux_sym_849 x hx) (aux_sym_4746 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    aux_eq_lem_8953 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := complex_sum_exists_lem_5 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← aux_lem_23839 _ hs] at e1 e2
    have aux_sym_7858 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := aux_sym_4746 x hx
    have := aux_sym_4746 y hy
    have := aux_sym_4746 z hz
    have := aux_sym_4746 w hw
    field_simp
    linear_combination aux_sym_7858)
  let X : auxDef_5114 n → ℂ := fun x => χ x
  have aux_sym_2679 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have aux_sym_7814 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have aux_sym_6671 : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have aux_sym_8729 : X 0 = 1 := by
    have := aux_sym_7814 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (aux_sym_2679 0)
  obtain ⟨f, hf, aux_sym_2110⟩ := h.aux_lem_17611.aux_decl_655 h a
  obtain ⟨g, hg, eg⟩ := h.aux_lem_17611.aux_decl_655 h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have aux_sym_6713 : g (P w) ≠ 0 := by
      have := aux_sym_4746 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv aux_sym_6713)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [aux_sym_6671 _ hz, hF, hG, aux_sym_2110, eg, mul_div_mul_left _ _ (ne_zero_of_complex_lem_64 _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← aux_sym_7814, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have h_step_37953 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have aux_sym_1614 : ∀ l,
    X (aux_sym_1429 l) = complexExpDef_7 ((2 * auxDef_850 (a - a') (aux_sym_1429 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, aux_sym_8753⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (aux_sym_1429 l)).isOpenMap) ho).nonempty
    have e1 := aux_sym_6671 _ aux_sym_8753
    simp only [Homeomorph.coe_addRight] at e1
    rw [aux_sym_7814, aux_sym_6671 _ u1, hF, hG, complex_eq_lem_66 h, complex_eq_lem_66 h,
      ← hF, ← hG] at e1
    have e2 : complexExpDef_7 ((2 * auxDef_850 a (aux_sym_1429 l) : ℝ) : ℂ) =
        complexExpDef_7 ((2 * auxDef_850 (a - a') (aux_sym_1429 l) : ℝ) : ℂ) * complexExpDef_7
          ((2 * auxDef_850 a' (aux_sym_1429 l) : ℝ) : ℂ) := by
      rw [← eq_of_complex_lem_1045, ← ofReal_add, ← mul_add, ← aux_eq_lem_12721, sub_add_cancel]
    rw [e2] at e1
    have := aux_sym_849 u u1
    have := aux_sym_4746 u u1
    have := C.ne_zero
    have := ne_zero_of_complex_lem_64 (-(auxDef_850 (aux_sym_1429 l) u : ℝ))
    have := ne_zero_of_complex_lem_64 ((2 * auxDef_850 a' (aux_sym_1429 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : auxDef_5114 n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [aux_sym_7814, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (aux_sym_2679 x)) (norm_ne_zero_iff.2 (aux_sym_2679 y))]
  have AuxStruct65 : Continuous N := h_step_37953.norm.log fun x => norm_ne_zero_iff.2 (aux_sym_2679 x)
  have aux_sym_3759 := eq_zero_of_linear_map_lem_4 (N := (N.toRealLinearMap AuxStruct65 : auxDef_5114 n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (aux_sym_1429 l)‖ = 0
    rw [aux_sym_1614, norm_eq_lem_19, Real.log_one]
  have aux_sym_3095 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun aux_sym_3759 x
    rw [← Real.exp_log (norm_pos_iff.2 (aux_sym_2679 x)), this, Real.exp_zero]
  have h_step_11141 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [aux_sym_3095])) (P x) (P 0)
    simpa [aux_sym_8729] using this
  have I : ∀ l, ∃ k : ℤ, auxDef_850 (a - a') (aux_sym_1429 l) = k :=
    fun l => eq_of_complex_lem_823 (by rw [← aux_sym_1614, h_step_11141])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [aux_eq_lem_9271] at this
    simp [auxDef_850] at this
    simp only [aux_sym_1429, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [aux_eq_lem_3349] at this
    simp [auxDef_850] at this
    simp only [aux_sym_1429, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem complex_lem_260 (h : AuxNs628 Ω) :
    AnalyticOnNhd ℂ (matrixComplexSumDef_18 Ω) Set.univ :=
  complex_of_matrix_deriv_lem (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem complex_sum_exists_lem_8 (h : AuxNs628 Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : auxDef_246 n 2 → ℂ, ∀ z, ∑ i, e i * matrixComplexDef_132 2 Ω z i =
      matrixComplexSumDef_18 Ω (z + a) * matrixComplexSumDef_18 Ω (z + b) * matrixComplexSumDef_18 Ω (z + c) * matrixComplexSumDef_18 Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := complex_sum_exists_lem_5 h even_two two_ne_zero hs'
  set K := complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ P a + complexDef_592 b.1 ⬝ᵥ P b + complexDef_592 c.1 ⬝ᵥ P c +
    complexDef_592 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := ne_zero_of_complex_lem_64 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.aux_eq_lem_5758, matrixComplexDef_110, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    aux_eq_lem_15005] at e1
  have e2 : complexExpDef_7 ((complexDef_592 x.1 + complexDef_592 a.1) ⬝ᵥ (P x + P a)) * complexExpDef_7
    ((complexDef_592 x.1 + complexDef_592 b.1) ⬝ᵥ (P x + P b)) *
      complexExpDef_7 ((complexDef_592 x.1 + complexDef_592 c.1) ⬝ᵥ (P x + P c)) * complexExpDef_7
        ((complexDef_592 x.1 + complexDef_592 d.1) ⬝ᵥ (P x + P d)) =
      complexExpDef_7 (2 ^ 2 * (complexDef_592 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
    congr 1
    have s1 : complexDef_592 x.1 ⬝ᵥ P a + complexDef_592 x.1 ⬝ᵥ P b + complexDef_592 x.1 ⬝ᵥ P c +
      complexDef_592 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : complexDef_592 a.1 ⬝ᵥ P x + complexDef_592 b.1 ⬝ᵥ P x + complexDef_592 c.1 ⬝ᵥ P x +
      complexDef_592 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← aux_eq_lem_15005,
        ← aux_eq_lem_15005,
        ← aux_eq_lem_15005, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [complexDef_592, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have aux_sym_5432 := ne_zero_of_complex_lem_64 (2 ^ 2 * (complexDef_592 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero aux_sym_5432 K0)
  have aux_sym_7858 : complexExpDef_7 (2 ^ 2 * (complexDef_592 x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * matrixComplexDef_132 2 Ω (P x) i =
      ∑ i, e i * (complexExpDef_7 (2 ^ 2 * (complexDef_592 x.1 ⬝ᵥ P x)) * matrixComplexDef_132 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [aux_sym_7858, e1, ← e2]
  ring

theorem complex_ne_zero_lem_70 (h : AuxNs628 Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    matrixComplexSumDef_18 Ω (z + matrixComplexDef_131 Ω (aux_sym_1429 l)) = κ * complexExpDef_7
      (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ z)) * matrixComplexSumDef_18 Ω z := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complexExpDef_7 (-(complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ P
    (aux_sym_1429 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (ne_zero_of_complex_lem_64 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := complex_eq_lem_394 h l x
  generalize aux_sym_1429 l = y at e1 ⊢
  simp only [matrixComplexDef_110, ← hP, map_add, Prod.fst_add, aux_eq_lem_15005] at e1
  have s : complexDef_592 x.1 ⬝ᵥ P y = complexDef_592 y.1 ⬝ᵥ P x - (auxDef_850 y x : ℝ) := by
    have : complexDef_592 x.1 ⬝ᵥ Ω *ᵥ complexDef_592 y.1 = complexDef_592 y.1 ⬝ᵥ Ω *ᵥ complexDef_592
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, complexDef_592 u ⬝ᵥ complexDef_592 v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [complexDef_592, dotProduct]
    simp only [hP, matrixComplexDef_131, dotProduct_add, this, c1, auxDef_850]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : complexExpDef_7 ((complexDef_592 x.1 + complexDef_592 y.1) ⬝ᵥ (P x + P y)) * complexExpDef_7
    (-(complexDef_592 y.1 ⬝ᵥ P y)) *
      complexExpDef_7 (-2 * (complexDef_592 y.1 ⬝ᵥ P x)) = complexExpDef_7 (-(auxDef_850 y x : ℝ)) * complexExpDef_7
        (complexDef_592 x.1 ⬝ᵥ P x) := by
    rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (ne_zero_of_complex_lem_64 ((complexDef_592 x.1 + complexDef_592 y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * matrixComplexSumDef_18 Ω (P x)) * e2

omit [DecidableEq n] in
theorem complex_deriv_of_norm_lem {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem AuxNs628.eq_zero_of_complex_deriv_lem_20 (h : AuxNs628 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (matrixComplexDef_132 2 Ω) z t = c • matrixComplexDef_132 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have aux_sym_5420 := complex_lem_260 h
  have h_step_53478 : Differentiable ℂ (matrixComplexSumDef_18 Ω) := differentiableOn_univ.1 aux_sym_5420.differentiableOn
  have aux_sym_3308 : Differentiable ℂ (matrixComplexDef_132 2 Ω) := differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_3 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (matrixComplexSumDef_18 Ω) w t
  have aux_sym_6630 : Differentiable ℂ D :=
    (differentiableOn_univ.1 aux_sym_5420.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have aux_sym_517 : matrixComplexSumDef_18 Ω ≠ 0 :=
    fun e => h.aux_ne_zero_lem_116 (funext fun a => by simp [matrixComplexDef_110, e])
  have hd := ne_zero_of_complex_deriv_lem_4 h_step_53478 aux_sym_517
  have ho : IsOpen {w | matrixComplexSumDef_18 Ω w ≠ 0} := isOpen_ne_fun h_step_53478.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := aux_eq_lem_8953 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / matrixComplexSumDef_18 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      complex_sum_exists_lem_8 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((complex_deriv_of_norm_lem h_step_53478 z (x - z) t).fun_mul (complex_deriv_of_norm_lem h_step_53478 z
      (y - z) t)).fun_mul
      (complex_deriv_of_norm_lem h_step_53478 z (u - z) t)).fun_mul (complex_deriv_of_norm_lem h_step_53478 z (w - z) t)
    have aux_sym_1247 := complex_deriv_of_norm_lem aux_sym_3308 z 0 t
    simp only [add_zero, k] at aux_sym_1247
    have aux_sym_2187 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 aux_sym_1247 i).const_mul (e i)
    simp only [he] at aux_sym_2187
    have aux_sym_3490 := l1.unique aux_sym_2187
    have aux_sym_10256 : ∑ i, e i * (c • matrixComplexDef_132 2 Ω z) i = c * ∑ i,
      e i * matrixComplexDef_132 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [aux_sym_10256, he] at aux_sym_3490
    simp only [zero_smul, add_zero, add_sub_cancel] at aux_sym_3490
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : matrixComplexSumDef_18 Ω x ≠ 0 := hx
    have hy' : matrixComplexSumDef_18 Ω y ≠ 0 := hy
    have hu' : matrixComplexSumDef_18 Ω u ≠ 0 := hu
    have hw' : matrixComplexSumDef_18 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination aux_sym_3490)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have aux_sym_7322 : ∀ w, matrixComplexSumDef_18 Ω w ≠ 0 → N w = D w / matrixComplexSumDef_18 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (matrixComplexSumDef_18 Ω w)⁻¹ - C.toAdd) w :=
      ((aux_sym_6630 _).mul ((h_step_53478 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [aux_sym_7322 x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have aux_sym_1420 : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have aux_sym_7762 : ∀ l, N (matrixComplexDef_131 Ω (aux_sym_1429 l)) = Real.pi * I *
    (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_step_15108, hκ⟩ := complex_ne_zero_lem_70 h l
    have l1 := complex_deriv_of_norm_lem h_step_53478 w (matrixComplexDef_131 Ω (aux_sym_1429 l)) t
    have aux_sym_1247 := complex_deriv_of_norm_lem h_step_53478 w 0 t
    simp only [add_zero] at aux_sym_1247
    have aux_sym_2187 : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ t)).const_add
        (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have aux_sym_3490 := (aux_sym_2187.cexp.const_mul κ).fun_mul aux_sym_1247
    simp only [hκ, complexExpDef_7] at l1
    have aux_sym_10256 := l1.unique aux_sym_3490
    simp only [zero_smul, add_zero] at aux_sym_10256
    have hw' : matrixComplexSumDef_18 Ω w ≠ 0 := hw
    have aux_sym_5848 : matrixComplexSumDef_18 Ω (w + matrixComplexDef_131 Ω (aux_sym_1429 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_step_15108 (ne_zero_of_complex_lem_64 _)) hw'
    have e1 := aux_sym_7322 _ aux_sym_5848
    rw [map_add, aux_sym_7322 _ hw', hκ] at e1
    simp only [D, aux_sym_10256, complexExpDef_7] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_step_43083 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := aux_sym_7762 (0, Pi.single i 1)
    have e : matrixComplexDef_131 Ω (aux_sym_1429 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [aux_eq_lem_9271]
      funext j
      by_cases e : j = i
      · subst e; simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct]
      · simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct, e]
    rw [e, aux_sym_1420, aux_eq_lem_9271] at this
    simpa [complexDef_592, dotProduct] using this
  funext i
  have := aux_sym_7762 (Pi.single i 1, 0)
  rw [aux_sym_1420, h_step_43083, aux_eq_lem_3349] at this
  have e : complexDef_592 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : complexDef_592 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [complexDef_592]
      · simp [complexDef_592, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end aux_sym_4781.AuxNs5210
