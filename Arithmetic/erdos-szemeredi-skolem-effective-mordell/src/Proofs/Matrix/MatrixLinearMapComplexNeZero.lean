import Proofs.Matrix.MatrixSubmoduleLinearMapEq9
import Proofs.Matrix.MatrixLinearMapComplexEq

namespace AuxNs2092.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem ne_zero_of_complex_lem_32 (h : aux_sym_4990 Ω) {k : ℝ} {F : V n → ℂ} (hF : aux_sym_8435 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨f, hf, e⟩ := hF
  have aux_sym_1305 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (ne_zero_of_complex_deriv_lem_3 hf aux_sym_1305).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, ne_zero_of_complex_lem_36, hP]

theorem aux_ne_zero_lem_385 (h : aux_sym_4990 Ω) (a : V n) : IsOpen {x | aux_sym_4578 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.aux_sym_5811.continuous_lem_6.comp (by fun_prop)) continuous_const

theorem aux_ne_zero_lem_485 (h : aux_sym_4990 Ω) (a : V n) : Dense {x | aux_sym_4578 Ω (a + x) ≠ 0} :=
  (ne_zero_of_complex_lem_32 h h.aux_sym_5811 h.aux_ne_zero_lem_255).preimage (Homeomorph.addLeft a).isOpenMap

theorem aux_sym_4990.aux_ne_zero_lem_1108 (h : aux_sym_4990 Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : aux_sym_317 m Ω a ≠ 0 := by
  intro aux_sym_6589
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, aux_sym_8753⟩ := ((aux_ne_zero_lem_485 h y).inter_of_isOpen_left (aux_ne_zero_lem_485 h (-y))
    (aux_ne_zero_lem_385 h y)).nonempty
  obtain ⟨e, he⟩ := complex_sum_exists_lem_7 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [aux_sym_6589, ← hy] at this
  have aux_sym_10939 : aux_sym_4578 Ω (y + -u) ≠ 0 := by
    rw [← aux_eq_lem_15567, show -(y + -u) = -y + u by abel]
    exact aux_sym_8753
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) aux_sym_10939) aux_sym_10939 this.symm

omit [Fintype n] in
theorem aux_eq_lem_1092 (i : n) : aux_sym_5846 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [aux_sym_5846]
    · simp [aux_sym_5846, e]
  · simp [aux_sym_5846]

omit [Fintype n] in
theorem aux_eq_lem_9316 (i : n) : aux_sym_5846 (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [aux_sym_5846]
  · by_cases e : j = i
    · subst e; simp [aux_sym_5846]
    · simp [aux_sym_5846, e]

theorem eq_zero_of_linear_map_lem {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (aux_sym_5846 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [aux_eq_lem_1092] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [aux_eq_lem_9316] using hN (0, Pi.single i 1)

theorem norm_eq_lem_80 (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eq_of_complex_lem_481 {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem complex_eq_lem_250 (h : aux_sym_4990 Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    aux_sym_79 1 a (aux_sym_4578 Ω) (w + aux_sym_5846 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (aux_sym_5846 l) w : ℝ)) *
      ex ((2 * sym a (aux_sym_5846 l) : ℝ) : ℂ) * aux_sym_79 1 a (aux_sym_4578 Ω) w := by
  simp only [aux_sym_79, add_right_comm w (aux_sym_5846 l), complex_eq_lem_355 h]
  have e : ex ((1 : ℝ) * sym a (w + aux_sym_5846 l)) * ex (-(sym (aux_sym_5846 l) (w + a) : ℝ)) =
      ex (-(sym (aux_sym_5846 l) w : ℝ)) * ex ((2 * sym a (aux_sym_5846 l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391]
    congr 1
    rw [aux_eq_lem_7122, aux_eq_lem_7122, aux_eq_lem_13779 (aux_sym_5846 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * aux_sym_4578 Ω (w + a)) * e

omit [DecidableEq n] in
theorem aux_lem_10604 (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    aux_sym_79 1 a (aux_sym_4578 Ω) x * aux_sym_79 1 a (aux_sym_4578 Ω) y * aux_sym_79 1 a (aux_sym_4578 Ω) z * aux_sym_79 1 a (aux_sym_4578 Ω) w =
      aux_sym_4578 Ω (a + x) * aux_sym_4578 Ω (a + y) * aux_sym_4578 Ω (a + z) * aux_sym_4578 Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← aux_eq_lem_7122, ← aux_eq_lem_7122, ← aux_eq_lem_7122, hs, aux_eq_zero_lem_719]
    simp [aux_eq_lem_2972]
  simp only [aux_sym_79, add_comm _ a]
  linear_combination (aux_sym_4578 Ω (a + x) * aux_sym_4578 Ω (a + y) * aux_sym_4578 Ω (a + z) * aux_sym_4578 Ω (a + w)) * e

theorem aux_sym_4990.aux_lem_494 (h : aux_sym_4990 Ω) {a a' : V n} {c : ℂ} (k : aux_sym_317 2 Ω a = c • aux_sym_317 2 Ω a') :
    ∃ l, a = a' + aux_sym_5846 l := by
  classical
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.aux_ne_zero_lem_1108 even_two two_ne_zero a (by simpa using k)
  set F := aux_sym_79 1 a (aux_sym_4578 Ω) with hF
  set G := aux_sym_79 1 a' (aux_sym_4578 Ω) with hG
  set S : Set (V n) := {x | aux_sym_4578 Ω (a + x) ≠ 0} ∩ {x | aux_sym_4578 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (aux_ne_zero_lem_385 h a).inter (aux_ne_zero_lem_385 h a')
  have hd : Dense S := (aux_ne_zero_lem_485 h a).inter_of_isOpen_left (aux_ne_zero_lem_485 h a')
    (aux_ne_zero_lem_385 h a)
  have aux_sym_849 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (ne_zero_of_complex_lem_36 _) (by rw [add_comm]; exact hx.1)
  have aux_sym_4746 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (ne_zero_of_complex_lem_36 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (aux_sym_849 x hx) (aux_sym_4746 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := aux_eq_lem_14150 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := complex_sum_exists_lem_7 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← aux_lem_10604 _ hs] at e1 e2
    have aux_sym_7858 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := aux_sym_4746 x hx
    have := aux_sym_4746 y hy
    have := aux_sym_4746 z hz
    have := aux_sym_4746 w hw
    field_simp
    linear_combination aux_sym_7858)
  let X : V n → ℂ := fun x => χ x
  have aux_sym_2679 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have aux_sym_7814 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have aux_sym_6671 : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have aux_sym_8729 : X 0 = 1 := by
    have := aux_sym_7814 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (aux_sym_2679 0)
  obtain ⟨f, hf, aux_sym_2110⟩ := h.aux_sym_5811.aux_sym_79 h a
  obtain ⟨g, hg, eg⟩ := h.aux_sym_5811.aux_sym_79 h a'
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
    rw [aux_sym_6671 _ hz, hF, hG, aux_sym_2110, eg, mul_div_mul_left _ _ (ne_zero_of_complex_lem_36 _), ← hP, P.apply_symm_apply,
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
  have aux_sym_1614 : ∀ l, X (aux_sym_5846 l) = ex ((2 * sym (a - a') (aux_sym_5846 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, aux_sym_8753⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (aux_sym_5846 l)).isOpenMap) ho).nonempty
    have e1 := aux_sym_6671 _ aux_sym_8753
    simp only [Homeomorph.coe_addRight] at e1
    rw [aux_sym_7814, aux_sym_6671 _ u1, hF, hG, complex_eq_lem_250 h, complex_eq_lem_250 h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (aux_sym_5846 l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (aux_sym_5846 l) : ℝ) : ℂ) * ex ((2 * sym a' (aux_sym_5846 l) : ℝ) : ℂ) := by
      rw [← eq_of_complex_lem_391, ← ofReal_add, ← mul_add, ← aux_eq_lem_2082, sub_add_cancel]
    rw [e2] at e1
    have := aux_sym_849 u u1
    have := aux_sym_4746 u u1
    have := C.ne_zero
    have := ne_zero_of_complex_lem_36 (-(sym (aux_sym_5846 l) u : ℝ))
    have := ne_zero_of_complex_lem_36 ((2 * sym a' (aux_sym_5846 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [aux_sym_7814, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (aux_sym_2679 x)) (norm_ne_zero_iff.2 (aux_sym_2679 y))]
  have AuxStruct65 : Continuous N := h_step_37953.norm.log fun x => norm_ne_zero_iff.2 (aux_sym_2679 x)
  have aux_sym_3759 := eq_zero_of_linear_map_lem (N := (N.toRealLinearMap AuxStruct65 : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (aux_sym_5846 l)‖ = 0
    rw [aux_sym_1614, norm_eq_lem_80, Real.log_one]
  have aux_sym_3095 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun aux_sym_3759 x
    rw [← Real.exp_log (norm_pos_iff.2 (aux_sym_2679 x)), this, Real.exp_zero]
  have h_step_11141 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [aux_sym_3095])) (P x) (P 0)
    simpa [aux_sym_8729] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (aux_sym_5846 l) = k := fun l => eq_of_complex_lem_481 (by rw [← aux_sym_1614, h_step_11141])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [aux_eq_lem_9316] at this
    simp [sym] at this
    simp only [aux_sym_5846, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [aux_eq_lem_1092] at this
    simp [sym] at this
    simp only [aux_sym_5846, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_15126 (a b : n → ℝ) : aux_sym_822 (a + b) = aux_sym_822 a + aux_sym_822 b := by
  funext i; simp [aux_sym_822]

theorem complex_lem_193 (h : aux_sym_4990 Ω) : AnalyticOnNhd ℂ (aux_sym_153 Ω) Set.univ :=
  complex_of_matrix_deriv_lem_4 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem complex_sum_exists_lem_9 (h : aux_sym_4990 Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : aux_sym_6119 n 2 → ℂ, ∀ z, ∑ i, e i * aux_sym_7047 2 Ω z i =
      aux_sym_153 Ω (z + a) * aux_sym_153 Ω (z + b) * aux_sym_153 Ω (z + c) * aux_sym_153 Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := complex_sum_exists_lem_7 h even_two two_ne_zero hs'
  set K := ex (aux_sym_822 a.1 ⬝ᵥ P a + aux_sym_822 b.1 ⬝ᵥ P b + aux_sym_822 c.1 ⬝ᵥ P c + aux_sym_822 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := ne_zero_of_complex_lem_36 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.aux_eq_lem_3278, aux_sym_4578, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    aux_eq_lem_15126] at e1
  have e2 : ex ((aux_sym_822 x.1 + aux_sym_822 a.1) ⬝ᵥ (P x + P a)) * ex ((aux_sym_822 x.1 + aux_sym_822 b.1) ⬝ᵥ (P x + P b)) *
      ex ((aux_sym_822 x.1 + aux_sym_822 c.1) ⬝ᵥ (P x + P c)) * ex ((aux_sym_822 x.1 + aux_sym_822 d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (aux_sym_822 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391]
    congr 1
    have s1 : aux_sym_822 x.1 ⬝ᵥ P a + aux_sym_822 x.1 ⬝ᵥ P b + aux_sym_822 x.1 ⬝ᵥ P c + aux_sym_822 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : aux_sym_822 a.1 ⬝ᵥ P x + aux_sym_822 b.1 ⬝ᵥ P x + aux_sym_822 c.1 ⬝ᵥ P x + aux_sym_822 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← aux_eq_lem_15126, ← aux_eq_lem_15126,
        ← aux_eq_lem_15126, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [aux_sym_822, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have aux_sym_5432 := ne_zero_of_complex_lem_36 (2 ^ 2 * (aux_sym_822 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero aux_sym_5432 K0)
  have aux_sym_7858 : ex (2 ^ 2 * (aux_sym_822 x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * aux_sym_7047 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (aux_sym_822 x.1 ⬝ᵥ P x)) * aux_sym_7047 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [aux_sym_7858, e1, ← e2]
  ring

theorem complex_ne_zero_lem_71 (h : aux_sym_4990 Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    aux_sym_153 Ω (z + aux_sym_5201 Ω (aux_sym_5846 l)) = κ * ex (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ z)) * aux_sym_153 Ω z := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ P (aux_sym_5846 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (ne_zero_of_complex_lem_36 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := complex_eq_lem_355 h l x
  generalize aux_sym_5846 l = y at e1 ⊢
  simp only [aux_sym_4578, ← hP, map_add, Prod.fst_add, aux_eq_lem_15126] at e1
  have s : aux_sym_822 x.1 ⬝ᵥ P y = aux_sym_822 y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : aux_sym_822 x.1 ⬝ᵥ Ω *ᵥ aux_sym_822 y.1 = aux_sym_822 y.1 ⬝ᵥ Ω *ᵥ aux_sym_822 x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, aux_sym_822 u ⬝ᵥ aux_sym_822 v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [aux_sym_822, dotProduct]
    simp only [hP, aux_sym_5201, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((aux_sym_822 x.1 + aux_sym_822 y.1) ⬝ᵥ (P x + P y)) * ex (-(aux_sym_822 y.1 ⬝ᵥ P y)) *
      ex (-2 * (aux_sym_822 y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (aux_sym_822 x.1 ⬝ᵥ P x) := by
    rw [← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (ne_zero_of_complex_lem_36 ((aux_sym_822 x.1 + aux_sym_822 y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * aux_sym_153 Ω (P x)) * e2

omit [DecidableEq n] in
theorem complex_deriv_of_norm_lem_13 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem aux_sym_4990.eq_zero_of_complex_deriv_lem_17 (h : aux_sym_4990 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (aux_sym_7047 2 Ω) z t = c • aux_sym_7047 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have aux_sym_5420 := complex_lem_193 h
  have h_step_53478 : Differentiable ℂ (aux_sym_153 Ω) := differentiableOn_univ.1 aux_sym_5420.differentiableOn
  have aux_sym_3308 : Differentiable ℂ (aux_sym_7047 2 Ω) := differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_6 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (aux_sym_153 Ω) w t
  have aux_sym_6630 : Differentiable ℂ D :=
    (differentiableOn_univ.1 aux_sym_5420.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have aux_sym_517 : aux_sym_153 Ω ≠ 0 := fun e => h.aux_ne_zero_lem_255 (funext fun a => by simp [aux_sym_4578, e])
  have hd := ne_zero_of_complex_deriv_lem_3 h_step_53478 aux_sym_517
  have ho : IsOpen {w | aux_sym_153 Ω w ≠ 0} := isOpen_ne_fun h_step_53478.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := aux_eq_lem_14150 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / aux_sym_153 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := complex_sum_exists_lem_9 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((complex_deriv_of_norm_lem_13 h_step_53478 z (x - z) t).fun_mul (complex_deriv_of_norm_lem_13 h_step_53478 z (y - z) t)).fun_mul
      (complex_deriv_of_norm_lem_13 h_step_53478 z (u - z) t)).fun_mul (complex_deriv_of_norm_lem_13 h_step_53478 z (w - z) t)
    have aux_sym_1247 := complex_deriv_of_norm_lem_13 aux_sym_3308 z 0 t
    simp only [add_zero, k] at aux_sym_1247
    have aux_sym_2187 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 aux_sym_1247 i).const_mul (e i)
    simp only [he] at aux_sym_2187
    have aux_sym_3490 := l1.unique aux_sym_2187
    have aux_sym_10256 : ∑ i, e i * (c • aux_sym_7047 2 Ω z) i = c * ∑ i, e i * aux_sym_7047 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [aux_sym_10256, he] at aux_sym_3490
    simp only [zero_smul, add_zero, add_sub_cancel] at aux_sym_3490
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : aux_sym_153 Ω x ≠ 0 := hx
    have hy' : aux_sym_153 Ω y ≠ 0 := hy
    have hu' : aux_sym_153 Ω u ≠ 0 := hu
    have hw' : aux_sym_153 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination aux_sym_3490)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have aux_sym_7322 : ∀ w, aux_sym_153 Ω w ≠ 0 → N w = D w / aux_sym_153 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (aux_sym_153 Ω w)⁻¹ - C.toAdd) w :=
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
  have aux_sym_7762 : ∀ l, N (aux_sym_5201 Ω (aux_sym_5846 l)) = Real.pi * I * (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_step_15108, hκ⟩ := complex_ne_zero_lem_71 h l
    have l1 := complex_deriv_of_norm_lem_13 h_step_53478 w (aux_sym_5201 Ω (aux_sym_5846 l)) t
    have aux_sym_1247 := complex_deriv_of_norm_lem_13 h_step_53478 w 0 t
    simp only [add_zero] at aux_sym_1247
    have aux_sym_2187 : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ t)).const_add
        (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have aux_sym_3490 := (aux_sym_2187.cexp.const_mul κ).fun_mul aux_sym_1247
    simp only [hκ, ex] at l1
    have aux_sym_10256 := l1.unique aux_sym_3490
    simp only [zero_smul, add_zero] at aux_sym_10256
    have hw' : aux_sym_153 Ω w ≠ 0 := hw
    have aux_sym_5848 : aux_sym_153 Ω (w + aux_sym_5201 Ω (aux_sym_5846 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_step_15108 (ne_zero_of_complex_lem_36 _)) hw'
    have e1 := aux_sym_7322 _ aux_sym_5848
    rw [map_add, aux_sym_7322 _ hw', hκ] at e1
    simp only [D, aux_sym_10256, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_step_43083 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := aux_sym_7762 (0, Pi.single i 1)
    have e : aux_sym_5201 Ω (aux_sym_5846 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [aux_eq_lem_9316]
      funext j
      by_cases e : j = i
      · subst e; simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct]
      · simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct, e]
    rw [e, aux_sym_1420, aux_eq_lem_9316] at this
    simpa [aux_sym_822, dotProduct] using this
  funext i
  have := aux_sym_7762 (Pi.single i 1, 0)
  rw [aux_sym_1420, h_step_43083, aux_eq_lem_1092] at this
  have e : aux_sym_822 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : aux_sym_822 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [aux_sym_822]
      · simp [aux_sym_822, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end AuxNs2092.K
