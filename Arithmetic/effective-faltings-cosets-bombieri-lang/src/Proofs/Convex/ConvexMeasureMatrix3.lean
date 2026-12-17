import Proofs.MvPolynomial.MvpolyMatrixSubmodule44
import Proofs.Polynomial.PolyMatrixDetDefs2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14

section
open aux_sym_4781.AuxNs5192
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_lem_25576 (u : AuxNs158 g) : (matrixComplexDef_145 u).IsSymm :=
  IsSymm.ext fun i j => by simp [matrixComplexDef_145, Sym2.eq_swap]

theorem complex_iff_lem_10 {u : AuxNs158 g} :
    AuxNs628 (matrixComplexDef_145 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (matrixComplexDef_145 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨aux_lem_25576 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [matrixComplexDef_145, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem complex_deriv_lem_70 (i j : Fin g) :
    Differentiable ℂ fun u : AuxNs158 g => matrixComplexDef_145 u i j := by
  simp only [matrixComplexDef_145, of_apply]; fun_prop

theorem eq_of_complex_lem_921 (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : AuxNs158 g, u.1 = c ∧ matrixComplexDef_145 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [matrixComplexDef_145]⟩

theorem aux_nonempty_lem_21 :
    IsOpen {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)} ∧
    IsPreconnected {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)} ∧
    {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v aux_sym_6589 a b a0 aux_sym_3389 aux_sym_1303 =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem_5 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((matrixComplexDef_145 x).map Complex.im - (matrixComplexDef_145 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (complex_deriv_lem_70 i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v aux_sym_6589
    refine complex_iff_lem_10.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((matrixComplexDef_145 v).map Complex.im - (matrixComplexDef_145 u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine sum_le_lem_296 _ _ fun i => ?_
      change |((matrixComplexDef_145 v).map Complex.im - (matrixComplexDef_145 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact sum_le_lem_296 _ _ fun j => aux_sym_6589 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (matrixComplexDef_145 v).map Complex.im *ᵥ x - x ⬝ᵥ
      (matrixComplexDef_145 u).map Complex.im *ᵥ x)]
  · refine complex_iff_lem_10.2 fun x hx => ?_
    have e : (matrixComplexDef_145 (a • u + b • v)).map Complex.im = a • (matrixComplexDef_145 u).map Complex.im +
      b • (matrixComplexDef_145 v).map Complex.im := by
      ext i j; simp [matrixComplexDef_145]
    have h1 := complex_iff_lem_10.1 hu x hx
    have h2 := complex_iff_lem_10.1 aux_sym_6589 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      eq_of_complex_lem_921 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, aux_lem_25576 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem aux_eq_lem_8446 :
    auxDef_9411 r '' {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)} = complexDef_553 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := eq_of_complex_lem_921 h.1 (Complex.log c)
    exact ⟨u, h, by rw [auxDef_9411, h1, Complex.exp_log c0]⟩

theorem complex_lem_332 :
    AnalyticOnNhd ℂ (auxDef_9411 r) {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : AuxNs158 g =>
    matrixComplexDef_131 (matrixComplexDef_145 u) (aux_sym_10426 (auxDef_8180 b)) i := by
    intro i
    simp only [matrixComplexDef_131, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (complex_deriv_lem_70 i j).mul_const _).add_const _
  simp only [auxDef_9411, matrixComplexDef_59, matrixComplexDef_110, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (complex_of_deriv_lem_2 aux_nonempty_lem_21.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (complex_of_deriv_lem_2 aux_nonempty_lem_21.1 ?_)
      (complex_of_matrix_deriv_lem aux_nonempty_lem_21.1
      (fun i j => (complex_deriv_lem_70 i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine complex_deriv_lem_52.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem aux_mem_lem_1695 {m : ℕ} (b : auxDef_246 (Fin g) m) :
    m • auxDef_8180 b ∈ auxDef_6338 (Fin g) := by
  refine aux_iff_lem_448.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [auxDef_8180, auxDef_11746]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [auxDef_8180, auxDef_11746]; field_simp

theorem deriv_of_complex_eventually_lem_2 {θ : ℂ → auxDef_12653 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    AuxNs3894 (fun t : ℚ => complexExpDef_7 t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ auxDef_6338 _ →
      HasDerivAt (θ · a) 0 0) {x e : auxDef_12653 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ auxDef_6338 _)
    (he : 2 • e ∈ auxDef_6338 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → auxDef_12653 (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : auxDef_246 (Fin g) 2),
    2 ^ (j + 2) • (a i + auxDef_8180 b) ∈ auxDef_6338 _ := fun i b => by
    have aux_sym_5336 : 2 ^ (j + 2) • auxDef_8180 b ∈ auxDef_6338 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (aux_mem_lem_1695 b) _
    have aux_sym_5555 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ auxDef_6338 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ aux_sym_5336
    fin_cases i
    · convert add_mem hx (nsmul_mem aux_sym_5555 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact aux_sym_5555
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : auxDef_246 (Fin g) 2,
    complexExpDef_7 (auxDef_2073 (auxDef_8180 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + auxDef_8180 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : auxDef_246 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (complexExpDef_7 (auxDef_2073 (auxDef_8180 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.aux_sym_9317 a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.aux_sym_2332.even, Fintype.card_fin]
  field_simp

theorem deriv_eq_zero_of_complex_eventually_lem_3 {θ : ℂ → auxDef_12653 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    AuxNs3894 (fun t : ℚ => complexExpDef_7 t) (θ s))
    (p : auxDef_5806 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ auxDef_6338 _ → deriv (θ · a) 0 = 0) :
      ∀ a, AuxNs4132 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ auxDef_6338 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ auxDef_6338 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := deriv_of_complex_eventually_lem_2 t ih hy (e := 0) (by simp)
      have d2 := deriv_of_complex_eventually_lem_2 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have aux_sym_7014 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have aux_sym_8753 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have aux_sym_619 : deriv (θ · x) 0 = 0 := by simpa [aux_sym_7014, ne] using aux_sym_8753
      exact (a x).hasDerivAt.congr_deriv aux_sym_619
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end aux_sym_4781.AuxNs5210.AuxNs3220.Cone

end

end

section
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_mem_lem_1637 {m k : ℕ} (d : m ∣ k) {a : auxDef_12653 (Fin g)}
    (h : m • a ∈ auxDef_6338 _) : k • a ∈ auxDef_6338 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_eq_lem_127 (s : AuxNs628 Ω) (x : auxDef_5114 (Fin g)) (l) :
    ‖matrixComplexDef_110 Ω (x + aux_sym_1429 l)‖ = ‖matrixComplexDef_110 Ω x‖ := by
  rw [aux_eq_lem_4485 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    norm_eq_lem_19, one_mul]

theorem aux_ne_zero_lem_804 (d : 2 ∣ r) (z : r ≠ 0) (s : AuxNs628 Ω) :
    auxDef_5281 (matrixComplexDef_59 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.aux_ne_zero_lem_59 even_two two_ne_zero ((2 : ℝ)⁻¹ • aux_sym_10426
    (auxDef_8180 b)))
  have h1 : matrixComplexDef_110 Ω (aux_sym_10426 (auxDef_8180 b + auxDef_8180 c)) ≠ 0 := by
    simp only [auxDef_6720, aux_decl_655, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [aux_eq_lem_2824, aux_eq_lem_14394 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    aux_eq_lem_11607 z (b := auxDef_8180 b + auxDef_8180 c) (by
    rw [smul_add]; exact add_mem (aux_mem_lem_1695 b) (aux_mem_lem_1637 d
      (aux_mem_lem_1695 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show auxDef_8180 i - auxDef_8180 b = auxDef_8180 c - auxDef_11746 l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (aux_mem_lem_1637 (by
      norm_num) (aux_mem_lem_1695 c))
        (nsmul_mem (aux_iff_lem_448.2 ⟨l, rfl⟩) _)
  · rw [e, aux_eq_lem_2824, aux_eq_lem_4343, ← norm_ne_zero_iff,
      norm_eq_lem_127 s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_le_lem_42 (z : r ≠ 0) (s : AuxNs628 Ω) {a : auxDef_12653 (Fin g)}
    (h : r • a ∈ auxDef_6338 _) : ‖matrixComplexDef_110 Ω (aux_sym_10426 a)‖ ≤ ‖matrixComplexDef_59 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := aux_eq_lem_11607 z h
  rw [aux_eq_lem_2824, aux_eq_lem_4343, norm_eq_lem_127 s]
  exact norm_le_pi_norm (matrixComplexDef_59 r Ω) i

theorem norm_le_lem_178 (s : AuxNs628 Ω) :
    ∃ x, 1 ≤ ‖matrixComplexDef_110 Ω x‖ ∧ ∀ y, ‖matrixComplexDef_110 Ω y‖ ≤ ‖matrixComplexDef_110 Ω x‖ := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_4 (n := Fin g)
  obtain ⟨x, -, hx⟩ := aux_sym_5336.exists_isMaxOn ((aux_sym_5555 0).imp fun _ h => h.1)
    s.aux_lem_17611.continuous_lem_6.norm.continuousOn
  have all : ∀ y, ‖matrixComplexDef_110 Ω y‖ ≤ ‖matrixComplexDef_110 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := aux_sym_5555 y
    rw [norm_eq_lem_127 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := aux_eq_lem_4053 s 0
  have z : complexDef_89 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [complexDef_89]
  simp only [integralComplexDef_9, aux_eq_zero_lem_995, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, aux_eq_lem_15405,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := auxDef_12199 (0 : Fin g → ℝ)) (f := fun y => matrixComplexDef_110 Ω (0, y)) (C := ‖matrixComplexDef_110 Ω x‖)
    (by rw [measure_eq_lem_7]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, measure_eq_lem_7] using this

theorem norm_le_lem_41 (d : 2 ∣ r) (z : r ≠ 0) (s : AuxNs628 Ω) :
    1 ≤ 2 ^ g * ‖matrixComplexDef_59 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := norm_le_lem_178 s
  obtain ⟨c, hc⟩ := (aux_lem_9821 s two_ne_zero).aux_sym_9317
  have aux_sym_3759 := norm_nonneg (matrixComplexDef_59 r Ω)
  set N := ‖matrixComplexDef_59 r Ω‖ with hN
  set S := ‖matrixComplexDef_110 Ω x‖
  have key : ∀ a : auxDef_12653 (Fin g), 2 ^ g * ‖matrixComplexDef_110 Ω (aux_sym_10426 a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (aux_lem_9821 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_le_lem_42 z s (aux_mem_lem_1637 d
        (aux_mem_lem_1695 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_eq_lem_19, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (aux_sym_10426 (a + a + auxDef_8180 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : auxDef_5114 (Fin g) | 2 ^ g * ‖matrixComplexDef_110 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.aux_lem_17611.continuous_lem_6.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (aux_sym_7468 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one aux_sym_3759 this (by norm_num)
  nlinarith

end aux_sym_4781.AuxNs5210.AuxNs3220.Cone

end

end

section
open aux_sym_4781.AuxNs5192
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem of_complex_lem_192 (s : AuxNs628 Ω) (c : ℂ) :
    AuxNs3894 (fun t : ℚ => complexExpDef_7 t) fun a => c * matrixComplexDef_110 Ω (aux_sym_10426 a) := by
  have t := aux_lem_9821 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → auxDef_12653 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * matrixComplexDef_110 Ω (aux_sym_10426 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : auxDef_246 (Fin g) 2, complexExpDef_7 (auxDef_2073 (auxDef_8180 b) (∑ j, a j) : ℚ) * ∏ i,
        c * matrixComplexDef_110 Ω (aux_sym_10426 (a i + auxDef_8180 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := card_sum_of_matrix_lem s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [aux_eq_lem_6611, e])
    simp only [aux_eq_lem_6611, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.aux_sym_5201 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem of_complex_lem_610 (s : AuxNs628 Ω) {c : ℂ} (h : c ≠ 0) :
    auxDef_5806 2 fun a => c * matrixComplexDef_110 Ω (aux_sym_10426 a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.aux_ne_zero_lem_59 even_two two_ne_zero ((2 : ℝ)⁻¹ • aux_sym_10426 a))
  refine ⟨auxDef_8180 b, aux_iff_lem_448.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [auxDef_8180, auxDef_11746] <;> ring
  · rw [auxDef_6720, aux_decl_655, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [aux_eq_lem_2824, aux_eq_lem_14394]
    exact right_ne_zero_of_mul hb

theorem complex_deriv_exists_of_matrix_lem {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, AuxNs628 (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : auxDef_5114 (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      matrixComplexDef_110 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    complexExpDef_7 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixComplexSumDef_18 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have aux_sym_7014 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have aux_sym_5420 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (complex_of_deriv_lem_2 o (complex_deriv_lem_52.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 aux_sym_7014 j)))).mul (complex_of_matrix_deriv_lem o w aux_sym_7014 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, complexDef_592 a.1, complexDef_592 a.2) (1, 0),
    (complex_deriv_lem_141 aux_sym_5420).comp_continuous
    (f := fun a : auxDef_5114 (Fin g) => (τ, complexDef_592 a.1, complexDef_592 a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => complex_deriv_lem_13 aux_sym_5420 hτ (complexDef_592 a.1, complexDef_592 a.2)⟩

theorem complex_deriv_injective_lem_3 (d : 4 ∣ r) (z : r ≠ 0) {u : AuxNs158 g}
    (s : AuxNs628 (matrixComplexDef_145 u)) :
    Function.Injective (fderiv ℂ (auxDef_9411 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => matrixComplexDef_145 (u + x • t)
  have aux_sym_5737 : W 0 = matrixComplexDef_145 u := by simp [W]
  have aux_sym_4404 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, matrixComplexDef_145] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (aux_sym_4404 i j x).differentiableAt
  have o : IsOpen {x : ℂ | AuxNs628 (W x)} :=
    aux_nonempty_lem_21.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | AuxNs628 (W x)} := show AuxNs628 (W 0) from aux_sym_5737 ▸ s
  obtain ⟨D, c, hD⟩ := complex_deriv_exists_of_matrix_lem o hW (fun _ => id) m
  have h_step_53478 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * matrixComplexDef_110 (W x) a)
      (Complex.exp u.1 * (t.1 * matrixComplexDef_110 (matrixComplexDef_145 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, aux_sym_5737]
    ring
  have l : HasDerivAt (fun x : ℂ => auxDef_9411 r (u + x • t)) 0 0 :=
    ht ▸ (complex_lem_332 u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_eq_zero_of_complex_eventually_lem_3 (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * matrixComplexDef_110 (W x) (aux_sym_10426 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => of_complex_lem_192 hx _)
    (of_complex_lem_610 m (Complex.exp_ne_zero _)) (fun a =>
      (h_step_53478 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := aux_eq_lem_11607 z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (complexExpDef_7 ((y.1 ⬝ᵥ y.2 : ℤ) - auxDef_850
        (aux_sym_1429 y) (aux_sym_10426 (auxDef_8180 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [aux_eq_lem_2824, aux_eq_lem_4343, aux_eq_lem_4485 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * matrixComplexDef_110 (matrixComplexDef_145 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (aux_sym_7468 le_rfl)
      ((s.aux_lem_17611.continuous_lem_6.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_step_53478 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (aux_sym_4404 i j 0).deriv.symm.trans
    (deriv_eq_zero_of_matrix_complex_lem_2 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, aux_sym_5737]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.aux_ne_zero_lem_116
  have aux_sym_5425 : W = fun _ => matrixComplexDef_145 u := by
    funext x
    ext i j
    simp [W, matrixComplexDef_145, t2]
  have aux_sym_1531 : D a = 0 := by
    have := hD a
    rw [aux_sym_5425] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [aux_sym_1531, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end aux_sym_4781.AuxNs5210.AuxNs3220.Cone

end

end
