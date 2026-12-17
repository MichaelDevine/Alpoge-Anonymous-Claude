import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.Matrix.MatrixMod15
import Proofs.Matrix.MatrixComplexDist

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_lem_31742 (u : AuxNs30 g) : (aux_sym_10448 u).IsSymm := IsSymm.ext fun i j => by simp [aux_sym_10448, Sym2.eq_swap]

theorem complex_iff_lem_87 {u : AuxNs30 g} : aux_sym_4990 (aux_sym_10448 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (aux_sym_10448 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨aux_lem_31742 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [aux_sym_10448, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem complex_deriv_lem_199 (i j : Fin g) : Differentiable ℂ fun u : AuxNs30 g => aux_sym_10448 u i j := by
  simp only [aux_sym_10448, of_apply]; fun_prop

theorem eq_of_complex_lem_708 (h : Ω.IsSymm) (c : ℂ) : ∃ u : AuxNs30 g, u.1 = c ∧ aux_sym_10448 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [aux_sym_10448]⟩

theorem aux_nonempty_lem_62 : IsOpen {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)} ∧ IsPreconnected {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)} ∧
    {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v aux_sym_6589 a b a0 aux_sym_3389 aux_sym_1303 => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((aux_sym_10448 x).map Complex.im - (aux_sym_10448 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (complex_deriv_lem_199 i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v aux_sym_6589
    refine complex_iff_lem_87.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((aux_sym_10448 v).map Complex.im - (aux_sym_10448 u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine sum_le_lem_322 _ _ fun i => ?_
      change |((aux_sym_10448 v).map Complex.im - (aux_sym_10448 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact sum_le_lem_322 _ _ fun j => aux_sym_6589 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (aux_sym_10448 v).map Complex.im *ᵥ x - x ⬝ᵥ (aux_sym_10448 u).map Complex.im *ᵥ x)]
  · refine complex_iff_lem_87.2 fun x hx => ?_
    have e : (aux_sym_10448 (a • u + b • v)).map Complex.im = a • (aux_sym_10448 u).map Complex.im + b • (aux_sym_10448 v).map Complex.im := by
      ext i j; simp [aux_sym_10448]
    have h1 := complex_iff_lem_87.1 hu x hx
    have h2 := complex_iff_lem_87.1 aux_sym_6589 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := eq_of_complex_lem_708 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, aux_lem_31742 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem aux_eq_lem_13514 : aux_decl_458 r '' {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)} = complexDef_413 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := eq_of_complex_lem_708 h.1 (Complex.log c)
    exact ⟨u, h, by rw [aux_decl_458, h1, Complex.exp_log c0]⟩

theorem complex_lem_169 : AnalyticOnNhd ℂ (aux_decl_458 r) {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : AuxNs30 g => aux_sym_5201 (aux_sym_10448 u) (aux_sym_152 (aux_sym_9366 b)) i := by
    intro i
    simp only [aux_sym_5201, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (complex_deriv_lem_199 i j).mul_const _).add_const _
  simp only [aux_decl_458, aux_sym_8261, aux_sym_4578, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (complex_of_deriv_lem_4 aux_nonempty_lem_62.1 (by fun_prop))
    (AnalyticOnNhd.mul (complex_of_deriv_lem_4 aux_nonempty_lem_62.1 ?_) (complex_of_matrix_deriv_lem_4 aux_nonempty_lem_62.1
      (fun i j => (complex_deriv_lem_199 i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine complex_deriv_lem_148.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem aux_mem_lem_468 {m : ℕ} (b : aux_sym_6119 (Fin g) m) : m • aux_sym_9366 b ∈ AuxStruct291 (Fin g) := by
  refine aux_iff_lem_1005.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [aux_sym_9366, auxDef_6564]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [aux_sym_9366, auxDef_6564]; field_simp

theorem deriv_of_complex_eventually_lem {θ : ℂ → aux_sym_9092 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, aux_sym_4644 (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ AuxStruct291 _ → HasDerivAt (θ · a) 0 0) {x e : aux_sym_9092 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ AuxStruct291 _)
    (he : 2 • e ∈ AuxStruct291 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → aux_sym_9092 (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : aux_sym_6119 (Fin g) 2), 2 ^ (j + 2) • (a i + aux_sym_9366 b) ∈ AuxStruct291 _ := fun i b => by
    have aux_sym_5336 : 2 ^ (j + 2) • aux_sym_9366 b ∈ AuxStruct291 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (aux_mem_lem_468 b) _
    have aux_sym_5555 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ AuxStruct291 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ aux_sym_5336
    fin_cases i
    · convert add_mem hx (nsmul_mem aux_sym_5555 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact aux_sym_5555
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : aux_sym_6119 (Fin g) 2, ex (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + aux_sym_9366 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : aux_sym_6119 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.aux_sym_9317 a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.aux_sym_2332.even, Fintype.card_fin]
  field_simp

theorem deriv_eq_zero_of_complex_eventually_lem {θ : ℂ → aux_sym_9092 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, aux_sym_4644 (fun t : ℚ => ex t) (θ s))
    (p : AuxNs2836 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ AuxStruct291 _ → deriv (θ · a) 0 = 0) : ∀ a, aux_sym_2073 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ AuxStruct291 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ AuxStruct291 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := deriv_of_complex_eventually_lem t ih hy (e := 0) (by simp)
      have d2 := deriv_of_complex_eventually_lem t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have aux_sym_7014 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have aux_sym_8753 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have aux_sym_619 : deriv (θ · x) 0 = 0 := by simpa [aux_sym_7014, ne] using aux_sym_8753
      exact (a x).hasDerivAt.congr_deriv aux_sym_619
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end aux_sym_4240.K.aux_sym_2504

end
