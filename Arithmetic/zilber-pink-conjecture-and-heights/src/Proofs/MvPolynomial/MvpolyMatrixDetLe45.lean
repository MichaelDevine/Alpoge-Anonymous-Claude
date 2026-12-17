import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475 Kronecker
open aux_sym_9078.aux_sym_5475 (of_matrix_linear_map_lem_11 deriv_eq_of_matrix_linear_map_lem mem_of_submodule_linear_map_lem_11 deriv_eq_lem_19 eq_of_nhds_lem_7)

namespace aux_sym_2706
theorem aux_le_lem_1797 {u : ℂ} (h : u ∈ AuxNs14) : 1 ≤ aux_sym_10288 u := by
  have h0 : 0 < u.im := h
  rw [aux_sym_10288, le_div_iff₀ h0, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0), mul_self_nonneg u.im]

theorem log_of_complex_lem_2 {F : ℂ → ℝ} {C : ℝ} {c : ℕ} (h : ∀ u ∈ AuxNs14, 0 < F u ∧ F u ≤ C * aux_sym_10288 u ^ c) :
    complexDef_487 fun u => Real.log (F u) := fun ε hε => by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((((Asymptotics.isLittleO_const_id_atTop (Real.log (C * 5 ^ c))).add
    (Real.isLittleO_log_id_atTop.const_mul_left c)).bound hε).and (eventually_ge_atTop 1))
  refine ⟨Y, fun u h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hY _ h2
  have h0 : 0 < u.im := zero_lt_one.trans_le h4
  obtain ⟨h5, aux_sym_10106⟩ := h u h0
  have aux_sym_5270 := zero_lt_one.trans_le (aux_le_lem_1797 (u := u) h0)
  have h7 : 0 < C := (mul_pos_iff_of_pos_right (pow_pos aux_sym_5270 c)).1 (h5.trans_le aux_sym_10106)
  have h_step_21241 : aux_sym_10288 u ≤ 5 * u.im := by
    rw [aux_sym_10288, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im, add_zero]
    nlinarith [abs_le.1 h1, mul_self_nonneg (u.im - 1)]
  refine (Real.log_le_log h5 (aux_sym_10106.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_5270.le h_step_21241 c) h7.le))).trans ?_
  rw [mul_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact (le_abs_self _).trans (h3.trans_eq (by rw [id, Real.norm_of_nonneg h0.le]))

variable {g : AuxStruct92} {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem aux_sym_8474 (R : MatrixComplexStruct g p) {β : ℂ → complexDef_360 g} {u : ℂ} (h : AnalyticAt ℂ β u) (h' : ∀ᶠ t in 𝓝 u, β t ∈ g.X) :
    matrixDef_329 ℝ (fun t => R.H (β t)) {u} ∧ matrixDef_329 ℝ (fun t => R.K (β t)) {u} ∧ ∀ᶠ t in 𝓝 u, (R.H (β t)).PosDef ∧
      ∀ w : ℂ, aux_sym_1133 ℝ (fun t => R.H (β t)) t w = R.H (β t) * aux_sym_1133 ℝ (fun t => R.K (β t)) t (I * w) := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, (h'.and h.eventually_analyticAt).mono fun t ⟨h1, h2⟩ =>
    ⟨(R.pos _ h1).1, fun w => ?_⟩⟩
  · rw [ht]; exact (R.aux_sym_5420.2 i j _ h'.self_of_nhds).comp h.restrictScalars
  · rw [ht]; exact (R.aux_sym_5420.1 i j _ h'.self_of_nhds).comp h.restrictScalars
  · have h3 := h2.differentiableAt
    rw [deriv_eq_lem_19 (fun i j => (R.aux_sym_5420.2 i j _ h1).differentiableAt) (h3.restrictScalars ℝ),
      deriv_eq_lem_19 (fun i j => (R.aux_sym_5420.1 i j _ h1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ h1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * aux_sym_1133 ℝ R.K _ z) ((fderiv ℂ β t).map_smul I w).symm

theorem aux_eq_lem_7753 (A B : Matrix p p ℤ) : aux_sym_3459 (A * B) = aux_sym_3459 A * aux_sym_3459 B := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem matrix_eq_lem_192 : aux_sym_3459 (1 : Matrix p p ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
theorem eq_of_matrix_lem_279 (A : Matrix p p ℤ) (B : Matrix q q ℤ) : aux_sym_3459 (A ⊗ₖ B) = aux_sym_3459 A ⊗ₖ aux_sym_3459 B :=
  Matrix.ext fun _ _ => Int.cast_mul _ _

section
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f f' : E → Matrix p p ℝ} {k : E → Matrix q q ℝ}
theorem of_matrix_lem_257 (A : Matrix p p ℝ) : matrixDef_329 ℝ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem eq_zero_of_matrix_lem_41 (A : Matrix p p ℝ) (x w : E) : aux_sym_1133 ℝ (fun _ : E => A) x w = 0 := Matrix.ext fun i j => by simp [aux_sym_1133]
theorem aux_lem_33202 (h : matrixDef_329 ℝ f s) (h' : matrixDef_329 ℝ k s) : matrixDef_329 ℝ (fun x => f x ⊗ₖ k x) s := fun i j => (h i.1 j.1).mul (h' i.2 j.2)
theorem aux_eq_lem_10320 (h : matrixDef_329 ℝ f s) (h' : matrixDef_329 ℝ k s) {x : E} (hx : x ∈ s) (w : E) :
    aux_sym_1133 ℝ (fun x => f x ⊗ₖ k x) x w = aux_sym_1133 ℝ f x w ⊗ₖ k x + f x ⊗ₖ aux_sym_1133 ℝ k x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i.1 j.1 * k y i.2 j.2) x w = _ * _ + _ * _
  rw [fderiv_fun_mul (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt, add_comm, mul_comm]
  rfl
theorem aux_eq_lem_9798 (h : matrixDef_329 ℝ f s) (h' : matrixDef_329 ℝ f' s) {x : E} (hx : x ∈ s) (w : E) :
    aux_sym_1133 ℝ (fun x => f x + f' x) x w = aux_sym_1133 ℝ f x w + aux_sym_1133 ℝ f' x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i j + f' y i j) x w = _
  rw [fderiv_fun_add (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt]
  rfl
end

def aux_sym_2441 (R : MatrixComplexStruct g p) (R' : MatrixComplexStruct g q) : MatrixComplexStruct g (p × q) where
  ρ := ⟨⟨fun γ => R.ρ γ ⊗ₖ R'.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩
  K v := R.K v ⊗ₖ (1 : Matrix q q ℝ) + (1 : Matrix p p ℝ) ⊗ₖ R'.K v
  H v := R.H v ⊗ₖ R'.H v
  aux_sym_5420 := ⟨fun i j => (aux_lem_33202 R.aux_sym_5420.1 (of_matrix_lem_257 1) i j).add (aux_lem_33202 (of_matrix_lem_257 1) R'.aux_sym_5420.1 i j), aux_lem_33202 R.aux_sym_5420.2 R'.aux_sym_5420.2⟩
  pos v aux_sym_6589 := ⟨(R.pos v aux_sym_6589).1.kronecker (R'.pos v aux_sym_6589).1, fun w => by
    rw [aux_eq_lem_10320 R.aux_sym_5420.2 R'.aux_sym_5420.2 aux_sym_6589, aux_eq_lem_9798 (aux_lem_33202 R.aux_sym_5420.1 (of_matrix_lem_257 1)) (aux_lem_33202 (of_matrix_lem_257 1) R'.aux_sym_5420.1) aux_sym_6589,
      aux_eq_lem_10320 R.aux_sym_5420.1 (of_matrix_lem_257 1) aux_sym_6589, aux_eq_lem_10320 (of_matrix_lem_257 1) R'.aux_sym_5420.1 aux_sym_6589, eq_zero_of_matrix_lem_41, eq_zero_of_matrix_lem_41, kronecker_zero,
      zero_kronecker, add_zero, zero_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one,
      (R.pos v aux_sym_6589).2, (R'.pos v aux_sym_6589).2]⟩
  inv γ v aux_sym_6589 := by
    show (aux_sym_3459 (R.ρ γ ⊗ₖ R'.ρ γ))ᵀ * _ * aux_sym_3459 (R.ρ γ ⊗ₖ R'.ρ γ) = _
    rw [eq_of_matrix_lem_279, ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, R.inv γ v aux_sym_6589, R'.inv γ v aux_sym_6589]
  aux_sym_6938 β h h' := by
    obtain ⟨C, c, h1⟩ := R.aux_sym_6938 β h h'
    obtain ⟨C', c', h2⟩ := R'.aux_sym_6938 β h h'
    refine ⟨C * C', c + c', fun u hu i j => ?_⟩
    rw [inv_kronecker, pow_add, mul_mul_mul_comm]
    have h0 := (abs_nonneg _).trans (h1 u hu i.1 j.1).1
    exact ⟨(abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).1 (h2 u hu _ _).1 (abs_nonneg _) h0),
      (abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).2 (h2 u hu _ _).2 (abs_nonneg _) h0)⟩

def triv (g : AuxStruct92) (q : Type) [Fintype q] [DecidableEq q] : MatrixComplexStruct g q where
  ρ := 1
  K _ := 0
  H _ := 1
  aux_sym_5420 := ⟨of_matrix_lem_257 0, of_matrix_lem_257 1⟩
  pos v _ := ⟨PosDef.one, fun w => by rw [eq_zero_of_matrix_lem_41, eq_zero_of_matrix_lem_41, mul_zero]⟩
  inv γ v _ := by rw [MonoidHom.one_apply, matrix_eq_lem_192, transpose_one, mul_one, mul_one]
  aux_sym_6938 β _ _ := ⟨1, 0, fun u _ i j => by
    rw [inv_one, and_self_iff, one_apply]
    split_ifs <;> simp⟩

def aux_decl_343 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) (R : MatrixComplexStruct g p) : MatrixComplexStruct g p where
  ρ := ⟨⟨fun γ => (R.ρ γ⁻¹)ᵀ, by simp⟩, fun γ δ => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul]⟩
  K v := -(R.K v)ᵀ
  H v := (R.H v)⁻¹
  aux_sym_5420 := ⟨fun i j => (R.aux_sym_5420.1 j i).neg, ((u1 ℝ _ g.X).2.2 p R.H R.aux_sym_5420.2).2.2 fun v aux_sym_6589 => (R.pos v aux_sym_6589).1.det_pos.ne'⟩
  pos v aux_sym_6589 := ⟨(R.pos v aux_sym_6589).1.inv, fun w => by
    have h0 := (R.pos v aux_sym_6589).1.det_pos.ne'
    have h1 : ∀ v ∈ g.X, (R.H v)ᵀ = R.H v := fun v aux_sym_6589 => (R.pos v aux_sym_6589).1.1
    have h2 : aux_sym_1133 ℝ R.H v w = (aux_sym_1133 ℝ R.H v w)ᵀ :=
      (eq_of_nhds_lem_7 (f := fun v => (R.H v)ᵀ) (Eventually.mono (g.op.mem_nhds aux_sym_6589) h1) w).symm
    have h3 : aux_sym_1133 ℝ (fun v => -(R.K v)ᵀ) v (I • w) = -(aux_sym_1133 ℝ R.K v (I • w))ᵀ := Matrix.ext fun i j => by
      show fderiv ℝ (fun y => -R.K y j i) v _ = _
      rw [fderiv_fun_neg]
      rfl
    rw [(aux_sym_8753 ℝ _ p R.H v w (fun i j t ht => ht ▸ R.aux_sym_5420.2 i j v aux_sym_6589) h0).1, h2, (R.pos v aux_sym_6589).2, transpose_mul, h1 v aux_sym_6589, h3,
      mul_assoc, mul_nonsing_inv_cancel_right _ _ h0.isUnit, mul_neg]⟩
  inv γ v aux_sym_6589 := by
    have h1 : aux_sym_3459 (R.ρ γ) * aux_sym_3459 (R.ρ γ⁻¹) = 1 := by rw [← aux_eq_lem_7753, ← map_mul, mul_inv_cancel, map_one, matrix_eq_lem_192]
    show aux_sym_3459 (R.ρ γ⁻¹) * _ * (aux_sym_3459 (R.ρ γ⁻¹))ᵀ = _
    rw [← R.inv γ v aux_sym_6589, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, inv_eq_right_inv h1, mul_assoc]
  aux_sym_6938 β h h' := by
    obtain ⟨C, c, h1⟩ := R.aux_sym_6938 β h h'
    refine ⟨C, c, fun u hu i j => ?_⟩
    rw [nonsing_inv_nonsing_inv _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit]
    exact (h1 u hu i j).symm

theorem eq_of_matrix_lem_402 {R : Type} [CommRing R] (A B M : Matrix p p R) (x : p × p) :
    ((A ⊗ₖ Bᵀ) *ᵥ fun y : p × p => M y.1 y.2) x = (A * M * B) x.1 x.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul,
    transpose_apply, mul_right_comm]
end aux_sym_2706

open aux_sym_2706 in
theorem aux_sym_110 : auxDef_10667 := by
  intro u1 aux_sym_5336 aux_sym_10616 aux_sym_7886 aux_sym_9322 g d e _ _ h S Γ hcov hconn p _ _ R Λ hΛ q hq q' hq' b hb
  obtain ⟨r, B, hB, hinj, hC⟩ := aux_sym_10616 p Λ
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  have pr : ∀ {f : complexDef_360 g → ℝ} (x : aux_sym_953 g d e), AnalyticAt ℝ f x.2.1 → AnalyticAt ℝ (fun x : aux_sym_953 g d e => f x.2.1) x :=
    fun x h => h.comp (f := fun x : aux_sym_953 g d e => x.2.1) (analyticAt_fst.comp analyticAt_snd)
  have pc : ∀ {β : ℂ → aux_sym_953 g d e} {u}, AnalyticAt ℂ β u → AnalyticAt ℂ (fun t => (β t).2.1) u := fun h =>
    analyticAt_fst.comp (analyticAt_snd.comp h)
  have aux_sym_2756 : ∀ c : Fin r → ℝ, B.map (Int.cast : ℤ → ℝ) *ᵥ c ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ))) := fun c => by
    rw [pi_eq_sum_univ' c, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hB _).2 ⟨Pi.single k 1, rfl⟩, funext fun i => by simp⟩)
  have inv : ∀ γ ∈ Γ, ∀ v ∈ g.X, matrixDetLogDef_2 (R.H (auxDef_2809 γ v)) (B.map (Int.cast : ℤ → ℝ)) =
      matrixDetLogDef_2 (R.H v) (B.map (Int.cast : ℤ → ℝ)) := fun γ hγ v aux_sym_6589 => by
    obtain ⟨C, h1, h2⟩ := hC (R.ρ γ) (R.ρ γ⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
      fun b hb => ⟨hΛ γ hγ b hb, hΛ _ (inv_mem hγ) b hb⟩
    have h3 : aux_sym_3459 (R.ρ γ) * B.map (Int.cast : ℤ → ℝ) = B.map (Int.cast : ℤ → ℝ) * aux_sym_3459 C :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (h1 ▸ Matrix.map_mul (f := Int.castRingHom ℝ))
    have h4 : (aux_sym_3459 C).det * (aux_sym_3459 C).det = 1 := by
      rw [aux_sym_3459, ← Int.cast_det, ← sq]; exact_mod_cast h2
    rw [matrixDetLogDef_2, matrixDetLogDef_2, ← R.inv γ v aux_sym_6589, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      Matrix.mul_assoc _ (aux_sym_3459 (R.ρ γ)), h3, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (aux_sym_3459 C)ᵀ,
      Matrix.mul_assoc (aux_sym_3459 C)ᵀ, det_mul, det_mul, det_transpose, mul_right_comm, h4, one_mul]
  obtain ⟨c, rfl⟩ := (hB b).1 hb
  rw [show (fun i => ((B *ᵥ c) i : ℝ)) = B.map (Int.cast : ℤ → ℝ) *ᵥ fun k => (c k : ℝ) from
    funext fun i => RingHom.map_mulVec (Int.castRingHom ℝ) B c i]
  clear hB hC hb hΛ
  generalize B.map (Int.cast : ℤ → ℝ) = A at *
  have pos : ∀ v ∈ g.X, 0 < (Aᵀ * R.H v * A).det := fun v aux_sym_6589 =>
    ((R.pos v aux_sym_6589).1.conjTranspose_mul_mul_same hinj).det_pos
  have aux_sym_5420 := ((u1 ℝ _ g.X).2.2 _ _ ((u1 ℝ _ g.X).1 _ _ _ _ (fun _ => A) ((u1 ℝ _ g.X).1 _ _ _ (fun _ => Aᵀ) _
    (fun _ _ => analyticOnNhd_const) R.aux_sym_5420.2).1 fun _ _ => analyticOnNhd_const).1).1
  have aux_sym_2745 := aux_sym_7886 g d e h S Γ hcov hconn.2 (fun x => matrixDetLogDef_2 (R.H x.2.1) A) (fun x hx =>
    pr (f := fun v => matrixDetLogDef_2 (R.H v) A) x ((analyticAt_log (pos _ (hX x hx))).comp
      (f := fun v => (Aᵀ * R.H v * A).det) (aux_sym_5420 _ (hX x hx)))) (fun γ hγ x hx => inv γ hγ _ (hX x hx)) (fun β u h1 h2 => by
      obtain ⟨a1, a2, a3⟩ := aux_sym_8474 R (pc h1) (h2.mono fun t => hX _)
      exact (aux_sym_5336 p _ _ _ A u a1 a2 a3 hinj).1) fun β hβ => by
    obtain ⟨C, n, h1⟩ := R.aux_sym_6938 (fun u => (β u).2.1) (fun u hu => pc (hβ.aux_sym_5420 u hu)) fun u hu => hX _ (hβ.mem u hu)
    obtain ⟨a, ha⟩ := Finite.exists_le fun x : Fin r × Fin r => ∑ l, ∑ k, |A k x.1| * |A l x.2|
    refine log_of_complex_lem_2 (C := (Fintype.card (Fin r)).factorial * (a * |C|) ^ Fintype.card (Fin r))
      (c := n * Fintype.card (Fin r)) fun u hu => ⟨pos _ (hX _ (hβ.mem u hu)), (le_abs_self _).trans
        ((det_le (abv := AbsoluteValue.abs) (x := a * (|C| * aux_sym_10288 u ^ n)) fun i j => ?_).trans_eq (by
          rw [nsmul_eq_mul, pow_mul, mul_assoc _ (_ ^ _), ← mul_pow, mul_assoc a]))⟩
    have aux_sym_5270 := pow_nonneg (zero_le_one.trans (aux_le_lem_1797 hu)) n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha (i, j)) (mul_nonneg (abs_nonneg C) aux_sym_5270))
    simp only [AbsoluteValue.abs_apply, Matrix.mul_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left ((h1 u hu k l).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) aux_sym_5270))
      (by positivity)
  refine mem_of_submodule_linear_map_lem_11 _ _ fun l hl => ?_
  rw [sub_mulVec, map_sub, sub_eq_zero]
  obtain ⟨l', hl'⟩ : ∃ l' : Matrix p p ℝ →ₗ[ℝ] ℝ, ∀ M, l' M = l (M *ᵥ A *ᵥ fun k => (c k : ℝ)) :=
    ⟨⟨⟨fun M => l (M *ᵥ A *ᵥ fun k => (c k : ℝ)), fun M N => by rw [add_mulVec, map_add]⟩,
      fun t M => (congrArg l (smul_mulVec ..)).trans (map_smul l _ _)⟩, fun _ => rfl⟩
  rw [← hl', ← hl']
  refine aux_sym_9322 g d e h S Γ hcov hconn.2 (fun x => l' (R.K x.2.1)) (fun x hx =>
    pr (f := fun v => l' (R.K v)) x (of_matrix_linear_map_lem_11 l' fun i j => R.aux_sym_5420.1 i j _ (hX x hx))) (fun β h1 h2 => ?_) q hq q' hq'
  obtain ⟨a1, a2, a3⟩ := aux_sym_8474 R (pc h1) (h2.mono fun t => hX _)
  obtain ⟨C, hC⟩ := (aux_sym_5336 p _ _ _ A 0 a1 a2 a3 hinj).2 (by
    have aux_sym_6438 : (fun t => matrixDetLogDef_2 (R.H (β t).2.1) A) =ᶠ[𝓝 0] fun _ => matrixDetLogDef_2 (R.H q.2.1) A := h2.mono fun t ht => aux_sym_2745 _ ht q hq
    have aux_sym_6135 : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun t => matrixDetLogDef_2 (R.H (β t).2.1) A) z w) 0 w = 0 := fun w => by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) ((aux_sym_6438.fderiv (𝕜 := ℝ)).mono fun t ht => by simp [ht])]
      simp
    rw [aux_sym_2369, aux_sym_6135, aux_sym_6135, add_zero])
  rw [deriv_eq_of_matrix_linear_map_lem l' fun i j => (a2 i j 0 rfl).differentiableAt, hl', mulVec_mulVec, hC, ← mulVec_mulVec]
  exact hl _ (aux_sym_2756 _)

namespace aux_sym_2706
variable {p : Type} [Fintype p] [DecidableEq p]
theorem submodule_mem_of_matrix_lem {Γ : Type} (s : Set Γ) (ρ : Γ → Matrix p p ℤ) {M : Matrix p p ℝ} (h : (fun y : p × p => M y.1 y.2) ∈
    Submodule.span ℝ ((fun (b : p × p → ℤ) i => (b i : ℝ)) ''
      (Submodule.span ℤ ((fun γ (y : p × p) => ρ γ y.1 y.2) '' s) : Set (p × p → ℤ)))) :
    M ∈ Submodule.span ℝ ((fun γ => aux_sym_3459 (ρ γ)) '' s) := by
  let φ : (p × p → ℝ) →ₗ[ℝ] Matrix p p ℝ := ⟨⟨fun x => of fun i j => x (i, j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.span_le (p := (Submodule.span ℝ ((fun γ => aux_sym_3459 (ρ γ)) '' s)).comap φ)).2 ?_ h
  rintro _ ⟨b, hb, rfl⟩
  show (fun i => (b i : ℝ)) ∈ (Submodule.span ℝ ((fun γ => aux_sym_3459 (ρ γ)) '' s)).comap φ
  induction hb using Submodule.span_induction with
  | mem b hb => obtain ⟨γ, hγ, rfl⟩ := hb; exact Submodule.subset_span ⟨γ, hγ, rfl⟩
  | zero => rw [show (fun i => ((0 : p × p → ℤ) i : ℝ)) = 0 from funext fun _ => Int.cast_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + fun i => (b i : ℝ) from funext fun i => Int.cast_add _ _]
    exact add_mem ha hb
  | smul t a _ ha =>
    rw [show (fun i => ((t • a) i : ℝ)) = (t : ℝ) • fun i => (a i : ℝ) from funext fun i => Int.cast_mul _ _]
    exact Submodule.smul_mem _ _ ha

theorem aux_sym_4183 (key : aux_sym_4376) {g : AuxStruct92} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 g d e)}
    {Γ : Subgroup (aux_sym_5458 g)} (hcov : MvpolySubgroupComplexStruct6 h S Γ) (hconn : IsConnected S) (R : MatrixComplexStruct g p) {q q' : aux_sym_953 g d e} (hq : q ∈ S)
    (hq' : q' ∈ S) : R.K q.2.1 - R.K q'.2.1 ∈ Submodule.span ℝ ((fun γ => aux_sym_3459 (R.ρ γ)) '' Γ) := by
  have e1 : ∀ {T : Type} [CommRing T] (A M : Matrix p p T), (A ⊗ₖ (1 : Matrix p p T)) *ᵥ (fun y => M y.1 y.2) =
      fun y => (A * M) y.1 y.2 := fun A M => funext fun y => by rw [← transpose_one, eq_of_matrix_lem_402, mul_one]
  obtain ⟨R', r1, r2⟩ : ∃ R' : MatrixComplexStruct g (p × p), (∀ γ, R'.ρ γ = R.ρ γ ⊗ₖ (1 : Matrix p p ℤ)) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ) := ⟨aux_sym_2441 R (triv g p), fun _ => rfl, fun v =>
    (congrArg (_ + ·) (kronecker_zero (1 : Matrix p p ℝ))).trans (add_zero _)⟩
  have := key g d e h S Γ hcov hconn _ R' (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ))
    (fun γ hγ b hb => (Submodule.span_le (p := (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ)).comap
      (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨δ, hδ, rfl⟩
        refine Submodule.subset_span ⟨γ * δ, mul_mem hγ hδ, ?_⟩
        rw [mulVecLin_apply, r1, e1, ← map_mul]) hb) q hq q' hq' _ (Submodule.subset_span ⟨1, one_mem Γ, rfl⟩)
  have e2 : ∀ A : Matrix p p ℝ, (A ⊗ₖ (1 : Matrix p p ℝ)) *ᵥ (fun y => (R.ρ 1 y.1 y.2 : ℝ)) = fun y => A y.1 y.2 :=
    fun A => (e1 A (aux_sym_3459 (R.ρ 1))).trans (by rw [map_one, matrix_eq_lem_192, mul_one])
  rw [sub_mulVec, r2, r2, e2, e2] at this
  exact submodule_mem_of_matrix_lem _ _ this
end aux_sym_2706

open aux_sym_2706 in
theorem aux_sym_1932 : auxDef_1393 := by
  intro u1 aux_sym_8753 key g d e _ _ h S Γ hcov hconn p _ _ R q hq q' hq'
  obtain ⟨R', r1, r2⟩ : ∃ R' : MatrixComplexStruct g (p × p), (∀ γ, aux_sym_3459 (R'.ρ γ) = aux_sym_3459 (R.ρ γ) ⊗ₖ (aux_sym_3459 (R.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ)ᵀ + (1 : Matrix p p ℝ) ⊗ₖ (-R.K v)ᵀ :=
    ⟨aux_sym_2441 R (aux_decl_343 u1 aux_sym_8753 R), fun γ => eq_of_matrix_lem_279 (R.ρ γ) (R.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  obtain ⟨l, hl, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (aux_sym_4183 key hcov hconn R' hq hq')
  have h2 : ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ l.support, l γ • (aux_sym_3459 (R.ρ γ) * b * aux_sym_3459 (R.ρ γ⁻¹)) := fun b => Matrix.ext fun i j => by
    have e2 := congrArg (fun M => (M *ᵥ fun y : p × p => b y.1 y.2) (i, j)) h1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, smul_mulVec, sub_mulVec, add_mulVec,
      Pi.sub_apply, Pi.add_apply, r1, r2, eq_of_matrix_lem_402, Finset.sum_apply, Pi.smul_apply, mul_one, one_mul, mul_neg,
      Matrix.neg_apply] at e2
    simp only [sub_mul, mul_sub, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, e2]
    ring
  refine ⟨l.support, l, fun γ hγ => hl hγ, fun b => ?_⟩
  have h3 := congrArg (· * b) (h2 1)
  simp only [mul_one, one_mul, sub_self, zero_mul, ← aux_eq_lem_7753, ← map_mul, mul_inv_cancel, map_one, matrix_eq_lem_192,
    Finset.sum_mul, smul_mul_assoc] at h3
  simp only [h2, smul_sub, Finset.sum_sub_distrib, ← h3, sub_zero]

end aux_sym_6671.aux_sym_298
