import Proofs.Matrix.MatrixDetFinrankEqZero5
import Proofs.Matrix.MatrixDetLinearMapEq19
import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.MvPolynomial.MvpolyMatrixDet216
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixTraceComplexEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open Filter Topology
section
variable {g : ℕ} {τ σ : aux_sym_3628 g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem complex_eq_lem_185 : aux_sym_267 (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem aux_sym_2376 (h : τ.IsSymm) : (aux_sym_1179 τ)ᴴ * J (Fin g) ℂ = aux_sym_9036 (aux_sym_2528 τ) ∧ (aux_sym_1179 τ)ᵀ * J (Fin g) ℂ = aux_sym_9036 τ := by
  have : τᴴ = aux_sym_2528 τ := by rw [conjTranspose, h.eq]; rfl
  rw [aux_sym_1179, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [aux_sym_9036]
theorem aux_lem_28021 (σ τ : aux_sym_3628 g) : aux_sym_9036 σ * aux_sym_1179 τ = τ - σ := by rw [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem aux_sym_7358 (h : τ ∈ aux_sym_5808 g) : aux_sym_267 (aux_sym_822 τ) * aux_sym_267 (aux_sym_822 τ) = -1 ∧ aux_sym_267 (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ ∧ aux_sym_9036 τ * aux_sym_267 (aux_sym_822 τ) = -I • aux_sym_9036 τ ∧
    aux_sym_9036 (aux_sym_2528 τ) * aux_sym_267 (aux_sym_822 τ) = I • aux_sym_9036 (aux_sym_2528 τ) := by
  obtain ⟨aux_sym_7167, aux_sym_4350, -, -, aux_sym_725⟩ := (aux_lem_18853 g).1 τ h
  have e : aux_sym_267 (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ := (aux_sym_725 _).2 rfl
  have k : J (Fin g) ℂ * aux_sym_267 (aux_sym_822 τ) = -((aux_sym_267 (aux_sym_822 τ))ᵀ * J (Fin g) ℂ) := by
    rw [← complex_eq_lem_185, ← aux_sym_9078.AuxNs6879.eq_of_matrix_lem_840, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right aux_sym_4350]
  refine ⟨by rw [← map_mul, aux_sym_7167, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (aux_sym_2376 h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (aux_sym_2376 h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (aux_sym_267 (aux_sym_822 τ))ᵀ = (aux_sym_267 (aux_sym_822 τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem aux_decl_178 {κ : Type} {Y : Matrix κ (aux_sym_6975 g) ℂ} {J N : AuxNs196 g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem eq_of_matrix_complex_lem_234 {κ : Type} {Y : Matrix (aux_sym_6975 g) κ ℂ} (h : aux_sym_9036 τ * Y = 0) : Y = aux_sym_1179 τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [aux_sym_1179, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem aux_sym_3937 {κ : Type} {Y : Matrix κ (aux_sym_6975 g) ℂ} (h : Y * aux_sym_1179 τ = 0) : Y = Y.toCols₁ * aux_sym_9036 τ := by
  rw [← fromCols_toCols Y, aux_sym_1179, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [aux_sym_9036, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem aux_eq_lem_1978 (τ : aux_sym_3628 g) : (τ - aux_sym_2528 τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - aux_sym_2528 τ = (2 * I) • aux_sym_267 (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [aux_sym_9078.AuxNs6879.eq_of_matrix_lem_385]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem det_ne_zero_lem_6 (h : τ ∈ aux_sym_5808 g) : (τ - aux_sym_2528 τ).det ≠ 0 := by
  rw [aux_eq_lem_1978]; simp [h.2.det_pos.ne']
theorem aux_sym_10069 {M : AuxNs196 g ℝ} {W : aux_sym_3628 g} (h : aux_sym_267 M * aux_sym_1179 τ = aux_sym_1179 σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : aux_sym_3628 g, (aux_sym_1179 τ).map (starRingEnd ℂ) = aux_sym_1179 (aux_sym_2528 τ) := fun τ => by
    ext (i | i) j <;> simp [aux_sym_1179, aux_sym_2528, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (aux_sym_267 M).map (starRingEnd ℂ) = aux_sym_267 M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : aux_sym_267 M * fromCols (aux_sym_1179 τ) (aux_sym_1179 (aux_sym_2528 τ)) = fromCols (aux_sym_1179 σ) (aux_sym_1179 (aux_sym_2528 σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [aux_sym_1179, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    aux_eq_lem_1978, show (aux_sym_267 M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem det_complex_of_matrix_lem_18 {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x x' y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}
theorem aux_decl_26 (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.aux_decl_65 D.L y, Lie.AuxNs3026 D.L y b = x ∧ D.co y x = Lie.aux_sym_6817 D.L y b := by
  obtain ⟨b, m, rfl⟩ := (aux_lem_25823 _ D.L y (aux_sym_10142 hy)).1.surjOn ((aux_eq_lem_12938 hy).ge hx)
  exact ⟨b, m, rfl, ((aux_lem_31058 D y hy).2.2 b m).1⟩
theorem aux_eq_lem_14891 (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := aux_decl_26 hy hx
  obtain ⟨b', -, rfl, h'⟩ := aux_decl_26 hy hx'
  rw [← aux_eq_lem_8471 y b, ← h, e, h', aux_eq_lem_8471]
theorem aux_sym_6847 (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [AuxStruct54.co, (eq_of_complex_lem_859 (s := 0) (by rw [aux_eq_lem_7300, e, zero_smul, aux_lem_28124, map_zero])).1]
  simp
theorem aux_sym_680 (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (aux_lem_25823 _ D.L y (aux_sym_10142 hy)).2.1.is_linear_image (f := Lie.aux_sym_6817 D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (aux_decl_26 hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((aux_lem_31058 D y hy).2.2 b m).2.1, ((aux_lem_31058 D y hy).2.2 b m).1⟩
  · simp only [Lie.aux_sym_6817, Lie.aux_sym_1028, mulVec_add, aux_lem_28124, map_add, smul_add]
    abel
  · simp only [Lie.aux_sym_6817, Lie.aux_sym_1028, mulVec_smul, aux_lem_28124, map_smul, smul_add, smul_comm c I]
theorem aux_sym_10587 (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((aux_lem_6194 D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem aux_sym_9828 {M : aux_sym_5046 D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = aux_sym_135 a + I • aux_sym_135 b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [aux_sym_135, mul_comm I]⟩

def aux_sym_9299 (r : Fin D.n → AuxNs196 g ℚ) : aux_sym_3583 D.n ℂ →ₗ[ℂ] AuxNs196 g ℂ := Fintype.linearCombination ℂ fun k => aux_sym_9701 (r k)
def aux_sym_3178 (r : Fin D.n → AuxNs196 g ℚ) : aux_sym_3583 D.n ℝ →ₗ[ℝ] AuxNs196 g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem aux_eq_lem_11820 (x : aux_sym_3583 D.n ℝ) : aux_sym_74 D r x = aux_sym_3178 r x := rfl
theorem aux_eq_lem_2764 (x : aux_sym_3583 D.n ℝ) : aux_sym_267 (aux_sym_3178 r x) = aux_sym_9299 r (aux_sym_135 x) := by
  ext i j
  simp [aux_sym_3178, aux_sym_9299, Fintype.linearCombination_apply, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_385, Matrix.sum_apply, toR, aux_sym_9701, aux_sym_135]
theorem complex_eq_lem_452 (M : AuxNs196 g ℝ) : aux_sym_267 ((2 : ℝ) • M) = (2 : ℂ) • aux_sym_267 M := by rw [two_smul, two_smul, map_add]
abbrev aux_decl_322 (l : aux_sym_5046 D.n ℚ) : aux_sym_5046 D.n ℂ := (aux_sym_1372 l).map ofReal

variable (h : aux_sym_8690 D l r τ B q)
include h
theorem aux_lem_153 : A.Is D.L D.L (aux_sym_1372 l) (aux_sym_1372 l) := ⟨(aux_eq_lem_15563 l l).symm.trans ((congrArg aux_sym_4062 h.inv.2.1).trans aux_eq_lem_4667), aux_eq_lem_6556 h.inv.1.2.2⟩
theorem aux_eq_lem_14110 (a : aux_sym_1372 l *ᵥ x = x) (b : aux_sym_1372 l *ᵥ v = v) : aux_sym_1372 l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [aux_sym_10576.aux_sym_1028 (aux_lem_153 h).h, a, b]
theorem aux_sym_139 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (x : aux_sym_3583 D.n ℝ) : D.co y (aux_sym_1372 l *ᵥ x) = aux_decl_322 l *ᵥ D.co y x := by
  have := (aux_lem_153 h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem aux_decl_371 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (hx : x ∈ D.X) (e : aux_decl_322 l *ᵥ D.co y x = D.co y x) : x ∈ aux_sym_4831 D (aux_sym_1372 l) :=
  ⟨hx, aux_eq_lem_14891 hy.1 (h.inv.1.2.2.2 x hx) hx ((aux_sym_139 h hy x).trans e)⟩
theorem aux_sym_178 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : τ y ∈ aux_sym_5808 g := let ⟨_, _, _, _, k⟩ := h.aux_sym_5619; (k y hy).1
theorem aux_eq_lem_3631 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_sym_1372 l *ᵥ v = v) :
    aux_sym_822 (τ y) * aux_sym_3178 r v - aux_sym_3178 r v * aux_sym_822 (τ y) = (2 : ℝ) • aux_sym_3178 r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, aux_sym_7014, aux_sym_619, k⟩ := h.aux_sym_5619
  have c : ζ * aux_sym_3178 r v = aux_sym_3178 r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (aux_sym_619 A a).2.2.2 v b) ζ aux_sym_7014).eq
  rw [(k y hy).2, ← aux_eq_lem_11820 (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, aux_eq_lem_11820 v]
  abel
theorem aux_sym_3635 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_822 (τ x) - aux_sym_822 (τ y) = (2 : ℝ) • aux_sym_3178 r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.aux_sym_5619
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, aux_eq_lem_11820, aux_eq_lem_11820]
theorem eq_zero_of_complex_lem_103 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_decl_322 l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.aux_sym_905 y *ᵥ ξ = s • ξ) :
    aux_sym_267 (aux_sym_822 (τ y)) * aux_sym_9299 r ξ = s • aux_sym_9299 r ξ ∧ aux_sym_9299 r ξ * aux_sym_9299 r ξ = 0 := by
  refine wt (aux_sym_7358 (aux_sym_178 h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := aux_sym_9828 b
  have k : ∀ v, aux_sym_1372 l *ᵥ v = v → aux_sym_267 (aux_sym_822 (τ y)) * aux_sym_9299 r (aux_sym_135 v) - aux_sym_9299 r (aux_sym_135 v) * aux_sym_267 (aux_sym_822 (τ y)) = (2 : ℂ) • aux_sym_9299 r (D.aux_sym_905 y *ᵥ aux_sym_135 v) :=
    fun v b => by rw [aux_eq_lem_7300, ← aux_eq_lem_2764, ← aux_eq_lem_2764, ← map_mul, ← map_mul, ← map_sub, aux_eq_lem_3631 h hy b, complex_eq_lem_452]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_decl_322 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    aux_sym_9036 (aux_sym_2528 (τ y)) * aux_sym_9299 r ξ = 0 ∧ (1 - aux_sym_9299 r ξ) * (1 + aux_sym_9299 r ξ) = 1 := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := eq_zero_of_complex_lem_103 h hy b (neg_ne_zero.2 I_ne_zero) ((AuxStruct23.aux_lem_1767 (aux_sym_10142 hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨aux_decl_178 (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (aux_sym_7358 (aux_sym_178 h hy)).2.2.2) aux_sym_5336, by
    linear_combination (norm := noncomm_ring) -aux_sym_5555⟩
theorem aux_sym_56 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_decl_322 l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(aux_sym_139 h hy x).symm.trans (congrArg _ hx.2), (((aux_lem_6194 D).1 y hy.1).2 x hx.1).1⟩
theorem aux_eq_zero_lem_61 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_9036 (τ x) * ((1 + aux_sym_9299 r (D.co y x)) * aux_sym_1179 (τ y)) = 0 := by
  obtain ⟨b, p⟩ := aux_sym_56 h hx hy
  have t := (((aux_lem_6194 D).1 y hy.1).2 x hx.1).2.1.2
  rw [aux_lem_23687 ((AuxStruct23.aux_lem_1767 (aux_sym_10142 hy.1)).1.1 ⟨_, p⟩)] at t
  have k := aux_decl_178 I_ne_zero (aux_sym_7358 (aux_sym_178 h hx)).2.2.1 (eq_zero_of_complex_lem_103 h hx (ξ := aux_sym_135 x - (aux_sym_135 y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, aux_sym_10665.P.aux_eq_lem_6851 hx.1, smul_mulVec])).1
  have d := congrArg (fun M => aux_sym_9036 (τ x) * aux_sym_267 M * aux_sym_1179 (τ y)) (aux_sym_3635 h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub aux_sym_267, complex_eq_lem_452, aux_eq_lem_2764, aux_lem_28124, map_sub (linearMapComplexDef_12 _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (aux_sym_7358 (aux_sym_178 h hx)).2.2.1, Matrix.mul_assoc _ (aux_sym_267 (aux_sym_822 (τ y))), (aux_sym_7358 (aux_sym_178 h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem aux_sym_8472 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : ∃ W : aux_sym_3628 g, (1 + aux_sym_9299 r (D.co y x)) * aux_sym_1179 (τ y) = aux_sym_1179 (τ x) * W ∧
    (τ x - aux_sym_2528 (τ y)) * W = τ y - aux_sym_2528 (τ y) := by
  refine ⟨_, eq_of_matrix_complex_lem_234 (aux_eq_zero_lem_61 h hx hy), ?_⟩
  rw [← aux_lem_28021, Matrix.mul_assoc, ← eq_of_matrix_complex_lem_234 (aux_eq_zero_lem_61 h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (aux_sym_56 h hx hy).1 (aux_sym_56 h hx hy).2).1,
    add_zero, Matrix.mul_one, aux_lem_28021]
theorem det_ne_zero_lem_38 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : (τ x - aux_sym_2528 (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := aux_sym_8472 h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact det_ne_zero_lem_6 (aux_sym_178 h hy))
theorem aux_sym_5811 (k : aux_sym_8323) (i j : Fin g) : ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (aux_sym_4831 D (aux_sym_1372 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AuxStruct23.aux_sym_5811 D), by simp [e]⟩
  let W : aux_sym_3583 D.n ℂ → aux_sym_3628 g := fun ξ => ((1 + aux_sym_9299 r ((2 : ℂ)⁻¹ • (ξ + aux_decl_322 l *ᵥ ξ))) * aux_sym_1179 (τ y)).toRows₂
  have aux_sym_4404 : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, aux_sym_9299, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have aux_sym_5336 : ∀ ξ, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), D.co y x = (2 : ℂ)⁻¹ • (ξ + aux_decl_322 l *ᵥ ξ) → (τ x - aux_sym_2528 (τ y)) * W ξ = τ y - aux_sym_2528 (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := aux_sym_8472 h hx hy
      simp only [W, ← e, v1]
      rwa [aux_sym_1179, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have aux_sym_5555 : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := aux_sym_680 hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, aux_sym_139 h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + aux_decl_322 l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - aux_sym_2528 (τ y)).det) ?_
    rw [← det_mul, aux_sym_5336 _ z (aux_decl_371 h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (aux_lem_153 h).aux_sym_4538, one_mulVec, add_comm])) e]
    exact det_ne_zero_lem_6 (aux_sym_178 h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => aux_sym_2528 (τ y) i j + ((τ y - aux_sym_2528 (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((det_complex_of_matrix_lem_18 aux_sym_4404).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 aux_sym_5555))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (det_complex_of_matrix_lem_18 fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, aux_sym_4404 _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (aux_sym_5336 (D.co y x) x hx (by rw [(aux_sym_56 h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (aux_sym_5555 x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem aux_sym_2745 (k : aux_sym_8323) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) {f f' : aux_sym_3583 D.n ℝ → ℂ} (a : D.aux_sym_8435 f) (a' : D.aux_sym_8435 f')
    (b : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', aux_sym_1323, aux_sym_1492⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := aux_sym_56 h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ aux_sym_4831 D (aux_sym_1372 l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, aux_decl_371 h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (aux_sym_1492 z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (aux_sym_6847 (aux_sym_6513 y)).symm
  have aux_sym_4684 : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((aux_sym_680 hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (aux_sym_10587 hy.1 c2)
    ((p1.comp aux_sym_4684.differentiableOn fun _ => id).div (aux_sym_1323.comp aux_sym_4684.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← aux_sym_1492 y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← aux_sym_1492 y hy.1, ← p2 x hx.1, ← aux_sym_1492 x hx.1] using this
theorem ext1 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_decl_322 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : aux_sym_3583 D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have aux_sym_4684 : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp aux_sym_4684).analyticAt z) (fun z _ => (a'.comp aux_sym_4684).analyticAt z) (z₀ := 0)
    (mem_of_superset ((aux_sym_10587 hy.1 p).mem_nhds ⟨y, hy.1, (aux_sym_6847 (aux_sym_6513 y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (aux_decl_371 h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end aux_sym_6671.aux_sym_10278.R
