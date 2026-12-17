import Proofs.Matrix.MatrixSubmoduleComplexEqZero3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set
open aux_sym_2832 (aux_sym_267)
open NormedSpace (exp)
variable {n k : ℕ} {D : aux_sym_2482 n} {y y₀ v v' v₀ t Y : aux_sym_3583 n ℝ} {s s' s₀ μ μ₀ : aux_sym_3583 n ℂ} {a a' b : aux_sym_5046 n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : aux_sym_3583 n R}
theorem aux_eq_lem_5554 {M N : aux_sym_5046 n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := aux_eq_lem_4159 fun u => by
  rw [← aux_decl_456 (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (aux_lem_419 u), h _ _ (aux_sym_341 u), h _ _ (aux_sym_1112 u)]
theorem aux_lem_14463 (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := aux_eq_lem_5554 (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact aux_sym_231 (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact aux_lem_12509 h (aux_lem_12509 h (aux_lem_12509 h m)))
theorem aux_eq_zero_lem_516 (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := aux_eq_lem_5554 (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact aux_sym_231 (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact aux_lem_12509 h (aux_lem_12509 h' m))
theorem aux_sym_4026 (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using aux_lem_12509 h h'
theorem aux_sym_2047 (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := aux_lem_12509 (j := 1) (k := 1) h h'
theorem aux_eq_zero_lem_1544 (h : x ∈ G D R (k + 1)) : aux_sym_9261 D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (aux_sym_6175 (D := D) (R := R))
  simp only [← mulVec_mulVec, aux_iff_lem_718.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem eq_of_matrix_lem_338 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : aux_sym_3583 n ℝ) : aux_sym_267 A *ᵥ aux_sym_135 x = aux_sym_135 (A *ᵥ x) := (eq_of_matrix_lem_759 A x).symm
theorem complex_eq_lem_657 (x : aux_sym_3583 n ℝ) : aux_sym_267 (ad D.L ℝ x) = ad D.L ℂ (aux_sym_135 x) := (complex_eq_lem_106 x).symm
theorem complex_eq_lem_673 (x u : aux_sym_3583 n ℝ) : ad D.L ℂ (aux_sym_135 x) *ᵥ aux_sym_135 u = aux_sym_135 (ad D.L ℝ x *ᵥ u) := by rw [← complex_eq_lem_657, eq_of_matrix_lem_338]
theorem complex_eq_lem_705 : aux_sym_135 (aux_decl_221 ℝ D.w) = aux_decl_221 ℂ D.w := eq_of_ring_hom_lem_252 ofRealHom _
theorem aux_eq_lem_3313 : aux_sym_267 (1 : aux_sym_5046 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem eq_of_matrix_linear_map_lem_6 {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : aux_sym_3583 n ℂ) : f ∘ (aux_sym_267 A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [aux_sym_267, mulVec, dotProduct, ← real_smul]
theorem mem_of_linear_map_complex_lem_5 (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [aux_iff_lem_718, ← eq_of_matrix_linear_map_lem_6, show aux_sym_267 (W D ℝ) = W D ℂ from aux_eq_lem_2979 ofRealHom, aux_iff_lem_718.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem eq_of_complex_lem_1115 (x : aux_sym_3583 n ℂ) : x = aux_sym_135 (reLm ∘ x) + I • aux_sym_135 (imLm ∘ x) := funext fun i => by simp [aux_sym_135, mul_comm I]
theorem aux_iff_lem_921 : aux_sym_10576 D.L a ↔ aux_sym_10576 D.L (aux_sym_267 a) := ⟨fun h x => by
    have : ∀ u, aux_sym_267 a * ad D.L ℂ (aux_sym_135 u) = ad D.L ℂ (aux_sym_267 a *ᵥ aux_sym_135 u) * aux_sym_267 a := fun u => by rw [eq_of_matrix_lem_338, ← complex_eq_lem_657, ← complex_eq_lem_657, ← aux_lem_7235, h, aux_lem_7235]
    rw [eq_of_complex_lem_1115 x, mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => aux_lem_7522 (by rw [aux_lem_7235, aux_lem_7235, complex_eq_lem_657, complex_eq_lem_657, h, eq_of_matrix_lem_338])⟩
theorem aux_sym_10901 (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : aux_sym_267 a *ᵥ s = s := by
  rw [eq_of_complex_lem_1115 s, mulVec_add, mulVec_smul, eq_of_matrix_lem_338, eq_of_matrix_lem_338, f _ (mem_of_linear_map_complex_lem_5 _ h), f _ (mem_of_linear_map_complex_lem_5 _ h)]
def aux_sym_5656 (D : aux_sym_2482 n) (v : aux_sym_3583 n ℝ) : aux_sym_5046 n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem aux_eq_lem_14735 (v : aux_sym_3583 n ℝ) : aux_sym_267 (aux_sym_5656 D v) = e2 D (aux_sym_135 v) := by
  change ofRealHom.mapMatrix _ = _
  rw [aux_sym_5656, map_add, map_add, map_one, aux_eq_lem_11633, map_pow, e2, complex_eq_lem_106]; rfl
theorem eq_of_complex_lem_516 (h : ad D.L ℂ s ^ 3 = 0) : aux_sym_10576 D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨complex_lem_91 h, by rw [e2, e2, aux_eq_lem_14178]; exact aux_eq_lem_1726 h⟩
theorem aux_eq_lem_11338 (v : aux_sym_3583 n ℝ) : aux_sym_135 (-v) = -aux_sym_135 v := map_neg (linearMapComplexDef_12 n) v
theorem aux_eq_zero_lem_118 : aux_sym_135 (0 : aux_sym_3583 n ℝ) = 0 := map_zero (linearMapComplexDef_12 n)
theorem aux_eq_lem_11675 (h : v ∈ G D ℝ (k + 1)) : aux_sym_10576 D.L (aux_sym_5656 D v) ∧ aux_sym_5656 D v * aux_sym_5656 D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, aux_sym_5656 D v *ᵥ s = s :=
  ⟨aux_iff_lem_921.2 (aux_eq_lem_14735 (D := D) v ▸ (eq_of_complex_lem_516 (aux_lem_14463 (AuxNs378 h))).1), aux_lem_7522 (by rw [aux_lem_7235, aux_eq_lem_14735, aux_eq_lem_14735, aux_eq_lem_11338, (eq_of_complex_lem_516 (aux_lem_14463 (AuxNs378 h))).2, aux_eq_lem_3313]),
    fun s m => by simp [aux_sym_5656, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_sym_231 (show _ ∈ G D ℝ (k + 3) from aux_lem_12509 (k := 2) h m)]⟩
theorem complex_eq_lem_667 (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, aux_eq_zero_lem_516 h h, smul_zero, add_zero]
def m₀ (D : aux_sym_2482 n) (y : aux_sym_3583 n ℝ) : aux_sym_3583 n ℂ := -I • aux_sym_135 y - (2 : ℂ)⁻¹ • aux_decl_221 ℂ D.w
theorem complex_eq_lem_252 (y v : aux_sym_3583 n ℝ) (s : aux_sym_3583 n ℂ) : aux_sym_6220 D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (aux_sym_135 v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← aux_eq_lem_14735]
  exact congrArg (((1 + ad D.L ℂ s) * aux_sym_267 (aux_sym_5656 D v)) *ᵥ ·) (funext fun i => by simp [m₀, aux_sym_135, aux_decl_221, div_eq_inv_mul])
theorem complex_eq_lem_722 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : aux_sym_6220 D y v s = m₀ D y + (I • ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v + (2 : ℂ)⁻¹ • aux_sym_135 v) +
    ((I / 2) • ad D.L ℂ (aux_sym_135 v) *ᵥ ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v + s) := by
  obtain ⟨a, b, c⟩ := complex_eq_lem_154 h aux_sym_6589 hs
  rw [m₀, ← a, ← b, ← c, aux_decl_456]
theorem eq_of_complex_lem_99 (h : AuxNs94 D y) (hs : s ∈ G D ℂ 2) : aux_sym_6220 D y 0 s = m₀ D y + s := by simp [complex_eq_lem_722 h (zero_mem _) hs, aux_eq_zero_lem_118]
theorem complex_eq_lem_473 (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ aux_sym_6220 D y v s = aux_sym_6220 D y v (s' + s) := by
  rw [complex_eq_lem_252, complex_eq_lem_252, mulVec_mulVec, add_mul, mul_add, mul_add, aux_eq_zero_lem_516 hs' hs, aux_sym_5935]
  congr 1; noncomm_ring
theorem complex_eq_lem_732 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (aux_sym_135 v') *ᵥ aux_sym_6220 D y v s = aux_sym_6220 D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (aux_sym_135 v') *ᵥ aux_sym_135 v) := by
  have a := AuxNs378 (k := 0) h.1
  have b := AuxNs378 aux_sym_6589
  have c := AuxNs378 hv'
  have j := (aux_sym_211 _ _ _).symm.trans (aux_eq_lem_7754 (aux_sym_9502 h) (aux_sym_135 y) (aux_sym_2047 c b))
  rw [complex_eq_zero_lem_59 h, aux_eq_lem_10312 (_ *ᵥ _)] at j
  rw [complex_eq_lem_722 h aux_sym_6589 hs, complex_eq_lem_722 h (add_mem hv' aux_sym_6589) (add_mem hs (Submodule.smul_mem _ _ (aux_sym_2047 c b))), show aux_sym_135 (v' + v) = aux_sym_135 v' + aux_sym_135 v from
    map_add (linearMapComplexDef_12 n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, aux_eq_lem_3853 c,
    aux_eq_lem_10312 (aux_sym_135 v') (aux_sym_135 y), aux_sym_6513, aux_sym_5935, aux_sym_10300 c hs, aux_sym_10300 c (aux_sym_2047 b (aux_sym_4026 a b)), aux_sym_10300 c (aux_sym_2047 c (aux_sym_4026 a b)), aux_sym_10300 c (aux_sym_2047 c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem aux_sym_7487 (ha : aux_sym_10576 D.L a) (w : a *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    aux_sym_267 a *ᵥ aux_sym_6220 D y v s = aux_sym_6220 D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [complex_eq_lem_252, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (aux_sym_267 a), mulVec_sub (aux_sym_267 a),
    mulVec_smul (aux_sym_267 a), (aux_iff_lem_921.1 ha).aux_sym_1028, ← complex_eq_lem_705, eq_of_matrix_lem_338, w, aux_sym_10901 f hs]
theorem aux_lem_22736 (ha : aux_sym_10576 D.L a) (w : a *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [aux_iff_lem_718, ← mulVec_smul, ← aux_iff_lem_718.1 m, W, ha.aux_sym_1028, w]
theorem aux_lem_32988 (ha : aux_sym_10576 D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_267 a *ᵥ μ ∈ aux_sym_94 D μ₀)
    (m' : ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_267 a' *ᵥ μ ∈ aux_sym_94 D μ₀) : auxDef_4889 D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show aux_sym_267 a *ᵥ _ = μ by rw [mulVec_mulVec, ← aux_lem_7235, e, aux_eq_lem_3313, one_mulVec]⟩⟩
theorem aux_mem_lem_2342 (h : auxDef_4889 D μ₀ a) (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_267 a *ᵥ μ ∈ aux_sym_94 D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem aux_lem_273 (h : auxDef_4889 D μ₀ a) : auxDef_4889 D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine aux_lem_32988 (aux_sym_10576.aux_decl_130 h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => aux_mem_lem_2342 h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change aux_sym_267 _ *ᵥ aux_sym_267 a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← aux_lem_7235, e, aux_eq_lem_3313, one_mulVec]
theorem aux_sym_2164 (h : auxDef_4889 D μ₀ a) (h' : auxDef_4889 D μ₀ b) : auxDef_4889 D μ₀ (a * b) :=
  aux_lem_32988 (a' := b⁻¹ * a⁻¹) (aux_sym_10576.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [aux_lem_7235, ← mulVec_mulVec]; exact aux_mem_lem_2342 h (aux_mem_lem_2342 h' q))
    fun μ q => by rw [aux_lem_7235, ← mulVec_mulVec]; exact aux_mem_lem_2342 (aux_lem_273 h') (aux_mem_lem_2342 (aux_lem_273 h) q)
theorem aux_lem_2885 : auxDef_4889 D μ₀ 1 :=
  aux_lem_32988 (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [aux_eq_lem_3313]) (by simp [aux_eq_lem_3313])
theorem exp_eq_lem_39 (w : aux_sym_3053 D) (aux_sym_3415 : Y ∈ G D ℝ 0) (aux_sym_6754 : aux_sym_8248 D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨exp_eq_lem_73 (by rw [aux_eq_lem_3853 aux_sym_3415]; simp), fun s m => exp_eq_lem_73 (by rw [aux_eq_lem_7754 w _ m, aux_sym_6754]; simp)⟩
theorem exp_mem_lem_3 (aux_sym_3415 : Y ∈ G D ℝ 0) (aux_sym_6754 : aux_sym_8248 D ℝ Y = 0) (m : y ∈ aux_sym_7783 D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ aux_sym_7783 D y₀ := by
  rw [aux_sym_7783, connectedComponentIn_eq m]
  refine (isPreconnected_range ((continuous_exp_lem_8 (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := exp_eq_lem_39 (aux_sym_9502 (aux_sym_7783.aux_lem_276 m)) ((G D ℝ 0).smul_mem t aux_sym_3415) (by rw [aux_sym_8248, smul_dotProduct, ← aux_sym_8248, aux_sym_6754, smul_zero])
  exact aux_sym_8511 (L := D.L) t Y ▸ (aux_sym_8472 (exp_lem_16 _) (exp_eq_lem_88 _) this.1 this.2 (aux_sym_7783.aux_lem_276 m)).1
theorem exp_eq_zero_lem_9 (h : AuxNs94 D y₀) (m : y ∈ aux_sym_7783 D y₀) : ∃ Y ∈ G D ℝ 0, aux_sym_8248 D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := aux_decl_76 D
  obtain ⟨Z, -, -, e⟩ := (aux_lem_25823 k L' _ (A.aux_sym_8060 h)).2.2.2.2.2.1 _ (A.aux_lem_221 h m)
  obtain ⟨Y, aux_sym_3415, aux_sym_6754, rfl⟩ : ∃ Y ∈ G D ℝ 0, aux_sym_8248 D ℝ Y = 0 ∧ aux_sym_3042 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.aux_mem_lem_1226 Z) ((G D ℝ 0).smul_mem _ aux_sym_6643),
    by rw [aux_eq_lem_5002, aux_sym_1099 (aux_sym_9502 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.aux_sym_7481, A.aux_eq_lem_11462, smul_zero, sub_zero]⟩
  exact ⟨Y, aux_sym_3415, aux_sym_6754, (A.aux_lem_472 h).injOn m (exp_mem_lem_3 aux_sym_3415 aux_sym_6754 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.exp_eq_of_matrix_lem_4 (A.aux_decl_569 Y)]))⟩
section
variable (h : AuxNs94 D y₀) (aux_sym_6589 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h aux_sym_6589 hs
theorem of_complex_lem_550 (m : s ∈ G D ℂ 2) (q : μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 q
  exact (complex_iff_lem_17 h aux_sym_6589 hs).2 ⟨y, a, v, b, _, add_mem m c, complex_eq_lem_473 c m⟩
theorem aux_lem_33257 (m : v ∈ G D ℝ 1) : auxDef_4889 D (aux_sym_6220 D y₀ v₀ s₀) (aux_sym_5656 D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀), aux_sym_267 (aux_sym_5656 D v) *ᵥ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 q
    exact (complex_iff_lem_17 h aux_sym_6589 hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (aux_sym_2047 (AuxNs378 m) (AuxNs378 b))),
      by rw [aux_eq_lem_14735, complex_eq_lem_732 (aux_sym_7783.aux_lem_276 a) b c m]⟩
  exact aux_lem_32988 (aux_eq_lem_11675 m).1 (aux_eq_lem_11675 m).2.1 (aux_eq_lem_11675 m).2.2 (this _ m) (this _ (neg_mem m))
theorem aux_sym_2470 (m : t ∈ G D ℝ 2) : auxDef_4889 D (aux_sym_6220 D y₀ v₀ s₀) (aux_sym_5656 D t) :=
  aux_lem_32988 (aux_eq_lem_11675 m).1 (aux_eq_lem_11675 m).2.1 (aux_eq_lem_11675 m).2.2 (fun _ q => by rw [aux_eq_lem_14735, complex_eq_lem_667 (AuxNs378 m)]; exact of_complex_lem_550 h aux_sym_6589 hs (AuxNs378 m) q)
    fun _ q => by rw [aux_eq_lem_14735, complex_eq_lem_667 (AuxNs378 (neg_mem m))]; exact of_complex_lem_550 h aux_sym_6589 hs (AuxNs378 (neg_mem m)) q
theorem aux_lem_14435 (aux_sym_3415 : Y ∈ G D ℝ 0) (aux_sym_6754 : aux_sym_8248 D ℝ Y = 0) : auxDef_4889 D (aux_sym_6220 D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, aux_sym_8248 D ℝ Y = 0 → ∀ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀), aux_sym_267 (exp (ad D.L ℝ Y)) *ᵥ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀) :=
    fun Y aux_sym_3415 aux_sym_6754 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 q
      have := exp_eq_lem_39 (aux_sym_9502 h) aux_sym_3415 aux_sym_6754
      exact (complex_iff_lem_17 h aux_sym_6589 hs).2 ⟨_, exp_mem_lem_3 aux_sym_3415 aux_sym_6754 a, _, aux_lem_22736 (exp_lem_16 _) this.1 b, s, c, aux_sym_7487 (exp_lem_16 _) this.1 this.2 c⟩
  exact aux_lem_32988 (exp_lem_16 _) (exp_eq_lem_88 _) (exp_eq_lem_39 (aux_sym_9502 h) aux_sym_3415 aux_sym_6754).2 (this Y aux_sym_3415 aux_sym_6754)
    (aux_eq_lem_14178 (L := D.L) Y ▸ this _ (neg_mem aux_sym_3415) (by rw [aux_sym_8248, neg_dotProduct, ← aux_sym_8248, aux_sym_6754, neg_zero]))
end
theorem aux_sym_7533 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : aux_sym_267 (aux_sym_5656 D v) *ᵥ aux_sym_6220 D y 0 s = aux_sym_6220 D y v s := by
  rw [aux_eq_lem_14735, complex_eq_lem_732 h (zero_mem _) hs aux_sym_6589]; simp [aux_eq_zero_lem_118]
theorem aux_sym_5037 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : aux_sym_267 (aux_sym_5656 D (-v)) *ᵥ aux_sym_6220 D y v s = aux_sym_6220 D y 0 s := by
  rw [← aux_sym_7533 h aux_sym_6589 hs, mulVec_mulVec, ← aux_lem_7235, mul_eq_one_comm.1 (aux_eq_lem_11675 aux_sym_6589).2.1, aux_eq_lem_3313, one_mulVec]
theorem complex_eq_lem_223 (h₀ : μ₀ ∈ aux_sym_8060 D) (q : μ ∈ aux_sym_94 D μ₀) :
    ∃ a s, auxDef_4889 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (aux_sym_267 a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, aux_sym_6589, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 q
  obtain ⟨Y, aux_sym_3415, aux_sym_6754, rfl⟩ := exp_eq_zero_lem_9 h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := exp_eq_lem_39 (aux_sym_9502 h) aux_sym_3415 aux_sym_6754
  refine ⟨_, s - s₀, aux_sym_2164 (aux_lem_33257 h aux_sym_6589 hs b) (aux_sym_2164 (aux_lem_14435 h aux_sym_6589 hs aux_sym_3415 aux_sym_6754) (aux_lem_33257 h aux_sym_6589 hs (neg_mem (s := G D ℝ 1) aux_sym_6589))), m, ?_⟩
  change _ = _ *ᵥ aux_sym_6220 D y₀ v₀ s₀
  rw [← mulVec_mulVec, complex_eq_lem_473 hs m, sub_add_cancel, aux_lem_7235, aux_lem_7235, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_5037 h aux_sym_6589 c,
    aux_sym_7487 (exp_lem_16 _) this.1 this.2 c, mulVec_zero, aux_sym_7533 (aux_sym_7783.aux_lem_276 a) b c]
end AuxNs1671.S
