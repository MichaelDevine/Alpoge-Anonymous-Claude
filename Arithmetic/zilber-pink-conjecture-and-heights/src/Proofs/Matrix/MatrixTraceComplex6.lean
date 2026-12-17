import Proofs.Matrix.MatrixDetTraceEqZero7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex
open aux_sym_6671.aux_sym_298.aux_sym_9507 (aux_eq_lem_4368 complex_eq_lem_656 eq_of_complex_lem_819 eq_of_complex_lem_411 eq_of_complex_lem_754 aux_eq_lem_10497)
variable {D : AuxStruct54} {N : ℕ}

abbrev aux_sym_10920 (D : AuxStruct54) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev aux_sym_8737 (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem aux_sym_5336 : aux_sym_9261 D.L ℂ * (aux_sym_9261 D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (det_ne_zero_lem_7 D.mem).isUnit
theorem aux_sym_5555 : (aux_sym_9261 D.L ℂ)⁻¹ * aux_sym_9261 D.L ℂ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit
theorem aux_sym_5116 {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem aux_sym_139 {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem aux_sym_233 {M : aux_sym_5046 N ℝ} (h : M.PosDef) {x : aux_sym_3583 N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : aux_sym_10920 D (Fin N))
def aux_sym_255 : aux_sym_10920 D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : aux_sym_10920 D (aux_sym_8737 N) := fromCols (fromCols s τ) (aux_sym_255 s τ)
def R' : aux_sym_10920 D (aux_sym_8737 N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((aux_sym_255 s τ).submatrix id Prod.swap)
def S' : aux_sym_5046 D.n ℂ := R s τ * ((R' s τ)ᵀ * aux_sym_9261 D.L ℂ)
variable {s τ} {z z' e : aux_sym_5046 D.n ℂ}
theorem aux_eq_lem_882 (M : aux_sym_10920 D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem aux_eq_lem_2070 (h : aux_sym_10576 D.L z) : aux_sym_255 (z * s) (z * τ) = z * aux_sym_255 s τ :=
  Matrix.ext fun i p => (congrFun (h.aux_sym_1028 (τᵀ p.1) (sᵀ p.2)) i).symm
theorem aux_eq_lem_10700 (h : aux_sym_10576 D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, aux_eq_lem_2070 h, aux_eq_lem_882, Matrix.mul_smul, and_self]
theorem aux_eq_lem_2381 (h : aux_sym_10576 D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.aux_sym_9261 u
  simp only [S', aux_eq_lem_10700 h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem complex_eq_lem_246 : eᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * e := aux_lem_10768 fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => aux_lem_10768 fun p q => by
    rw [aux_eq_lem_10312, mulVec_mulVec, ← c, ← mulVec_mulVec, aux_eq_lem_10312, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, a, a, c, mul_assoc]
theorem complex_eq_zero_lem_4 (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * aux_sym_9261 D.L ℂ * e = 0 := by
  have m : e * aux_sym_255 s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← aux_sym_139, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← complex_eq_lem_246 c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, aux_eq_lem_882, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem eq_of_complex_lem_891 (aux_sym_3129 : e * D.aux_sym_905 D.y₀ = 0) {r : aux_sym_5046 D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * aux_sym_9261 D.L ℂ * z = aux_sym_9261 D.L ℂ)
    (aux_sym_3994 : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : aux_sym_5046 D.n ℂ, D.aux_sym_905 D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have aux_sym_9791 : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have aux_sym_9445 : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * aux_sym_9261 D.L ℂ * P = 0 := by
      have : Pᴴ * aux_sym_9261 D.L ℂ * z = Pᴴ * aux_sym_9261 D.L ℂ := by
        conv_lhs => rw [← aux_sym_9791, conjTranspose_mul, aux_sym_9445, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.aux_sym_6532 D.y₀).map ofReal = -(aux_sym_9261 D.L ℂ * (1 + (2 : ℂ) • D.aux_sym_905 D.y₀ ^ 2)) := by
      rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_278, two_smul, AuxStruct54.aux_sym_6532, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have aux_sym_1492 : Pᴴ * ((D.aux_sym_6532 D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (aux_sym_233 (x := Pᵀ j) D.mem.2 (congrFun (congrFun aux_sym_1492 j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, aux_sym_3994, one_mul, mul_one]
  have a0 : D.aux_sym_905 D.y₀ * e = 0 := (c _).symm.trans aux_sym_3129
  have := st e (by rw [cm, aux_sym_5116 a0, zero_mul]) (st _ (by rw [cm, aux_sym_5116 cm, mul_assoc, aux_sym_5116 a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : aux_sym_2962.AuxStruct76 D) {J J' : aux_sym_5046 K.N ℂ}
def aux_sym_2 : aux_sym_10920 D (Fin K.N) := (aux_sym_9261 D.L ℂ)⁻¹ * K.Aᵀ
theorem complex_eq_lem_727 : (aux_sym_2 K)ᵀ * aux_sym_9261 D.L ℂ = K.A := by
  rw [aux_sym_2, transpose_mul, transpose_nonsing_inv, aux_eq_lem_13520, Matrix.mul_assoc, aux_sym_5555, Matrix.mul_one, transpose_transpose]
theorem aux_eq_lem_13427 : K.A * D.pm D.y₀ = K.A := by rw [← K.aux_sym_1303.2, aux_sym_5116 K.aux_sym_1303.1, Matrix.one_mul]
theorem aux_eq_lem_16074 : (D.pm D.y₀)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * D.aux_sym_68 D.y₀ := by
  have := congrArg transpose (aux_sym_2962.AuxNs2466.complex_eq_lem_464 (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, aux_eq_lem_13520, transpose_transpose] at this; exact this.symm
theorem complex_eq_lem_81 : aux_sym_2 K * (K.Bᵀ * aux_sym_9261 D.L ℂ) = D.aux_sym_68 D.y₀ := by
  rw [aux_sym_2, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.aux_sym_1303.2, aux_eq_lem_16074, aux_sym_5116 aux_sym_5555, Matrix.one_mul]
theorem complex_eq_lem_674 : K.Bᵀ * aux_sym_9261 D.L ℂ * aux_sym_2 K = 1 := by
  rw [aux_sym_2, Matrix.mul_assoc, aux_sym_5116 aux_sym_5336, Matrix.one_mul, ← transpose_mul, K.aux_sym_1303.1, transpose_one]
theorem aux_eq_lem_7912 : D.aux_sym_68 D.y₀ * aux_sym_2 K = aux_sym_2 K := by rw [← complex_eq_lem_81 K, Matrix.mul_assoc, complex_eq_lem_674, Matrix.mul_one]
theorem eq_of_complex_lem_147 (u : Fin K.N → ℂ) : D.aux_sym_905 D.y₀ *ᵥ aux_sym_2 K *ᵥ u = I • aux_sym_2 K *ᵥ u := by
  rw [← aux_eq_lem_7912, ← mulVec_mulVec]; exact eq_of_complex_lem_411 D.mem _
theorem aux_sym_1307 (u : Fin K.N → ℂ) : D.aux_sym_905 D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact eq_of_complex_lem_819 D.mem _
theorem eq_zero_of_complex_lem_166 {x : aux_sym_3583 D.n ℂ} (h : D.aux_sym_905 D.y₀ *ᵥ D.aux_sym_905 D.y₀ *ᵥ x = I • D.aux_sym_905 D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← aux_eq_lem_13427, ← mulVec_mulVec, aux_eq_lem_4368, h, sub_self, smul_zero, mulVec_zero]
theorem aux_eq_lem_14302 : K.A * R (aux_sym_2 K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (aux_sym_2 K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (eq_zero_of_complex_lem_166 K (x := aux_sym_2 K *ᵥ J j) (by
    rw [eq_of_complex_lem_147, mulVec_smul, eq_of_complex_lem_147])) i
  have m : K.A * aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (eq_zero_of_complex_lem_166 K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ aux_sym_2 K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ aux_sym_2 K *ᵥ J p.2) (aux_eq_lem_5927 (L := D.L) (aux_sym_135 D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← AuxStruct54.aux_sym_905.eq_1, aux_sym_1307, aux_sym_8511, sub_mulVec, ← mulVec_mulVec, eq_of_complex_lem_147, mulVec_smul, smul_mulVec, neg_smul, aux_eq_lem_14178,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, aux_sym_5116 K.aux_sym_1303.1, Matrix.one_mul]
theorem complex_lem_92 (x : aux_sym_3583 D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ (aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ aux_sym_2 K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← aux_eq_lem_8861, aux_eq_lem_10312, neg_dotProduct, neg_neg, aux_eq_lem_3627, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← complex_eq_lem_727, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem sum_eq_lem_718 : ∑ i, (aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • aux_sym_135 D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← aux_sym_5555, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.aux_sym_905 D.y₀ * D.aux_sym_905 D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(aux_sym_9261 D.L ℂ * (ad D.L ℂ u * (aux_sym_9261 D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← aux_eq_lem_351, mul_assoc, aux_sym_5336, mul_one]
    have := trace_transpose (D.aux_sym_905 D.y₀ * D.aux_sym_905 D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, AuxStruct54.aux_sym_905, a, neg_mul, mul_neg, neg_neg, mul_assoc, aux_sym_5116 aux_sym_5555, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, aux_sym_5555, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, aux_eq_lem_3627, trace_eq_lem_82]
  simp only [complex_lem_92]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, aux_sym_5116 j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.aux_sym_1303.2, AuxStruct54.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, AuxStruct54.aux_sym_905]
  simp only [smul_eq_mul]; ring
theorem trace_complex_eq_lem_5 : S' (aux_sym_2 K * Jᵀ) (K.B * J') = (aux_sym_9261 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.aux_sym_68 D.y₀) := by
  have m : aux_sym_9261 D.L ℂ * (aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J') * (((aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * aux_sym_9261 D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (aux_sym_9261 D.L ℂ * aux_sym_255 (aux_sym_2 K * Jᵀ) (K.B * J') : aux_sym_10920 D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← complex_lem_92, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← aux_eq_lem_13520, ← transpose_mul, aux_eq_lem_882]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.aux_sym_1303.2]
    simp only [Matrix.mul_assoc, aux_sym_5116 j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, aux_sym_5116 aux_sym_5555, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, aux_sym_5116 t, aux_sym_5116 j,
    Matrix.one_mul, complex_eq_lem_81, complex_eq_lem_727, K.aux_sym_1303.2]
  module
omit j

structure aux_sym_7899 (e Ψ : aux_sym_5046 D.n ℂ) : Prop where
  aux_sym_2758 : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  aux_sym_3129 : e * D.aux_sym_905 D.y₀ = 0
  aux_sym_6886 : Ψ * ((aux_sym_9261 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.aux_sym_68 D.y₀)) = 1
structure aux_sym_3628 (e g g' : aux_sym_5046 D.n ℂ) (J J' : aux_sym_5046 N ℂ) : Prop where
  hm : aux_sym_10576 D.L g
  gg : g * g' = 1
  aux_sym_4775 : J' * J = 1
  eg : e * g = e ∧ g * e = e
def aux_sym_4202 (e g : aux_sym_5046 D.n ℂ) (J J' : aux_sym_5046 K.N ℂ) : aux_sym_10920 D (aux_sym_8737 K.N ⊕ Fin D.n) := fromCols (R (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J'))) e
def matrixComplexDef_89 (e Ψ g g' : aux_sym_5046 D.n ℂ) (J J' : aux_sym_5046 K.N ℂ) : Matrix (aux_sym_8737 K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J')))ᵀ * aux_sym_9261 D.L ℂ * (g * Ψ * g')) e
def AuxNs78 : Matrix (aux_sym_8737 K.N ⊕ Fin D.n) (aux_sym_8737 K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def AuxNs238 : Matrix (aux_sym_8737 K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * aux_sym_9261 D.L ℂ) 0) 0) 0
theorem aux_eq_lem_9665 : AuxNs238 K * D.aux_sym_68 D.y₀ = AuxNs238 K := by
  simp only [AuxNs238, fromRows_mul, Matrix.zero_mul, ← complex_eq_lem_81 K, aux_sym_5116 (complex_eq_lem_674 K), Matrix.one_mul]

end aux_sym_4729.AuxNs475.AuxStruct153
