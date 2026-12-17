import Proofs.Matrix.MatrixDetSubalgebraDefs
import Proofs.Matrix.MatrixComplexEqZero
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero12

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex Filter Topology
open aux_sym_6671.aux_sym_298 (aux_sym_211 complex_deriv_eq_lem_10)
open aux_sym_6671.aux_sym_2962.AuxNs2466 (eq_of_complex_lem_8 aux_sym_209)
variable {D : AuxStruct54} (K : aux_sym_2962.AuxStruct76 D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : aux_sym_5046 D.n ℂ) (v : Fin K.N → ℂ)

def aux_sym_3836 : Fin K.N → ℂ := ∑ i, aux_sym_1133 (aux_sym_211 t) v ((aux_sym_211 t v)⁻¹ᵀ i) i
def aux_sym_4369 : aux_sym_3583 D.n ℂ := aux_sym_2 K *ᵥ (2 : ℂ) • aux_sym_3836 K t v
def aux_sym_10943 : aux_sym_5046 D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (aux_sym_4369 K t v)
def complexDef_623 : aux_sym_5046 D.n ℂ := D.e2 (-aux_sym_4369 K t v) * D.e2 (-(K.B *ᵥ v))
def aux_sym_8367 : aux_sym_10920 D (Fin K.N) := D.e2 (K.B *ᵥ v) * (aux_sym_2 K * (aux_sym_211 t v)ᵀ)
def aux_sym_1699 := aux_sym_4202 K e (aux_sym_10943 K t v) (aux_sym_211 t v) (aux_sym_211 t v)⁻¹
def auxDef_7178 := matrixComplexDef_89 K e Ψ (aux_sym_10943 K t v) (complexDef_623 K t v) (aux_sym_211 t v) (aux_sym_211 t v)⁻¹
def aux_sym_1797 (r : Fin K.N) := auxDef_7178 K t e Ψ v * aux_sym_1133 (aux_sym_1699 K t e) v ((aux_sym_211 t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem aux_eq_lem_2314 {x : aux_sym_3583 D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [AuxStruct54.e2, aux_eq_lem_14178, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem aux_lem_26208 (u : Fin K.N → ℂ) : ad D.L ℂ (aux_sym_2 K *ᵥ u) ^ 3 = 0 := aux_lem_10768 fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (aux_sym_298.aux_sym_9507.aux_sym_9490 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_298.aux_sym_9507.aux_sym_8728 D.mem)
    (aux_sym_298.aux_sym_9507.shift (eq_of_complex_lem_147 K u)) b)
theorem complex_eq_zero_lem_9 (u : Fin K.N → ℂ) : ad D.L ℂ (aux_sym_2 K *ᵥ u) * aux_sym_2 K = 0 ∧ K.A * ad D.L ℂ (aux_sym_2 K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (aux_sym_2 K *ᵥ u) * aux_sym_2 K = 0 := by
    have := aux_sym_5116 (aux_sym_10665.P.aux_sym_1303 aux_sym_10665.P.aux_sym_4150 (eq_of_complex_lem_147 K u)) (aux_sym_2 K)
    rwa [aux_eq_lem_7912, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← complex_eq_lem_727, Matrix.mul_assoc, ← neg_neg (aux_sym_9261 D.L ℂ * _), ← aux_eq_lem_351, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem aux_eq_lem_12569 : aux_sym_10943 K t v * aux_sym_2 K = D.e2 (K.B *ᵥ v) * aux_sym_2 K ∧ K.A * complexDef_623 K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := complex_eq_zero_lem_9 K ((2 : ℂ) • aux_sym_3836 K t v)
  refine ⟨?_, ?_⟩
  · rw [aux_sym_10943, Matrix.mul_assoc]; congr 1
    simp only [AuxStruct54.e2, aux_sym_4369, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [complexDef_623, ← Matrix.mul_assoc]; congr 1
    simp only [AuxStruct54.e2, aux_sym_4369, sq, aux_eq_lem_14178, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, aux_sym_5116 b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem aux_eq_lem_14699 : aux_sym_3334 (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ aux_sym_1133 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((aux_sym_5248 D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem aux_decl_102 {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (aux_sym_3724 : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (aux_sym_211 t v).det ≠ 0) (n' : (aux_sym_211 t (f v)).det ≠ 0) {ι : Type} {z : aux_sym_5046 D.n ℂ}
    {A : (Fin K.N → ℂ) → aux_sym_10920 D ι} (a : aux_sym_3334 A v) (a' : aux_sym_3334 A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    aux_sym_1133 A (f v) ((aux_sym_211 t (f v))⁻¹ᵀ r) = z * aux_sym_1133 A v ((aux_sym_211 t v)⁻¹ᵀ r) := by
  have c : aux_sym_211 t (f v) *ᵥ fderiv ℂ f v ((aux_sym_211 t v)⁻¹ᵀ r) = aux_sym_211 t v *ᵥ (aux_sym_211 t v)⁻¹ᵀ r := funext fun b => by
    rw [← complex_deriv_eq_lem_10, ← complex_deriv_eq_lem_10, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) aux_sym_3724]
    rfl
  have c' := congrArg ((aux_sym_211 t (f v))⁻¹ *ᵥ ·) c
  simp only [← aux_sym_139, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← deriv_eq_lem_19 a' aux_sym_3724, eq_of_nhds_lem_7 h, ((aux_sym_3334.const z).mul a).2, eq_zero_of_matrix_lem_41, Matrix.zero_mul, zero_add]
variable (aux_sym_1524 : N.auxDef_11238)
include aux_sym_1524
theorem aux_lem_613 : aux_sym_10576 D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((aux_sym_1524 D).1 _ (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K v))).2, aux_eq_lem_2314 (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K v))⟩
theorem aux_sym_283 (m : aux_sym_7899 e Ψ) (n : (aux_sym_211 t v).det ≠ 0) : aux_sym_3628 e (aux_sym_10943 K t v) (complexDef_623 K t v) (aux_sym_211 t v) (aux_sym_211 t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.aux_sym_2 K).2.1, zero_mulVec])
  have b := m.e2 (x := aux_sym_4369 K t v) (by rw [aux_sym_4369, mulVec_mulVec, (m.aux_sym_2 K).1, zero_mulVec])
  exact ⟨(aux_lem_613 K aux_sym_1524).1.mul ((aux_sym_1524 D).1 _ (aux_lem_26208 K _)).2, by
    rw [aux_sym_10943, complexDef_623, mul_assoc, aux_sym_5116 (aux_eq_lem_2314 (x := aux_sym_4369 K t v) (aux_lem_26208 K _)), one_mul, (aux_lem_613 K aux_sym_1524).2], nonsing_inv_mul _ n.isUnit,
    by rw [aux_sym_10943, aux_sym_5116 a.1, b.1], by rw [aux_sym_10943, mul_assoc, b.2, a.2]⟩
theorem aux_sym_6275 : aux_sym_3334 (fun w => D.e2 (K.B *ᵥ w)) v ∧ aux_sym_1133 (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← aux_eq_lem_5927, aux_sym_2962.AuxNs2466.aux_lem_3051 (eq_of_complex_lem_8 K _) (eq_of_complex_lem_8 K _), aux_eq_zero_lem_1359]
  have z := aux_sym_2962.AuxNs2466.aux_sym_9805 c (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)) (by rw [← aux_sym_5935, ← mulVec_add, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
    (by rw [← aux_sym_6328, ← mulVec_sub, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
  obtain ⟨a, a'⟩ := aux_eq_lem_14699 K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : aux_sym_5046 D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [AuxStruct54.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := aux_sym_1133 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    aux_sym_1133 (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem aux_sym_4711 (a : aux_sym_3334 (aux_sym_211 t) v) : aux_sym_3334 (aux_sym_8367 K t) v ∧ aux_sym_1133 (aux_sym_8367 K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (aux_sym_2 K * (aux_sym_211 t v)ᵀ) + aux_sym_2 K * (aux_sym_1133 (aux_sym_211 t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (aux_sym_3334.const (aux_sym_2 K)).mul (B := fun w => (aux_sym_211 t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (aux_sym_6275 K aux_sym_1524 (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (aux_sym_6275 K aux_sym_1524).2, eq_zero_of_matrix_lem_41, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem aux_lem_68 (a : aux_sym_3334 (aux_sym_211 t) v) (n : (aux_sym_211 t v).det ≠ 0) :
    aux_sym_10943 K t v *ᵥ aux_sym_135 D.y₀ = (-2 * I) • ∑ i, (aux_sym_1133 (aux_sym_8367 K t) v ((aux_sym_211 t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (aux_sym_1133 (aux_sym_8367 K t) v ((aux_sym_211 t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • aux_sym_135 D.y₀ + aux_sym_2 K *ᵥ aux_sym_3836 K t v) := by
    rw [← sum_eq_lem_718 K (nonsing_inv_mul _ n.isUnit), aux_sym_3836, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(aux_sym_4711 K aux_sym_1524 a).2]; rfl
  have c : ad D.L ℂ (aux_sym_4369 K t v) *ᵥ aux_sym_135 D.y₀ = -I • aux_sym_4369 K t v := by rw [aux_eq_lem_10312, neg_smul]; exact congrArg _ (eq_of_complex_lem_147 K _)
  rw [b, aux_sym_10943, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [AuxStruct54.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, aux_sym_6513, aux_sym_4369, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem complex_eq_lem_21 : (aux_sym_8367 K t v)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_211 t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((aux_lem_613 K aux_sym_1524 (v := v)).1.aux_sym_9261 (aux_lem_613 K aux_sym_1524).2)
  simp only [mul_assoc, (aux_lem_613 K aux_sym_1524).2, mul_one] at this
  simp only [aux_sym_8367, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, aux_sym_5116 (complex_eq_lem_727 K)]
variable (ch : N.aux_sym_8136)
include ch
theorem aux_sym_4638 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) : (D.aux_sym_68 y *ᵥ x = x ↔ ∃ u, aux_sym_10943 K t (K.cd y) *ᵥ aux_sym_2 K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ complexDef_623 K t (K.cd y) *ᵥ x = 0) := by
  have i := (aux_lem_613 K aux_sym_1524 (v := K.cd y)).2
  have m := aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 hy
  have c := (aux_sym_2962.AuxNs2466.aux_sym_216 (RingHom.id ℂ) aux_sym_10665.P.aux_sym_4150 (aux_sym_10665.P.aux_sym_7565 ch aux_sym_1524 hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (aux_sym_10943 K t _), mulVec_mulVec _ K.A, aux_eq_lem_12569 K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * aux_sym_9261 D.L ℂ) *ᵥ ((aux_sym_10665.P.E D y)⁻¹ * D.aux_sym_68 y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, complex_eq_lem_81, mulVec_mulVec, mul_assoc, m.b, aux_sym_5116 (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← aux_eq_lem_7912, ← Matrix.mul_assoc, mulVec_mulVec, aux_sym_5116 m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (aux_sym_10665.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← aux_eq_lem_13427, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.aux_sym_1303.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem eq_of_complex_analytic_lem_8 (aux_sym_822 : aux_sym_2962.aux_sym_7375) {τ : Fin K.N → aux_sym_3583 D.n ℝ → ℂ} {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (aux_sym_47 γ x) = τ b x)
    (aux_sym_6589 : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (aux_sym_47 γ (K.pt v)))) :
    aux_sym_8367 K (fun b w => τ b (K.pt w)) (K.cd (aux_sym_47 γ (K.pt v))) = aux_sym_10665.aux_sym_364 D γ * aux_sym_8367 K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨aux_sym_7014, -, aux_sym_2634⟩ := aux_sym_10665.P.aux_eq_lem_10405 g
  obtain ⟨hy, ev⟩ := K.bij.1 v aux_sym_6589
  have hy' := (aux_sym_2634 _ hy).1
  have u := mul_nonsing_inv _ aux_sym_7014.1
  have k : (aux_sym_8367 K (fun b w => τ b (K.pt w)) (K.cd (aux_sym_47 γ (K.pt v))))ᵀ * aux_sym_9261 D.L ℂ * aux_sym_10665.aux_sym_364 D γ =
      (aux_sym_8367 K (fun b w => τ b (K.pt w)) v)ᵀ * aux_sym_9261 D.L ℂ := by
    rw [complex_eq_lem_21 K aux_sym_1524, complex_eq_lem_21 K aux_sym_1524]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((aux_sym_822 D K _ aux_sym_7014 _ hy _ (aux_sym_2634 _ hy)).2.2.2 0 (τ b) ((aux_sym_2962.AuxNs2466.complex_analytic_iff_lem K hy').2 (a' b))).2 x
    have q : (fun w => aux_sym_2962.aux_decl_659 D (aux_sym_10665.aux_sym_364 D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds aux_sym_6589] with w hw
      have hx := (K.bij.1 w hw).1
      rw [aux_sym_2962.aux_decl_659, (aux_sym_822 D K _ aux_sym_7014 _ hx _ (aux_sym_2634 _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [aux_sym_2962.AuxNs2466.complex_deriv_lem_99 K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, aux_sym_2962.aux_decl_659,
      (aux_sym_822 D K _ aux_sym_7014 _ hy _ (aux_sym_2634 _ hy)).1, aux_sym_2962.AuxNs2466.complex_deriv_lem_99 K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← complex_deriv_eq_lem_10]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (aux_sym_10576.aux_sym_9261 aux_sym_7014.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((aux_sym_10665.aux_sym_364 D γ)⁻¹ * (aux_sym_9261 D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, aux_sym_5116 u, one_mul, aux_sym_5336, Matrix.mul_one] at this
  exact transpose_injective this

end aux_sym_4729.AuxNs475.AuxStruct153
