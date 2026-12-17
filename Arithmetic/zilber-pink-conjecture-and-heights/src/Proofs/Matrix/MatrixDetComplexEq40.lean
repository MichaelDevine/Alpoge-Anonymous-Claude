import Proofs.Matrix.MatrixDetSubmodule10
import Proofs.Matrix.MatrixDetComplex32
import Proofs.Matrix.MatrixDetTrace31

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.P
open Matrix Complex aux_sym_2281.B aux_sym_2281.MatrixDetNs56
open aux_sym_6671.N (AuxNs120 complexDef_122 aux_sym_8136 auxDef_11238)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem aux_sym_5116 (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def aux_decl_406 (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem aux_lem_31598 (h : P * P = P) (M N : Matrix κ κ ℂ) : aux_decl_406 P (M * P * N) = aux_decl_406 P M * aux_decl_406 P N := by
  simp only [aux_decl_406, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, aux_sym_5116 h, mul_one, one_mul]
  abel
theorem aux_eq_lem_3567 (h : P * M * P = P * N * P) : aux_decl_406 P M = aux_decl_406 P N := by rw [aux_decl_406, h, aux_decl_406]
theorem aux_eq_lem_16056 (h : P * M * P = P) : aux_decl_406 P M = 1 := by rw [aux_decl_406, h, add_sub_cancel]
theorem aux_decl_178 (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure aux_sym_8306 (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem aux_sym_8306.det (h : aux_sym_8306 P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (aux_decl_406 P (g' * M * g)).det = (aux_decl_406 P (g' * g)).det * (aux_decl_406 Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : aux_decl_406 P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [aux_decl_406, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : aux_decl_406 Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, aux_decl_406, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← aux_lem_31598 h.p]
  refine congrArg _ (aux_eq_lem_3567 ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem aux_sym_8306.aux_decl_130 (h : aux_sym_8306 P Q g) (e : P * g' * Q = P * g') : aux_decl_406 P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [aux_decl_406, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem aux_sym_8306.aux_decl_76 (h : aux_sym_8306 P Q g) (e : P * g' * Q = P * g') :
    (aux_decl_406 P (g' * g)).det • Q = g * (adjugate (aux_decl_406 P (g' * g)) * (P * g')) := by
  have := h.aux_decl_130 e
  generalize aux_decl_406 P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : AuxStruct54} {x y y' : aux_sym_3583 D.n ℝ} {g g' : aux_sym_5046 D.n ℂ}

theorem aux_eq_lem_5369 (y : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y = aux_sym_9701 (ad D.L ℝ y) := by
  ext p q; simp [AuxStruct54.aux_sym_905, aux_sym_135, ad, Matrix.sum_apply]
theorem aux_eq_lem_9843 (y : aux_sym_3583 D.n ℝ) : D.aux_sym_68 y = aux_sym_297 (D.aux_sym_905 y) := by rw [AuxStruct54.aux_sym_68, aux_sym_297, sq]; module
theorem aux_sym_283 (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_sym_4150 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem aux_sym_3044 (h : y ∈ D.X) : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := by rw [aux_eq_lem_5369]; exact aux_sym_8728 (aux_sym_283 h)
theorem aux_eq_lem_6851 (h : y ∈ D.X) : D.aux_sym_905 y * D.aux_sym_68 y = I • D.aux_sym_68 y := by rw [aux_eq_lem_9843]; exact aux_eq_lem_15873 (aux_sym_3044 h)
theorem aux_eq_lem_1925 (h : y ∈ D.X) : D.aux_sym_68 y * D.aux_sym_905 y = I • D.aux_sym_68 y := by
  rw [← aux_eq_lem_6851 h, aux_eq_lem_9843, aux_sym_297]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem eq_of_complex_lem_565 {W : aux_sym_5046 D.n ℂ} (e : D.aux_sym_905 y * W = I • W) : D.aux_sym_68 y * W = W := by rw [aux_eq_lem_9843]; exact aux_eq_lem_1168 e
theorem aux_eq_lem_9013 (h : y ∈ D.X) : D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y := eq_of_complex_lem_565 (aux_eq_lem_6851 h)
theorem aux_sym_1303 (h : y ∈ D.X) {w : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ w = I • w) : ad D.L ℂ w * D.aux_sym_68 y = 0 := aux_decl_178 (aux_sym_3044 h) (Or.inl (by
  have := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) w
  rw [← AuxStruct54.aux_sym_905, e, aux_eq_lem_15803, map_smul, ← aux_eq_lem_15803] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, aux_eq_lem_6851 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem aux_sym_10261 (h : y ∈ D.X) {w : aux_sym_3583 D.n ℂ} (e : D.pm y *ᵥ w = w) : D.aux_sym_68 y * D.e2 w = D.aux_sym_68 y := by
  have c := aux_sym_3044 h
  rw [pow_three] at c
  have a : D.aux_sym_905 y * D.pm y = -I • D.pm y := by
    simp only [AuxStruct54.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) w
  rw [← AuxStruct54.aux_sym_905, show D.aux_sym_905 y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], aux_eq_lem_15803, map_smul, ← aux_eq_lem_15803] at this
  have z : D.aux_sym_68 y * ad D.L ℂ w = 0 := aux_decl_178 (aux_sym_3044 h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, aux_eq_lem_1925 h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [AuxStruct54.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem aux_sym_192 (hx : x ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g x y) : aux_sym_8306 (D.aux_sym_68 x) (D.aux_sym_68 y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.aux_sym_905 y = ad D.L ℂ (aux_sym_135 y - g *ᵥ aux_sym_135 x) + ad D.L ℂ (g *ᵥ aux_sym_135 x) := by
    rw [aux_eq_lem_15803, aux_eq_lem_15803, ← map_add, sub_add_cancel]; rfl
  generalize aux_sym_135 y - g *ᵥ aux_sym_135 x = w at e s
  have z := aux_sym_1303 hy (w := w) (by rw [← e, mulVec_mulVec, aux_eq_lem_6851 hy, smul_mulVec])
  have b : D.aux_sym_905 x * (g⁻¹ * D.aux_sym_68 y) = I • (g⁻¹ * D.aux_sym_68 y) := by
    rw [← Matrix.mul_smul, ← aux_eq_lem_6851 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.aux_sym_905 x * _) a.1,
      ← mul_assoc g, AuxStruct54.aux_sym_905, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := aux_sym_1303 hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, aux_eq_lem_9013 hx, aux_eq_lem_9013 hy, eq_of_complex_lem_565 ?_, eq_of_complex_lem_565 b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← AuxStruct54.aux_sym_905, aux_eq_lem_6851 hx,
    Matrix.mul_smul]

variable (D) in
def aux_sym_92 (M : aux_sym_5046 D.n ℂ) : aux_sym_5046 D.n ℂ := (aux_sym_9261 D.L ℂ)⁻¹ * (Mᴴ * aux_sym_9261 D.L ℂ)
theorem aux_sym_5271 : IsUnit (aux_sym_9261 D.L ℂ).det := (det_ne_zero_lem_7 D.mem).isUnit
theorem aux_lem_10103 (M N : aux_sym_5046 D.n ℂ) : aux_sym_92 D (M * N) = aux_sym_92 D N * aux_sym_92 D M := by
  simp only [aux_sym_92, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ aux_sym_5271]
theorem aux_lem_14571 (M N : aux_sym_5046 D.n ℂ) : aux_sym_92 D (M + N) = aux_sym_92 D M + aux_sym_92 D N := by simp only [aux_sym_92, conjTranspose_add, mul_add, add_mul]
theorem aux_eq_lem_8576 (c : ℂ) (M : aux_sym_5046 D.n ℂ) : aux_sym_92 D (c • M) = star c • aux_sym_92 D M := by
  simp only [aux_sym_92, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem aux_eq_lem_2873 (M : aux_sym_5046 D.n ℂ) : aux_sym_92 D (-M) = -aux_sym_92 D M := by simp only [aux_sym_92, conjTranspose_neg, mul_neg, neg_mul]
theorem aux_lem_22058 : aux_sym_92 D 1 = 1 := by rw [aux_sym_92, conjTranspose_one, one_mul, nonsing_inv_mul _ aux_sym_5271]
theorem det_lem_23 (M : aux_sym_5046 D.n ℂ) : ‖(aux_sym_92 D M).det‖ = ‖M.det‖ := by
  rw [aux_sym_92, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ aux_sym_5271, mul_one, det_conjTranspose, norm_star]
theorem complex_eq_lem_455 (Z : aux_sym_3583 D.n ℂ) : aux_sym_92 D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [aux_sym_92, e, eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ aux_sym_5271, aux_eq_lem_15803, aux_eq_lem_15803, map_neg]
theorem aux_eq_lem_472 (y : aux_sym_3583 D.n ℝ) : star (aux_sym_135 y) = aux_sym_135 y := funext fun _ => conj_ofReal _
theorem aux_eq_lem_16452 (y : aux_sym_3583 D.n ℝ) : aux_sym_92 D (D.aux_sym_68 y) = D.aux_sym_68 y := by
  have e : aux_sym_92 D (D.aux_sym_905 y) = -D.aux_sym_905 y := by rw [AuxStruct54.aux_sym_905, complex_eq_lem_455, aux_eq_lem_472, aux_eq_lem_15803, map_neg, aux_eq_lem_15803]
  simp [AuxStruct54.aux_sym_68, sq, aux_eq_lem_2873, aux_eq_lem_8576, aux_lem_14571, aux_lem_10103, e]
theorem eq_of_complex_lem_149 (Z : aux_sym_3583 D.n ℂ) : aux_sym_92 D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [AuxStruct54.e2, sq, aux_lem_14571, aux_eq_lem_8576, aux_lem_10103, aux_lem_22058, complex_eq_lem_455, star_inv₀, star_ofNat]
theorem det_lem_63 (y : aux_sym_3583 D.n ℝ) (M : aux_sym_5046 D.n ℂ) : ‖(aux_decl_406 (D.aux_sym_68 y) (aux_sym_92 D M)).det‖ = ‖(aux_decl_406 (D.aux_sym_68 y) M).det‖ := by
  rw [← det_lem_23 (aux_decl_406 _ M)]
  simp only [aux_decl_406, sub_eq_add_neg, aux_lem_14571, aux_lem_10103, aux_eq_lem_2873, aux_lem_22058, aux_eq_lem_16452, mul_assoc]
theorem aux_sym_8306.aux_sym_92 (h : aux_sym_8306 (D.aux_sym_68 x) (D.aux_sym_68 y) g) : D.aux_sym_68 x * aux_sym_92 D g * D.aux_sym_68 y = D.aux_sym_68 x * aux_sym_92 D g := by
  simpa only [aux_lem_10103, aux_eq_lem_16452] using congrArg (P.aux_sym_92 D) h.a

variable (D) in
abbrev E (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := D.e2 (D.co D.y₀ y)
theorem eq_of_complex_lem_1033 (g : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 g y = (aux_decl_406 (D.aux_sym_68 D.y₀) (g * E D y)).det := by
  rw [aux_decl_406, ← mul_assoc]; rfl
theorem aux_lem_5700 (y : aux_sym_3583 D.n ℝ) : aux_decl_156 D y = ‖(aux_decl_406 (D.aux_sym_68 D.y₀) (aux_sym_92 D (E D y) * E D y)).det‖ := by
  rw [← eq_of_complex_lem_1033, eq_of_complex_lem_149]; rfl
theorem aux_eq_lem_10405 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : AuxNs120 D (aux_sym_364 D γ) ∧ aux_sym_92 D (aux_sym_364 D γ) * aux_sym_364 D γ = 1 ∧
    ∀ y ∈ D.X, complexDef_122 D (aux_sym_364 D γ) y (aux_sym_47 γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [aux_sym_92, show (aux_sym_364 D γ)ᴴ = (aux_sym_7426 ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (aux_eq_lem_15457 h)).trans (nonsing_inv_mul _ aux_sym_5271)
  · rw [show aux_sym_135 (aux_sym_47 γ y) = aux_sym_364 D γ *ᵥ aux_sym_135 y from funext fun i => by simp [aux_sym_135, aux_sym_47, aux_sym_364, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238)
include ch aux_sym_1524
theorem aux_sym_7565 (hy : y ∈ D.X) : AuxNs120 D (E D y) ∧ complexDef_122 D (E D y) D.y₀ y ∧ D.aux_sym_68 D.y₀ * E D y = D.aux_sym_68 D.y₀ :=
  have h := ((ch D).1 _ aux_sym_4150).2 y hy
  ⟨(aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_sym_4150).2.1 _ h.1), h.2.1, aux_sym_10261 aux_sym_4150 h.1⟩
theorem aux_lem_6142 (hy : y ∈ D.X) : aux_sym_8306 (D.aux_sym_68 D.y₀) (D.aux_sym_68 y) (E D y) := aux_sym_192 aux_sym_4150 (aux_sym_7565 ch aux_sym_1524 hy).1 (aux_sym_7565 ch aux_sym_1524 hy).2.1
theorem aux_sym_9366 (hy : y ∈ D.X) : D.aux_sym_68 D.y₀ * D.aux_sym_68 y = (E D y)⁻¹ * D.aux_sym_68 y := by
  rw [← (aux_lem_6142 ch aux_sym_1524 hy).b, ← aux_sym_5116 (aux_sym_7565 ch aux_sym_1524 hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (aux_lem_6142 ch aux_sym_1524 hy).u]
theorem aux_lem_2414 (hy : y ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g y y') :
    g * E D y * D.aux_sym_68 D.y₀ = E D y' * D.aux_sym_68 D.y₀ * (g * E D y) * D.aux_sym_68 D.y₀ := by
  have e : D.aux_sym_68 y' * (g * E D y * D.aux_sym_68 D.y₀) = g * E D y * D.aux_sym_68 D.y₀ := by
    rw [mul_assoc, ← (aux_lem_6142 ch aux_sym_1524 hy).a, ← mul_assoc g, aux_sym_5116 (aux_sym_192 hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.aux_sym_68 D.y₀), mul_assoc (E D y'), aux_sym_9366 ch aux_sym_1524 t.1,
    mul_nonsing_inv_cancel_left _ _ (aux_lem_6142 ch aux_sym_1524 t.1).u]
theorem aux_eq_lem_16433 (hy : y ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g y y') (g' : aux_sym_5046 D.n ℂ) :
    D.aux_sym_9256 (g' * g) y = D.aux_sym_9256 g' y' * D.aux_sym_9256 g y := by
  rw [eq_of_complex_lem_1033, eq_of_complex_lem_1033, eq_of_complex_lem_1033, ← det_mul, ← aux_lem_31598 (aux_eq_lem_9013 aux_sym_4150)]
  refine congrArg _ (aux_eq_lem_3567 ?_)
  simpa only [mul_assoc] using congrArg (D.aux_sym_68 D.y₀ * g' * ·) (aux_lem_2414 ch aux_sym_1524 hy a t)
theorem norm_eq_lem_96 (hy : y ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g y y') :
    ‖D.aux_sym_9256 (aux_sym_92 D (E D y) * aux_sym_92 D g * g) y‖ = aux_decl_156 D y' * ‖D.aux_sym_9256 g y‖ ^ 2 := by
  have e := congrArg (aux_sym_92 D) (aux_lem_2414 ch aux_sym_1524 hy a t)
  rw [aux_lem_10103 _ (D.aux_sym_68 _), aux_lem_10103 _ (D.aux_sym_68 _), aux_lem_10103 (_ * D.aux_sym_68 _), aux_lem_10103 _ (D.aux_sym_68 _), aux_eq_lem_16452] at e
  rw [aux_eq_lem_16433 ch aux_sym_1524 hy a t, norm_mul, sq, ← mul_assoc, aux_lem_5700, eq_of_complex_lem_1033 g y, eq_of_complex_lem_1033, ← aux_lem_10103]
  congr 1
  rw [← det_lem_63 _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← aux_lem_31598 (aux_eq_lem_9013 aux_sym_4150)]
  refine congrArg _ (congrArg _ (aux_eq_lem_3567 ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.aux_sym_68 D.y₀) e
theorem det_norm_eq_lem_6 (hy : y ∈ D.X) : aux_decl_156 D y * ‖(aux_decl_406 (D.aux_sym_68 D.y₀) (D.aux_sym_68 y)).det‖ = 1 := by
  have e := congrArg (aux_sym_92 D) (aux_sym_7565 ch aux_sym_1524 hy).2.2
  have i := (aux_lem_6142 ch aux_sym_1524 hy).aux_decl_130 (aux_lem_6142 ch aux_sym_1524 hy).aux_sym_92
  rw [aux_lem_10103, aux_eq_lem_16452] at e
  rw [← aux_sym_9366 ch aux_sym_1524 hy, aux_decl_406, add_mul, sub_mul, aux_sym_5116 (aux_eq_lem_9013 aux_sym_4150), one_mul, sub_self, add_zero, mul_assoc, aux_sym_5116 (aux_eq_lem_9013 aux_sym_4150)] at i
  rw [aux_lem_5700, ← norm_mul, ← det_mul, ← aux_lem_31598 (aux_eq_lem_9013 aux_sym_4150), aux_eq_lem_16056, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.aux_sym_68 _), i, mul_assoc, e, aux_eq_lem_9013 aux_sym_4150]
theorem aux_lt_lem_909 (hy : y ∈ D.X) : 0 < aux_decl_156 D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((det_norm_eq_lem_6 ch aux_sym_1524 hy).trans_ne one_ne_zero))
theorem aux_eq_lem_14987 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) :
    aux_decl_156 D (aux_sym_47 γ y) * ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ ^ 2 = aux_decl_156 D y := by
  rw [← norm_eq_lem_96 ch aux_sym_1524 hy (aux_eq_lem_10405 h).1 ((aux_eq_lem_10405 h).2.2 y hy), mul_assoc, (aux_eq_lem_10405 h).2.1, mul_one, eq_of_complex_lem_1033, aux_lem_5700]

end aux_sym_6671.aux_sym_10665.P
