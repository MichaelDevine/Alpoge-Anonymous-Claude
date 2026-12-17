import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Matrix.MatrixDetLinearMap18
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubmoduleLinearMap110

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.A
open Matrix Complex aux_sym_6671.L
open W (aux_sym_10481 aux_sym_11009)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_sym_92 aux_decl_406 E aux_sym_4150 aux_sym_8370 aux_eq_lem_1843)
open Z.aux_sym_4567 (aux_eq_lem_13605 aux_eq_lem_5421 aux_lem_24750 aux_lem_4067 aux_sym_6450 aux_eq_lem_9659)

section
variable {n : ℕ} {L L' : MatrixSumStruct n} {g g' : aux_sym_5046 n ℝ} {a a' x : aux_sym_3583 n ℝ} {m : a ∈ aux_sym_8060 L} {m' : a' ∈ aux_sym_8060 L'}
structure Is (L L' : MatrixSumStruct n) (g g' : aux_sym_5046 n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.aux_sym_73 (x : aux_sym_3583 n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : aux_sym_3583 n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : MatrixSumStruct n} {k k' : aux_sym_5046 n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.aux_sym_94 (h : g *ᵥ a ∈ aux_sym_94 L' a') (m : a ∈ aux_sym_8060 L) (k : x ∈ aux_sym_94 L a) : g *ᵥ x ∈ aux_sym_94 L' a' := by
  rw [aux_sym_6671.aux_sym_94, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact aux_mem_lem_57 i.e' i.symm.h ((i.aux_sym_73 z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.aux_decl_16 (h : g *ᵥ a ∈ aux_sym_6671.aux_sym_94 L' a') (m : a ∈ aux_sym_8060 L) (m' : a' ∈ aux_sym_8060 L') : g' *ᵥ a' ∈ aux_sym_6671.aux_sym_94 L a :=
  i.symm.aux_sym_94 (a := g *ᵥ a) (by rw [i.aux_sym_73]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.aux_sym_9261 : gᵀ * aux_sym_9261 L' ℝ * g = aux_sym_9261 L ℝ := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.aux_sym_8639 (y v : aux_sym_3583 n ℝ) : aux_sym_8639 ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = aux_sym_8639 ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold aux_sym_10278.aux_sym_8639 AuxStruct54.aux_sym_6532
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.aux_sym_9261]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.aux_sym_4538 : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.aux_sym_4629 : aux_sym_5046 n ℂ →ₐ[ℂ] aux_sym_5046 n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.aux_sym_4538]
  map_mul' M N := by simp only [mul_assoc, aux_sym_10665.P.aux_sym_5116 i.symm.aux_sym_4538, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.aux_sym_4538]
lemma Is.aux_lem_11961 (M : aux_sym_5046 n ℂ) : i.aux_sym_4629 M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.eq_of_complex_lem_915 (M : aux_sym_5046 n ℂ) (v : aux_sym_3583 n ℂ) : i.aux_sym_4629 M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.aux_lem_11961, mul_assoc, i.symm.aux_sym_4538, mul_one]
lemma Is.det_eq_of_complex_lem_4 (M : aux_sym_5046 n ℂ) : (i.aux_sym_4629 M).det = M.det := by
  rw [i.aux_lem_11961, det_mul_comm, ← mul_assoc, i.symm.aux_sym_4538, one_mul]
lemma Is.aux_lem_9174 (M : aux_sym_5046 n ℂ) : (i.aux_sym_4629 M)⁻¹ = i.aux_sym_4629 M⁻¹ := by
  rw [i.aux_lem_11961, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.aux_sym_4538, inv_eq_left_inv i.aux_sym_4538, i.aux_lem_11961, mul_assoc]
lemma Is.aux_lem_29561 (h : aux_sym_5046 n ℝ) : (g * h * g').map ofReal = i.aux_sym_4629 (h.map ofReal) := by
  rw [i.aux_lem_11961]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.aux_decl_296 (Z : aux_sym_3583 n ℂ) : aux_sym_6671.ad L' ℂ (g.map ofReal *ᵥ Z) = i.aux_sym_4629 (aux_sym_6671.ad L ℂ Z) := by
  have r : ∀ x, aux_sym_6671.ad L' ℂ (g.map ofReal *ᵥ aux_sym_135 x) = i.aux_sym_4629 (aux_sym_6671.ad L ℂ (aux_sym_135 x)) := fun x => by
    rw [← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106, i.ad, i.aux_lem_29561]
  rw [show Z = aux_sym_135 (fun j => (Z j).re) + I • aux_sym_135 fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, r, r,
    map_add, map_smul]
lemma Is.pm (y : aux_sym_3583 n ℝ) : AuxStruct54.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.aux_sym_4629 (AuxStruct54.pm ⟨n, L, a, m⟩ y) := by
  simp only [AuxStruct54.pm, AuxStruct54.aux_sym_905, eq_of_matrix_lem_759, i.aux_decl_296, map_smul, map_sub, map_pow]
lemma Is.aux_sym_68 (y : aux_sym_3583 n ℝ) : AuxStruct54.aux_sym_68 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.aux_sym_4629 (AuxStruct54.aux_sym_68 ⟨n, L, a, m⟩ y) := by
  simp only [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, eq_of_matrix_lem_759, i.aux_decl_296, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : aux_sym_3583 n ℂ) : AuxStruct54.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.aux_sym_4629 (AuxStruct54.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [AuxStruct54.e2, i.aux_decl_296, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : aux_sym_3583 n ℝ) : AuxStruct54.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ AuxStruct54.co ⟨n, L, a, m⟩ y x := by
  unfold AuxStruct54.co
  rw [i.pm (m := m), i.pm (m := m), eq_of_matrix_lem_759, i.eq_of_complex_lem_915, ← map_one i.aux_sym_4629, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.aux_lem_9174, i.eq_of_complex_lem_915, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.aux_sym_9256 (M : aux_sym_5046 n ℂ) (x : aux_sym_3583 n ℝ) : AuxStruct54.aux_sym_9256 ⟨n, L', a', m'⟩ (i.aux_sym_4629 M) (g *ᵥ x) = AuxStruct54.aux_sym_9256 ⟨n, L, a, m⟩ M x := by
  subst b
  unfold AuxStruct54.aux_sym_9256
  rw [i.co (m := m), i.e2 (m := m), i.aux_sym_68 (m := m), ← map_one i.aux_sym_4629, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.det_eq_of_complex_lem_4,
    map_one]
lemma Is.aux_sym_6806 (y : aux_sym_3583 n ℝ) : aux_sym_6806 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.aux_sym_4629 (aux_sym_6806 ⟨n, L, a, m⟩ y) := by
  subst b
  unfold aux_sym_10665.aux_sym_6806
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => AuxStruct54.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.aux_sym_5811 {f : aux_sym_3583 n ℝ → ℂ} (h : AuxStruct54.aux_sym_8435 ⟨n, L', a', m'⟩ f) : AuxStruct54.aux_sym_8435 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.aux_sym_94 (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : AuxStruct54} {g g' : aux_sym_5046 D.n ℝ} {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_3583 D.n ℝ → ℂ}
lemma aux_lem_20006 (a : aux_sym_4497 D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma aux_lem_8443 (aux_sym_1771 : aux_sym_298.auxDef_11976) (a : aux_sym_4497 D g) (h : D.aux_sym_8435 f) : D.aux_sym_8435 fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  rw [aux_sym_10665.P.aux_sym_8271 c] at h ⊢
  have k := fun v aux_sym_6589 => c.bij.2 _ (a.2 _ (c.bij.1 v aux_sym_6589).1)
  exact (h.comp (fun v aux_sym_6589 => (Z.aux_sym_4567.complex_analytic_lem_14 c a aux_sym_6589).differentiableAt.differentiableWithinAt) fun v aux_sym_6589 => (k v aux_sym_6589).1).congr
    fun v aux_sym_6589 => congrArg f (k v aux_sym_6589).2.1.symm
lemma aux_eq_lem_9412 (M : aux_sym_5046 D.n ℂ) : aux_sym_92 D (aux_sym_92 D M) = M := by
  have k : (aux_sym_9261 D.L ℂ)ᴴ = aux_sym_9261 D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun aux_eq_lem_13520 i) j)
  simp only [aux_sym_92, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ aux_sym_10665.P.aux_sym_5271, mul_one, nonsing_inv_mul_cancel_left _ _ aux_sym_10665.P.aux_sym_5271]
lemma eq_of_complex_lem_982 (M : aux_sym_5046 D.n ℂ) (x y : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 (aux_sym_92 D (E D y) * aux_sym_92 D M) x = star (D.aux_sym_9256 (aux_sym_92 D (E D x) * M) y) := by
  have d : ∀ M, (aux_sym_92 D M).det = star M.det := fun M => by
    rw [aux_sym_92, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ aux_sym_10665.P.aux_sym_5271, mul_one, det_conjTranspose]
  rw [aux_sym_10665.P.eq_of_complex_lem_1033, aux_sym_10665.P.eq_of_complex_lem_1033, ← d]
  simp only [aux_decl_406, sub_eq_add_neg, aux_sym_10665.P.aux_lem_14571, aux_sym_10665.P.aux_lem_10103, aux_sym_10665.P.aux_eq_lem_2873, aux_sym_10665.P.aux_lem_22058, aux_sym_10665.P.aux_eq_lem_16452, mul_assoc, aux_eq_lem_9412]
lemma aux_eq_lem_9603 (y : aux_sym_3583 D.n ℝ) : aux_sym_6806 D y = aux_sym_92 D (E D y) := (aux_sym_10665.P.eq_of_complex_lem_149 _).symm
lemma aux_eq_lem_9954 (x y : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 (aux_sym_6806 D y) x = star (D.aux_sym_9256 (aux_sym_6806 D x) y) := by
  simpa only [aux_sym_10665.P.aux_lem_22058, mul_one, aux_eq_lem_9603] using eq_of_complex_lem_982 1 x y
lemma eq_of_complex_lem_163 (a : aux_sym_4497 D g) (hx : x ∈ D.X) (M : aux_sym_5046 D.n ℂ) : D.aux_sym_9256 (M * g.map ofReal) x = D.aux_sym_9256 M (g *ᵥ x) * aux_sym_10170 D g x :=
  aux_sym_10665.P.aux_eq_lem_16433 aux_lem_6194 aux_lem_11768 hx (aux_lem_24750 a.1) (aux_lem_4067 a hx) M
lemma aux_eq_lem_11187 (a : aux_sym_4497 D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.aux_sym_9256 (aux_sym_6806 D (g *ᵥ y)) (g *ᵥ x) * aux_sym_10170 D g x * star (aux_sym_10170 D g y) = D.aux_sym_9256 (aux_sym_6806 D y) x := by
  have e : aux_sym_92 D (g.map ofReal) * g.map ofReal = 1 := by
    rw [aux_sym_92, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.MatrixDetNs5.aux_eq_lem_10492 (aux_lem_24750 a.1), nonsing_inv_mul _ aux_sym_10665.P.aux_sym_5271]
  rw [← mul_one (aux_sym_6806 D y), ← e, ← mul_assoc, eq_of_complex_lem_163 a hx, aux_eq_lem_9603 y, eq_of_complex_lem_982, eq_of_complex_lem_163 a hy, ← aux_eq_lem_9603, star_mul', ← aux_eq_lem_9954, mul_right_comm]
lemma aux_eq_lem_10140 (cn : auxDef_10560) (hx : x ∈ D.X) : D.aux_sym_9256 (aux_sym_6806 D D.y₀) x = 1 := by
  rw [aux_sym_6806, aux_sym_10665.Y.aux_sym_6847, star_zero, neg_zero, aux_sym_10665.Y.aux_eq_lem_1009, aux_sym_10665.P.aux_eq_lem_13875 cn hx]
lemma aux_eq_lem_15060 (a : aux_sym_4497 D g) (hx : x ∈ D.X) : ‖aux_sym_10170 D g x‖ ^ 2 * aux_decl_156 D (g *ᵥ x) = aux_decl_156 D x := by
  rw [aux_sym_10665.aux_decl_156, aux_sym_10665.aux_decl_156, ← aux_eq_lem_11187 a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma exp_eq_lem_94 {n : ℕ} {M : aux_sym_5046 n ℂ} {v : aux_sym_3583 n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end aux_sym_6671.aux_sym_10278.A
